//! Layered cross-crate MIR expansion policy and Cargo workspace discovery.
//!
//! Precedence order when deciding whether a `DefId` in crate `cname` may have
//! its MIR body expanded into [`CallGraphNode::WithBody`] and lowered into CIR:
//! 1. `def_id.is_local()`: always allowed (the target crate `-p <crate>`).
//! 2. `STDLIB_CRATES`: never expanded (`std`, `core`, `alloc`, etc.).
//! 3. Explicit blacklist (`-b` / `--crate-blacklist`): always excluded.
//! 4. Explicit expansion (`--expand-crates`, `pn.toml` `expand_crates`, or
//!    `-l` / `--crate-whitelist`): allowed and bypasses the modeled-primitive
//!    crate-prefix boundary guard (still stops at `STDLIB_CRATES`,
//!    `classify_thread_control`, and `should_ignore_function` boilerplate).
//! 5. Whitelist-only mode (when `-l` / `--crate-whitelist` is passed): disables
//!    automatic Cargo workspace sibling expansion.
//! 6. Default `Workspace` scope (`--expand-scope workspace`): automatically
//!    expands sibling Cargo workspace members, stopping at modeled concurrency
//!    primitive API boundaries.
//! 7. `Local` scope (`--expand-scope local`) or third-party dependencies: not expanded.

extern crate rustc_hir;
extern crate rustc_middle;

use std::path::{Component, Path, PathBuf};

use rustc_data_structures::fx::FxHashSet;
use rustc_hir::def_id::DefId;
use rustc_middle::ty::TyCtxt;

use crate::config::CrateExpandScope;
use crate::frontend::api_regex::KeyApiRegex;
use crate::frontend::callgraph::classify_thread_control;
use crate::options::{CrateNameList, Options};
use crate::util::format_name;

const STDLIB_CRATES: &[&str] = &[
    "std",
    "core",
    "alloc",
    "proc_macro",
    "test",
    "compiler_builtins",
];

/// Crate prefixes handled at the API boundary by `crates/pn-model` primitive
/// plugins (or stdlib/interior-mutability recognizers in `mir_to_cir.rs`)
/// unless the user explicitly penetrates the crate via `--expand-crates` / `-l`.
const MODELED_PRIMITIVE_PREFIXES: &[&str] = &[
    "std::sync::",
    "core::sync::atomic::",
    "core::cell::",
    "std::cell::",
    "alloc::rc::",
    "std::rc::",
    "alloc::sync::",
    "core::ptr::",
    "std::ptr::",
    "core::mem::",
    "std::mem::",
    "parking_lot::",
    "tokio::sync::",
    "tokio::time::",
    "tokio::task::",
    "tokio::runtime::",
    "tokio::select",
    "crossbeam_channel::",
    "crossbeam::channel::",
    "spin::mutex::",
    "spin::rwlock::",
    "spin::rw_lock::",
    "spin::once::",
    "lock_api::",
];

/// Normalize a Cargo/rustc crate name (`-` -> `_`, trimmed).
pub fn normalize_crate_name(name: &str) -> String {
    name.trim().replace('-', "_")
}

/// Filter out serialization, formatting, and test boilerplate functions that carry
/// no relevant concurrency semantics and inflate CallGraph / CIR size.
pub(crate) fn should_ignore_function(func_name: &str) -> bool {
    should_ignore_function_in_mode(func_name, false)
}

/// Like [`should_ignore_function`], but keeps `::tests::` / `::test::` functions when
/// `include_tests` is `true` (e.g. during `--tests` harness verification).
pub(crate) fn should_ignore_function_in_mode(func_name: &str, include_tests: bool) -> bool {
    const IGNORED: &[&str] = &[
        "::serialize",
        "::serialize_",
        "::deserialize",
        "::deserialize_",
        "::serde",
        "::serde_json",
        "::serde_yaml",
        "::serde_with",
        "::__serde",
        "::__private",
        "::Serializer::",
        "::Deserializer::",
        "::Serialize::",
        "::Deserialize::",
        "::visit_",
        "::Visitor::visit",
        "::fmt::",
        "::Debug::fmt",
        "::core::fmt",
        "::alloc::fmt",
        "::bench",
    ];
    if IGNORED.iter().any(|pat| func_name.contains(pat)) {
        return true;
    }
    if !include_tests && (func_name.contains("::tests::") || func_name.contains("::test::")) {
        return true;
    }
    false
}

#[derive(Debug, Clone)]
pub struct CrateExpansionPolicy {
    pub local_crate: String,
    pub scope: CrateExpandScope,
    pub workspace_crates: FxHashSet<String>,
    pub explicit_crates: FxHashSet<String>,
    pub blacklist: FxHashSet<String>,
    pub whitelist_only: bool,
}

impl CrateExpansionPolicy {
    /// Policy allowing only the local target crate.
    pub fn local_only(local_crate: &str) -> Self {
        Self {
            local_crate: normalize_crate_name(local_crate),
            scope: CrateExpandScope::Local,
            workspace_crates: FxHashSet::default(),
            explicit_crates: FxHashSet::default(),
            blacklist: FxHashSet::default(),
            whitelist_only: false,
        }
    }

    /// Build the policy from resolved CLI + config options and the manifest dir.
    pub fn from_options(
        local_crate: &str,
        options: &Options,
        manifest_dir: Option<&Path>,
    ) -> Self {
        let mut explicit_crates: FxHashSet<String> = options
            .config
            .expand_crates
            .iter()
            .filter(|s| !s.trim().is_empty())
            .map(|s| normalize_crate_name(s))
            .collect();

        let mut blacklist: FxHashSet<String> = FxHashSet::default();
        let mut whitelist_only = false;
        match &options.crate_filter {
            CrateNameList::White(list) if !list.is_empty() => {
                whitelist_only = true;
                for c in list {
                    if !c.trim().is_empty() {
                        explicit_crates.insert(normalize_crate_name(c));
                    }
                }
            }
            CrateNameList::Black(list) => {
                for c in list {
                    if !c.trim().is_empty() {
                        blacklist.insert(normalize_crate_name(c));
                    }
                }
            }
            _ => {}
        }

        let scope = options.config.expand_scope;
        let workspace_crates = if scope == CrateExpandScope::Workspace && !whitelist_only {
            manifest_dir
                .map(discover_workspace_crates)
                .unwrap_or_default()
        } else {
            FxHashSet::default()
        };

        let policy = Self {
            local_crate: normalize_crate_name(local_crate),
            scope,
            workspace_crates,
            explicit_crates,
            blacklist,
            whitelist_only,
        };

        log::info!(
            "Crate expansion policy for `{}`: scope={:?}, whitelist_only={}, workspace_crates={:?}, explicit_crates={:?}, blacklist={:?}",
            policy.local_crate,
            policy.scope,
            policy.whitelist_only,
            policy.workspace_crates,
            policy.explicit_crates,
            policy.blacklist
        );

        policy
    }

    /// Whether a crate name is allowed by the layered policy (`is_local` always wins).
    pub fn allows_crate_name(&self, crate_name: &str, is_local: bool) -> bool {
        if is_local {
            return true;
        }
        let norm = normalize_crate_name(crate_name);
        if STDLIB_CRATES.contains(&norm.as_str()) {
            return false;
        }
        if self.blacklist.contains(&norm) {
            return false;
        }
        if self.explicit_crates.contains(&norm) {
            return true;
        }
        if self.whitelist_only {
            return false;
        }
        self.scope == CrateExpandScope::Workspace && self.workspace_crates.contains(&norm)
    }

    /// Whether a crate was explicitly named via `--expand-crates` or `-l`,
    /// which unlocks expansion across modeled-primitive crate boundaries.
    pub fn is_explicitly_allowed(&self, crate_name: &str) -> bool {
        let norm = normalize_crate_name(crate_name);
        !self.blacklist.contains(&norm) && self.explicit_crates.contains(&norm)
    }

    /// Whether `def_id` belongs to an allowed crate for CIR lowering.
    pub fn allows_def_for_cir(&self, tcx: TyCtxt<'_>, def_id: DefId) -> bool {
        let cname = tcx.crate_name(def_id.krate);
        self.allows_crate_name(cname.as_str(), def_id.is_local())
    }

    /// Whether a closure or indirect `Fn*` target may be unpacked / expanded in PTA.
    pub fn allows_closure_or_fn_target(&self, tcx: TyCtxt<'_>, def_id: DefId) -> bool {
        let cname = tcx.crate_name(def_id.krate);
        self.allows_crate_name(cname.as_str(), def_id.is_local())
    }

    /// Full CallGraph expansion decision for `def_id`.
    pub fn should_expand_def(
        &self,
        tcx: TyCtxt<'_>,
        def_id: DefId,
        key_api_regex: &KeyApiRegex,
    ) -> bool {
        if !tcx.is_mir_available(def_id) {
            return false;
        }
        if def_id.is_local() {
            return true;
        }
        let cname_sym = tcx.crate_name(def_id.krate);
        let cname = cname_sym.as_str();
        if !self.allows_crate_name(cname, false) {
            return false;
        }
        let fmt_name = format_name(def_id);
        if should_ignore_function(&fmt_name) {
            return false;
        }
        let fn_path = tcx.def_path_str(def_id);
        if classify_thread_control(tcx, def_id, &fn_path, key_api_regex).is_some() {
            return false;
        }
        if !self.is_explicitly_allowed(cname)
            && is_modeled_primitive_boundary(&fn_path, key_api_regex)
        {
            return false;
        }
        true
    }
}

fn is_modeled_primitive_boundary(fn_path: &str, key_api_regex: &KeyApiRegex) -> bool {
    if key_api_regex.condvar_notify.is_match(fn_path)
        || key_api_regex.condvar_wait.is_match(fn_path)
        || key_api_regex.channel_send.is_match(fn_path)
        || key_api_regex.channel_recv.is_match(fn_path)
        || key_api_regex.atomic_load.is_match(fn_path)
        || key_api_regex.atomic_store.is_match(fn_path)
        || key_api_regex.blocking_syscall.is_match(fn_path)
    {
        return true;
    }
    MODELED_PRIMITIVE_PREFIXES
        .iter()
        .any(|prefix| fn_path.starts_with(prefix))
}

/// Discover all sibling crate names in the Cargo workspace enclosing `start_dir`.
///
/// Walks upward at most 8 levels looking for the first `Cargo.toml` with a
/// `[workspace]` table. If `start_dir` is an isolated sub-project (i.e. excluded
/// by `[workspace].exclude` or not included in `[workspace].members`), returns an
/// empty set so isolated test crates (e.g. `bench/`, `real-bugs/`) do not pull
/// ancestor workspaces into their expansion set.
pub fn discover_workspace_crates(start_dir: &Path) -> FxHashSet<String> {
    let mut cur = Some(start_dir);
    for _ in 0..8 {
        let Some(dir) = cur else {
            break;
        };
        let manifest_path = dir.join("Cargo.toml");
        if manifest_path.is_file() {
            if let Ok(content) = std::fs::read_to_string(&manifest_path)
                && let Ok(doc) = toml::from_str::<toml::Value>(&content)
                && let Some(ws) = doc.get("workspace").and_then(|v| v.as_table())
            {
                let member_pats = string_array(ws.get("members"));
                let exclude_pats = string_array(ws.get("exclude"));

                let mut member_dirs = Vec::new();
                for pat in &member_pats {
                    expand_workspace_glob(dir, pat, &mut member_dirs);
                }
                if doc.get("package").is_some() {
                    member_dirs.push(dir.to_path_buf());
                }

                let mut excluded_dirs = Vec::new();
                for pat in &exclude_pats {
                    expand_workspace_glob(dir, pat, &mut excluded_dirs);
                }

                let filtered_members: Vec<PathBuf> = member_dirs
                    .into_iter()
                    .filter(|m| !excluded_dirs.iter().any(|ex| is_same_or_under_dir(m, ex)))
                    .collect();

                if !is_same_dir(dir, start_dir) {
                    let is_excluded = excluded_dirs
                        .iter()
                        .any(|ex| is_same_or_under_dir(start_dir, ex));
                    let is_member = filtered_members
                        .iter()
                        .any(|m| is_same_dir(m, start_dir));
                    if is_excluded || !is_member {
                        return FxHashSet::default();
                    }
                }

                let mut crates = FxHashSet::default();
                for mdir in filtered_members {
                    collect_crate_names_from_manifest(&mdir.join("Cargo.toml"), &mut crates);
                }
                return crates;
            }
        }
        cur = dir.parent();
    }
    FxHashSet::default()
}

/// Workspace membership and target-layout metadata for library audit gating.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct WorkspaceInfo {
    /// True when the crate belongs to a Cargo workspace with sibling members
    /// (or a virtual workspace root without `[package]`).
    pub is_multi_crate_workspace: bool,
    /// True when the local package also exposes a binary target (`[[bin]]`,
    /// `src/main.rs`, or `src/bin/*.rs` unless `autobins = false`).
    pub has_bin_target: bool,
}

/// Inspect the local package `Cargo.toml` and enclosing Cargo workspace (if any)
/// to determine whether the package is a multi-crate workspace member or declares binary targets.
pub fn discover_workspace_info(start_dir: &Path) -> WorkspaceInfo {
    let mut info = WorkspaceInfo::default();
    let mut cur = Some(start_dir);
    let mut checked_local_pkg = false;

    while let Some(dir) = cur {
        let manifest_path = dir.join("Cargo.toml");
        if manifest_path.is_file()
            && let Ok(content) = std::fs::read_to_string(&manifest_path)
            && let Ok(doc) = toml::from_str::<toml::Value>(&content)
        {
            if !checked_local_pkg && doc.get("package").is_some() {
                checked_local_pkg = true;
                info.has_bin_target = manifest_has_bin_target(dir, &doc);
            }

            if let Some(ws) = doc.get("workspace").and_then(|v| v.as_table()) {
                let member_pats = string_array(ws.get("members"));
                let exclude_pats = string_array(ws.get("exclude"));

                let mut member_dirs = Vec::new();
                for pat in &member_pats {
                    expand_workspace_glob(dir, pat, &mut member_dirs);
                }
                if doc.get("package").is_some() {
                    member_dirs.push(dir.to_path_buf());
                }

                let mut excluded_dirs = Vec::new();
                for pat in &exclude_pats {
                    expand_workspace_glob(dir, pat, &mut excluded_dirs);
                }

                let filtered_members: Vec<PathBuf> = member_dirs
                    .into_iter()
                    .filter(|m| !excluded_dirs.iter().any(|ex| is_same_or_under_dir(m, ex)))
                    .collect();

                if !is_same_dir(dir, start_dir) {
                    let is_excluded = excluded_dirs
                        .iter()
                        .any(|ex| is_same_or_under_dir(start_dir, ex));
                    let is_member = filtered_members
                        .iter()
                        .any(|m| is_same_dir(m, start_dir));
                    if is_excluded || !is_member {
                        return info;
                    }
                }

                info.is_multi_crate_workspace =
                    filtered_members.len() > 1 || doc.get("package").is_none();
                return info;
            }
        }
        cur = dir.parent();
    }

    info
}

fn manifest_has_bin_target(pkg_dir: &Path, doc: &toml::Value) -> bool {
    if doc
        .get("bin")
        .and_then(|v| v.as_array())
        .is_some_and(|bins| !bins.is_empty())
    {
        return true;
    }
    let autobins = doc
        .get("package")
        .and_then(|v| v.as_table())
        .and_then(|pkg| pkg.get("autobins"))
        .and_then(|v| v.as_bool())
        .unwrap_or(true);
    if !autobins {
        return false;
    }
    if pkg_dir.join("src/main.rs").is_file() {
        return true;
    }
    let bin_dir = pkg_dir.join("src/bin");
    if let Ok(entries) = std::fs::read_dir(bin_dir) {
        for entry in entries.flatten() {
            let p = entry.path();
            if p.is_file() && p.extension().and_then(|s| s.to_str()) == Some("rs") {
                return true;
            }
            if p.is_dir() && p.join("main.rs").is_file() {
                return true;
            }
        }
    }
    false
}

fn string_array(val: Option<&toml::Value>) -> Vec<String> {
    val.and_then(|v| v.as_array())
        .map(|arr| {
            arr.iter()
                .filter_map(|v| v.as_str().map(str::to_string))
                .collect()
        })
        .unwrap_or_default()
}

fn expand_workspace_glob(ws_root: &Path, pattern: &str, out: &mut Vec<PathBuf>) {
    let trimmed = pattern.trim().trim_matches('/');
    if trimmed.is_empty() || trimmed == "." {
        out.push(ws_root.to_path_buf());
        return;
    }
    let segments: Vec<&str> = trimmed
        .split(['/', '\\'])
        .filter(|s| !s.is_empty() && *s != ".")
        .collect();
    expand_glob_segments(ws_root, &segments, out);
}

fn expand_glob_segments(cur: &Path, segments: &[&str], out: &mut Vec<PathBuf>) {
    let Some((&head, tail)) = segments.split_first() else {
        if cur.join("Cargo.toml").is_file() || cur.is_dir() {
            out.push(cur.to_path_buf());
        }
        return;
    };
    if head.contains('*') {
        let Ok(entries) = std::fs::read_dir(cur) else {
            return;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            if !path.is_dir() {
                continue;
            }
            let Some(name) = path.file_name().and_then(|s| s.to_str()) else {
                continue;
            };
            if name == "target" || name == ".git" {
                continue;
            }
            if wildcard_match(head, name) {
                expand_glob_segments(&path, tail, out);
            }
        }
    } else {
        let next = cur.join(head);
        if next.exists() {
            expand_glob_segments(&next, tail, out);
        }
    }
}

fn wildcard_match(pattern: &str, text: &str) -> bool {
    if pattern == "*" {
        return true;
    }
    let parts: Vec<&str> = pattern.split('*').collect();
    let mut rest = text;
    for (idx, part) in parts.iter().enumerate() {
        if part.is_empty() {
            continue;
        }
        if idx == 0 {
            if let Some(after) = rest.strip_prefix(part) {
                rest = after;
            } else {
                return false;
            }
        } else if idx + 1 == parts.len() {
            return rest.ends_with(part);
        } else if let Some(pos) = rest.find(part) {
            rest = &rest[pos + part.len()..];
        } else {
            return false;
        }
    }
    true
}

fn normalize_path(path: &Path) -> PathBuf {
    if let Ok(canon) = std::fs::canonicalize(path) {
        return canon;
    }
    let mut stack = Vec::new();
    for comp in path.components() {
        match comp {
            Component::CurDir => {}
            Component::ParentDir => {
                stack.pop();
            }
            other => stack.push(other),
        }
    }
    stack.iter().collect()
}

fn comparable_path_string(path: &Path) -> String {
    let s = normalize_path(path).to_string_lossy().replace('\\', "/");
    if cfg!(windows) {
        s.to_ascii_lowercase()
    } else {
        s
    }
}

fn is_same_dir(a: &Path, b: &Path) -> bool {
    comparable_path_string(a) == comparable_path_string(b)
}

fn is_same_or_under_dir(path: &Path, parent: &Path) -> bool {
    let pa = comparable_path_string(path);
    let pb = comparable_path_string(parent);
    pa == pb || pa.starts_with(&format!("{}/", pb.trim_end_matches('/')))
}

fn collect_crate_names_from_manifest(manifest_path: &Path, out: &mut FxHashSet<String>) {
    let Ok(content) = std::fs::read_to_string(manifest_path) else {
        return;
    };
    let Ok(doc) = toml::from_str::<toml::Value>(&content) else {
        return;
    };
    if let Some(pkg) = doc.get("package").and_then(|v| v.as_table())
        && let Some(name) = pkg.get("name").and_then(|v| v.as_str())
    {
        out.insert(normalize_crate_name(name));
    }
    if let Some(lib) = doc.get("lib").and_then(|v| v.as_table())
        && let Some(name) = lib.get("name").and_then(|v| v.as_str())
    {
        out.insert(normalize_crate_name(name));
    }
    if let Some(bins) = doc.get("bin").and_then(|v| v.as_array()) {
        for bin in bins {
            if let Some(name) = bin.get("name").and_then(|v| v.as_str()) {
                out.insert(normalize_crate_name(name));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::{SystemTime, UNIX_EPOCH};

    fn make_temp_dir(label: &str) -> PathBuf {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!(
            "conc_bug_dect_{}_{}_{}",
            label,
            std::process::id(),
            nanos
        ));
        std::fs::create_dir_all(&dir).unwrap();
        dir
    }

    fn write_file(path: &Path, content: &str) {
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent).unwrap();
        }
        std::fs::write(path, content).unwrap();
    }

    #[test]
    fn discover_workspace_crates_handles_virtual_globs_lib_names_and_exclusions() {
        let root = make_temp_dir("ws_discovery");

        write_file(
            &root.join("Cargo.toml"),
            r#"
[workspace]
resolver = "3"
members = ["app", "crates/*", "tools/skipped"]
exclude = ["tools/skipped", "isolated"]
"#,
        );
        write_file(
            &root.join("app/Cargo.toml"),
            "[package]\nname = \"my-app\"\nversion = \"0.1.0\"\n",
        );
        write_file(
            &root.join("crates/core-lib/Cargo.toml"),
            "[package]\nname = \"core-pkg\"\nversion = \"0.1.0\"\n\n[lib]\nname = \"core_custom\"\n",
        );
        write_file(
            &root.join("crates/net-util/Cargo.toml"),
            "[package]\nname = \"net-util\"\nversion = \"0.1.0\"\n",
        );
        write_file(
            &root.join("tools/skipped/Cargo.toml"),
            "[package]\nname = \"skipped-pkg\"\nversion = \"0.1.0\"\n",
        );
        write_file(
            &root.join("isolated/Cargo.toml"),
            "[package]\nname = \"isolated-pkg\"\nversion = \"0.1.0\"\n",
        );
        write_file(
            &root.join("sub_standalone/Cargo.toml"),
            "[package]\nname = \"standalone-pkg\"\nversion = \"0.1.0\"\n\n[workspace]\n",
        );

        let from_app = discover_workspace_crates(&root.join("app"));
        assert!(from_app.contains("my_app"));
        assert!(from_app.contains("core_pkg"));
        assert!(from_app.contains("core_custom"));
        assert!(from_app.contains("net_util"));
        assert!(!from_app.contains("skipped_pkg"));
        assert!(!from_app.contains("isolated_pkg"));

        let from_excluded = discover_workspace_crates(&root.join("isolated"));
        assert!(
            from_excluded.is_empty(),
            "excluded crate must not pull ancestor workspace"
        );

        let from_nested_ws = discover_workspace_crates(&root.join("sub_standalone"));
        assert!(from_nested_ws.contains("standalone_pkg"));
        assert!(!from_nested_ws.contains("my_app"));

        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn allows_crate_name_enforces_layered_precedence() {
        let mut ws = FxHashSet::default();
        ws.insert("ws_store".to_string());
        ws.insert("ws_util".to_string());

        let mut explicit = FxHashSet::default();
        explicit.insert("custom_dep".to_string());

        let mut blacklist = FxHashSet::default();
        blacklist.insert("ws_util".to_string());
        blacklist.insert("custom_dep".to_string());

        // 1. Default workspace policy with blacklist override
        let policy = CrateExpansionPolicy {
            local_crate: "app".to_string(),
            scope: CrateExpandScope::Workspace,
            workspace_crates: ws.clone(),
            explicit_crates: explicit.clone(),
            blacklist: blacklist.clone(),
            whitelist_only: false,
        };
        assert!(policy.allows_crate_name("std", true), "local always wins");
        assert!(policy.allows_crate_name("ws_util", true));
        assert!(!policy.allows_crate_name("std", false), "stdlib blocked");
        assert!(!policy.allows_crate_name("core", false));
        assert!(!policy.allows_crate_name("alloc", false));
        assert!(policy.allows_crate_name("ws_store", false));
        assert!(policy.allows_crate_name("ws-store", false));
        assert!(!policy.allows_crate_name("ws_util", false), "blacklist wins");
        assert!(
            !policy.allows_crate_name("custom_dep", false),
            "blacklist beats explicit"
        );
        assert!(!policy.allows_crate_name("tokio", false));

        // 2. Local scope blocks sibling workspace crates, still allows explicit non-blacklisted crates
        let mut explicit_ok = FxHashSet::default();
        explicit_ok.insert("crossbeam_deque".to_string());
        let local_policy = CrateExpansionPolicy {
            local_crate: "app".to_string(),
            scope: CrateExpandScope::Local,
            workspace_crates: ws.clone(),
            explicit_crates: explicit_ok.clone(),
            blacklist: FxHashSet::default(),
            whitelist_only: false,
        };
        assert!(!local_policy.allows_crate_name("ws_store", false));
        assert!(local_policy.allows_crate_name("crossbeam-deque", false));
        assert!(local_policy.is_explicitly_allowed("crossbeam_deque"));

        // 3. Whitelist-only mode (-l) disables auto workspace expansion
        let wl_policy = CrateExpansionPolicy {
            local_crate: "app".to_string(),
            scope: CrateExpandScope::Workspace,
            workspace_crates: ws,
            explicit_crates: explicit_ok,
            blacklist: FxHashSet::default(),
            whitelist_only: true,
        };
        assert!(!wl_policy.allows_crate_name("ws_store", false));
        assert!(wl_policy.allows_crate_name("crossbeam_deque", false));
    }

    #[test]
    fn discover_workspace_info_distinguishes_standalone_mixed_and_workspace_libs() {
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let root = std::env::temp_dir().join(format!("pn_ws_info_test_{nanos}"));

        // 1. Standalone lib crate
        let standalone = root.join("standalone_lib");
        std::fs::create_dir_all(standalone.join("src")).unwrap();
        std::fs::write(
            standalone.join("Cargo.toml"),
            "[package]\nname = \"standalone_lib\"\nversion = \"0.1.0\"\n",
        )
        .unwrap();
        std::fs::write(standalone.join("src/lib.rs"), "pub fn f() {}\n").unwrap();
        assert_eq!(
            discover_workspace_info(&standalone),
            WorkspaceInfo {
                is_multi_crate_workspace: false,
                has_bin_target: false,
            }
        );

        // 2. Mixed bin+lib crate
        let mixed = root.join("mixed_pkg");
        std::fs::create_dir_all(mixed.join("src")).unwrap();
        std::fs::write(
            mixed.join("Cargo.toml"),
            "[package]\nname = \"mixed_pkg\"\nversion = \"0.1.0\"\n",
        )
        .unwrap();
        std::fs::write(mixed.join("src/lib.rs"), "pub fn f() {}\n").unwrap();
        std::fs::write(mixed.join("src/main.rs"), "fn main() {}\n").unwrap();
        assert_eq!(
            discover_workspace_info(&mixed),
            WorkspaceInfo {
                is_multi_crate_workspace: false,
                has_bin_target: true,
            }
        );

        // 3. Multi-crate workspace lib member
        let ws = root.join("ws");
        std::fs::create_dir_all(ws.join("core_lib/src")).unwrap();
        std::fs::create_dir_all(ws.join("cli_bin/src")).unwrap();
        std::fs::write(
            ws.join("Cargo.toml"),
            "[workspace]\nmembers = [\"core_lib\", \"cli_bin\"]\n",
        )
        .unwrap();
        std::fs::write(
            ws.join("core_lib/Cargo.toml"),
            "[package]\nname = \"core_lib\"\nversion = \"0.1.0\"\n",
        )
        .unwrap();
        std::fs::write(ws.join("core_lib/src/lib.rs"), "pub fn g() {}\n").unwrap();
        std::fs::write(
            ws.join("cli_bin/Cargo.toml"),
            "[package]\nname = \"cli_bin\"\nversion = \"0.1.0\"\n",
        )
        .unwrap();
        std::fs::write(ws.join("cli_bin/src/main.rs"), "fn main() {}\n").unwrap();
        assert_eq!(
            discover_workspace_info(&ws.join("core_lib")),
            WorkspaceInfo {
                is_multi_crate_workspace: true,
                has_bin_target: false,
            }
        );

        let _ = std::fs::remove_dir_all(&root);
    }
}
