use anyhow::{Context, Result};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

#[derive(Debug, Deserialize, Serialize, Clone)]
pub struct PnConfig {
    /// State-space exploration cap. `None` means unbounded (risk of OOM on large crates).
    #[serde(default = "default_state_limit")]
    pub state_limit: Option<usize>,
    /// Translate only functions reachable from the entry point (entry-directed mode); shrinks nets on large crates.
    #[serde(default = "default_true")]
    pub entry_reachable: bool,
    /// Reduce the Petri net before state-graph construction.
    #[serde(default = "default_reduce_net")]
    pub reduce_net: bool,
    /// Break CFG back edges at MIR level (legacy switch: `false` maps to `KeepAll`).
    #[serde(default = "default_true")]
    pub break_cfg_cycles: bool,
    /// CFG cycle retention policy for loop modeling (`resource_touching` by default).
    #[serde(default)]
    pub cycle_retention_policy: CycleRetentionPolicy,
    /// Enable partial-order reduction (POR) to skip redundant interleavings of independent transitions.
    #[serde(default)]
    pub por_enabled: bool,
    /// Also translate functions that use locks / atomics / semaphores / condition variables and their callees (fewer missed interleavings).
    #[serde(default = "default_true")]
    pub translate_concurrent_roots: bool,
    #[serde(default = "default_thread_spawn")]
    pub thread_spawn: Vec<String>,
    #[serde(default = "default_thread_join")]
    pub thread_join: Vec<String>,
    #[serde(default = "default_scope_spawn")]
    pub scope_spawn: Vec<String>,
    #[serde(default = "default_scope_join")]
    pub scope_join: Vec<String>,
    #[serde(default = "default_async_spawn")]
    pub async_spawn: Vec<String>,
    #[serde(default = "default_async_join")]
    pub async_join: Vec<String>,
    #[serde(default = "default_condvar_notify")]
    pub condvar_notify: Vec<String>,
    #[serde(default = "default_condvar_wait")]
    pub condvar_wait: Vec<String>,
    #[serde(default = "default_channel_send")]
    pub channel_send: Vec<String>,
    #[serde(default = "default_channel_recv")]
    pub channel_recv: Vec<String>,
    #[serde(default = "default_atomic_load")]
    pub atomic_load: Vec<String>,
    #[serde(default = "default_atomic_store")]
    pub atomic_store: Vec<String>,
    #[serde(default = "default_blocking_syscall")]
    pub blocking_syscall: Vec<String>,
    /// Unknown-alias policy: conservative (sound) treats Unknown as Possibly; optimistic treats Unknown as Unlikely.
    #[serde(default = "default_alias_unknown_policy")]
    pub alias_unknown_policy: AliasUnknownPolicy,
    /// Call-site sensitivity depth (k-CFA) for the pointer-analysis engine.
    /// `0` = context-insensitive; `1` (default) keeps the last call site.
    #[serde(default = "default_pta_k")]
    pub pta_k: usize,
    /// Number of parallel worker threads for state-space exploration (`1` = sequential).
    #[serde(default = "default_threads")]
    pub threads: usize,
    /// Enable LP state-equation pruning before model checking reachability targets.
    #[serde(default = "default_true")]
    pub state_eq_prune: bool,
    /// Enable explicit timer-epoch deadline ordering for `tokio::time::sleep` / `interval`.
    #[serde(default)]
    pub timer_ordering: bool,
    /// Named temporal logic specifications (`INV:` / `CTL:` / `LTL:`) from `pn.toml`.
    #[serde(default)]
    pub specs: BTreeMap<String, String>,
    /// Maximum CEGAR counterexample-guided lazy predicate refinement iterations (0 disables CEGAR).
    #[serde(default = "default_cegar_max_iters")]
    pub cegar_max_iters: usize,
    /// Enable modular Pure/InlineLeaf function summaries during Petri net lowering.
    #[serde(default = "default_true")]
    pub enable_modular_summaries: bool,
    /// Force running structural Siphon/Trap deadlock verification alongside explicit search.
    #[serde(default)]
    pub enable_symbolic_check: bool,
    /// Cross-crate MIR expansion scope: `workspace` (default) or `local`.
    #[serde(default)]
    pub expand_scope: CrateExpandScope,
    /// Explicit extra crate names whose MIR may be expanded across crate boundaries.
    #[serde(default)]
    pub expand_crates: Vec<String>,
    /// Two-stage CIR library auditing policy: `auto` (default), `always`, or `never`.
    #[serde(default)]
    pub lib_audit: LibAuditMode,
    /// Maximum Stage 2 verification slices run per library crate (0 = unlimited).
    #[serde(default = "default_lib_audit_max_targets")]
    pub lib_audit_max_targets: usize,
    /// Supplement standalone library audits with uninstantiated polymorphic generic MIR (`tcx.mir_keys`).
    #[serde(default = "default_true")]
    pub enable_polymorphic_lib: bool,
}

/// Two-stage library audit mode for library crates without `main()`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize, Serialize, Default)]
#[serde(rename_all = "lowercase")]
pub enum LibAuditMode {
    /// Automatically enable only for standalone library crates (excludes binaries,
    /// mixed `bin+lib` packages, and `lib` crates belonging to a Cargo workspace).
    #[default]
    Auto,
    /// Always run two-stage CIR screening + Stage 2 slice verification.
    Always,
    /// Never run two-stage library audit.
    Never,
}

/// Default scope for cross-crate MIR expansion in call-graph and CIR construction.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize, Serialize, Default)]
#[serde(rename_all = "lowercase")]
pub enum CrateExpandScope {
    /// Expand only the target crate currently being analyzed (`LOCAL_CRATE`).
    Local,
    /// Automatically expand sibling Cargo workspace members, stopping at modeled primitive boundaries.
    #[default]
    Workspace,
}

/// CFG back-edge retention policy for MIR -> CIR translation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize, Serialize, Default)]
#[serde(rename_all = "snake_case")]
pub enum CycleRetentionPolicy {
    /// Cut every CFG back-edge cleanly (legacy acyclic abstraction).
    BreakAll,
    /// Retain natural loops whose blocks touch concurrency resources, atomics,
    /// awaits, spawns/joins, or shared memory; cut pure arithmetic loops.
    #[default]
    ResourceTouching,
    /// Retain all CFG back-edges.
    KeepAll,
}

/// Policy for pointer-analysis results that are Unknown.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize, Serialize, Default)]
#[serde(rename_all = "lowercase")]
pub enum AliasUnknownPolicy {
    /// Conservative (sound): Unknown ⇒ Possibly (add arcs); fewer false negatives, possibly more false positives.
    #[default]
    Conservative,
    /// Optimistic: Unknown ⇒ Unlikely (omit arcs); fewer false positives, possibly more false negatives.
    Optimistic,
}

impl Default for PnConfig {
    fn default() -> Self {
        Self {
            state_limit: default_state_limit(),
            entry_reachable: true,
            reduce_net: default_reduce_net(),
            break_cfg_cycles: default_true(),
            cycle_retention_policy: CycleRetentionPolicy::default(),
            por_enabled: false,
            translate_concurrent_roots: default_true(),
            thread_spawn: default_thread_spawn(),
            thread_join: default_thread_join(),
            scope_spawn: default_scope_spawn(),
            scope_join: default_scope_join(),
            async_spawn: default_async_spawn(),
            async_join: default_async_join(),
            condvar_notify: default_condvar_notify(),
            condvar_wait: default_condvar_wait(),
            channel_send: default_channel_send(),
            channel_recv: default_channel_recv(),
            atomic_load: default_atomic_load(),
            atomic_store: default_atomic_store(),
            blocking_syscall: default_blocking_syscall(),
            alias_unknown_policy: default_alias_unknown_policy(),
            pta_k: default_pta_k(),
            threads: default_threads(),
            state_eq_prune: true,
            timer_ordering: false,
            specs: BTreeMap::new(),
            cegar_max_iters: default_cegar_max_iters(),
            enable_modular_summaries: true,
            enable_symbolic_check: false,
            expand_scope: CrateExpandScope::default(),
            expand_crates: Vec::new(),
            lib_audit: LibAuditMode::default(),
            lib_audit_max_targets: default_lib_audit_max_targets(),
            enable_polymorphic_lib: true,
        }
    }
}

fn default_lib_audit_max_targets() -> usize {
    64
}

fn default_cegar_max_iters() -> usize {
    4
}

fn default_threads() -> usize {
    1
}

fn default_alias_unknown_policy() -> AliasUnknownPolicy {
    AliasUnknownPolicy::Conservative
}

fn default_pta_k() -> usize {
    1
}

impl PnConfig {
    /// Resolve the effective CFG cycle retention policy, preserving backward
    /// compatibility when `break_cfg_cycles = false` is set explicitly.
    pub fn effective_cycle_policy(&self) -> CycleRetentionPolicy {
        if !self.break_cfg_cycles
            && self.cycle_retention_policy == CycleRetentionPolicy::ResourceTouching
        {
            CycleRetentionPolicy::KeepAll
        } else {
            self.cycle_retention_policy
        }
    }

    pub fn load_from_file<P: AsRef<Path>>(path: P) -> Result<Self> {
        let path = path.as_ref();
        if !path.exists() {
            return Ok(Self::default());
        }
        let content = fs::read_to_string(path)
            .with_context(|| format!("Failed to read config file: {:?}", path))?;
        let config: PnConfig = toml::from_str(&content)
            .with_context(|| format!("Failed to parse config file: {:?}", path))?;
        Ok(config)
    }
}

fn default_state_limit() -> Option<usize> {
    Some(50_000)
}

fn default_true() -> bool {
    true
}

fn default_reduce_net() -> bool {
    true
}

// Default values matching original hardcoded patterns
fn default_thread_spawn() -> Vec<String> {
    vec![
        r"std::thread[:a-zA-Z0-9_#\{\}]*::spawn".to_string(),
        r"rayon::spawn".to_string(),
    ]
}

fn default_thread_join() -> Vec<String> {
    vec![
        r"std::thread[:a-zA-Z0-9_#\{\}]*::join".to_string(),
        r"std::thread::JoinHandle::try_join".to_string(),
    ]
}

fn default_scope_spawn() -> Vec<String> {
    vec![
        r"std::thread::scoped[:a-zA-Z0-9_#\{\}]*::spawn".to_string(),
        r"std::thread::Scope[:a-zA-Z0-9_#\{\}]*::spawn".to_string(),
        r"std::thread::scope::Scope::spawn".to_string(),
        r"crossbeam::scope::Scope::spawn".to_string(),
        r"rayon::scope::Scope::spawn".to_string(),
    ]
}

fn default_scope_join() -> Vec<String> {
    vec![
        r"std::thread::scoped[:a-zA-Z0-9_#\{\}]*::join".to_string(),
        r"std::thread::ScopedJoinHandle[:a-zA-Z0-9_#\{\}]*::join".to_string(),
        r"std::thread::scope::Scope::join".to_string(),
        r"crossbeam::scope::Scope::join".to_string(),
        r"rayon::scope::Scope::join".to_string(),
    ]
}

fn default_async_spawn() -> Vec<String> {
    vec![
        r"tokio[:a-zA-Z0-9_#\{\}]*::spawn(?:_local)?\b".to_string(),
        r"async_std[:a-zA-Z0-9_#\{\}]*::spawn".to_string(),
        r"smol[:a-zA-Z0-9_#\{\}]*::spawn".to_string(),
    ]
}

fn default_async_join() -> Vec<String> {
    vec![
        // `.await` on a `JoinHandle` lowers to polling the handle future, so the
        // join site surfaces as the handle's `Future::poll` in MIR.
        r"tokio::task::JoinHandle[:a-zA-Z0-9_#\{\}]*::poll".to_string(),
        r"async_std::task::JoinHandle[:a-zA-Z0-9_#\{\}]*::poll".to_string(),
    ]
}

fn default_condvar_notify() -> Vec<String> {
    vec![
        // std::sync::Condvar::notify_one / notify_all (public API).
        // std delegates to the internal `poison::condvar::{impl}::notify_*` impl,
        // which is what actually shows up in MIR.
        r"std::sync::(?:Condvar|poison::condvar)[:a-zA-Z0-9_#\{\}]*::notify".to_string(),
        // parking_lot::Condvar delegates to `parking_lot::condvar::{impl}::notify_*` in MIR.
        r"parking_lot::(?:Condvar|condvar)[:a-zA-Z0-9_#\{\}]*::notify_(?:one|all)\b".to_string(),
    ]
}

fn default_condvar_wait() -> Vec<String> {
    vec![
        // std::sync::Condvar::wait / wait_while / wait_timeout* (public API).
        // std delegates to the internal `poison::condvar::{impl}::wait*` impl,
        // which is what actually shows up in MIR.
        r"std::sync::(?:Condvar|poison::condvar)[:a-zA-Z0-9_#\{\}]*::wait".to_string(),
        // parking_lot::Condvar delegates to `parking_lot::condvar::{impl}::wait*` in MIR.
        r"parking_lot::(?:Condvar|condvar)[:a-zA-Z0-9_#\{\}]*::wait(?:_(?:for|until|while(?:_(?:for|until))?))?\b".to_string(),
    ]
}

fn default_channel_send() -> Vec<String> {
    vec![r"mpsc[:a-zA-Z0-9_#\{\}]*::send".to_string()]
}

fn default_channel_recv() -> Vec<String> {
    vec![r"mpsc[:a-zA-Z0-9_#\{\}]*::recv".to_string()]
}

fn default_atomic_load() -> Vec<String> {
    vec![r"atomic[:a-zA-Z0-9]*::load".to_string()]
}

fn default_atomic_store() -> Vec<String> {
    vec![r"atomic[:a-zA-Z0-9]*::store".to_string()]
}

fn default_blocking_syscall() -> Vec<String> {
    vec![
        r"std::thread::sleep\b".to_string(),
        r"std::fs::(?:read|read_to_string|write|File::open|File::create|metadata|copy|remove_file|create_dir)".to_string(),
        r"std::net::(?:TcpStream::connect|TcpListener::bind|TcpListener::accept|UdpSocket::bind)".to_string(),
        r"std::process::Command::(?:output|status)".to_string(),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::Path;

    #[test]
    fn root_pn_toml_regexes_match_std_paths() {
        let toml_path = Path::new(env!("CARGO_MANIFEST_DIR")).join("pn.toml");
        let cfg = PnConfig::load_from_file(&toml_path).expect("root pn.toml should parse");
        let regex = crate::frontend::KeyApiRegex::new(&cfg);
        assert!(regex.thread_spawn.is_match("std::thread::spawn"));
        assert!(regex.thread_join.is_match("std::thread::JoinHandle::join"));
        assert!(regex.condvar_wait.is_match("std::sync::Condvar::wait"));
        assert!(regex.condvar_notify.is_match("std::sync::Condvar::notify_one"));
        assert!(regex.channel_send.is_match("std::sync::mpsc::Sender::send"));
        assert!(regex.channel_recv.is_match("std::sync::mpsc::Receiver::recv"));
        assert!(regex.atomic_load.is_match("core::sync::atomic::AtomicUsize::load"));
        assert!(regex.atomic_store.is_match("core::sync::atomic::AtomicUsize::store"));
    }

    #[test]
    fn root_pn_toml_regexes_match_parking_lot_condvar() {
        let toml_path = Path::new(env!("CARGO_MANIFEST_DIR")).join("pn.toml");
        let cfg = PnConfig::load_from_file(&toml_path).expect("root pn.toml should parse");
        for regex in [
            crate::frontend::KeyApiRegex::new(&cfg),
            crate::frontend::KeyApiRegex::new(&PnConfig::default()),
        ] {
            for wait_path in [
                "parking_lot::Condvar::wait",
                "parking_lot::condvar::{impl#1}::wait",
                "parking_lot::condvar::{impl#1}::wait_for",
                "parking_lot::condvar::{impl#1}::wait_until",
                "parking_lot::condvar::{impl#1}::wait_while",
                "parking_lot::condvar::{impl#1}::wait_while_for",
                "parking_lot::condvar::{impl#1}::wait_while_until",
            ] {
                assert!(
                    regex.condvar_wait.is_match(wait_path),
                    "expected condvar_wait to match `{wait_path}`"
                );
            }
            assert!(
                !regex
                    .condvar_wait
                    .is_match("parking_lot::condvar::{impl#1}::wait_until_internal")
            );
            for notify_path in [
                "parking_lot::Condvar::notify_one",
                "parking_lot::condvar::{impl#1}::notify_one",
                "parking_lot::condvar::{impl#1}::notify_all",
            ] {
                assert!(
                    regex.condvar_notify.is_match(notify_path),
                    "expected condvar_notify to match `{notify_path}`"
                );
            }
            assert!(
                !regex
                    .condvar_notify
                    .is_match("parking_lot::condvar::{impl#1}::notify_one_slow")
            );
        }
    }
}
