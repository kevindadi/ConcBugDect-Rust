use std::path::{Path, PathBuf};
use std::process::Command;

struct BenchResult {
    bug_count: usize,
    report_dir: PathBuf,
}

struct SarifFinding {
    rule_id: String,
    basis: String,
    text: String,
}

fn load_sarif_findings(report_dir: &Path) -> Vec<SarifFinding> {
    let sarif_path = report_dir.join("report.sarif");
    let raw = std::fs::read_to_string(&sarif_path)
        .unwrap_or_else(|e| panic!("failed to read `{}`: {e}", sarif_path.display()));
    let json: serde_json::Value = serde_json::from_str(&raw)
        .unwrap_or_else(|e| panic!("`{}` is not valid JSON: {e}", sarif_path.display()));
    assert_eq!(
        json["version"], "2.1.0",
        "SARIF version must be 2.1.0 in `{}`",
        sarif_path.display()
    );
    let mut out = Vec::new();
    let results = json["runs"][0]["results"]
        .as_array()
        .cloned()
        .unwrap_or_default();
    for res in results {
        let rule_id = res["ruleId"].as_str().unwrap_or("").to_string();
        let basis = res["properties"]["verificationBasis"]
            .as_str()
            .unwrap_or("")
            .to_string();
        let mut parts = Vec::new();
        if let Some(msg) = res["message"]["text"].as_str() {
            parts.push(msg.to_string());
        }
        if let Some(locs) = res["locations"].as_array() {
            for loc in locs {
                if let Some(m) = loc["message"]["text"].as_str() {
                    parts.push(m.to_string());
                }
                if let Some(u) = loc["physicalLocation"]["artifactLocation"]["uri"].as_str() {
                    parts.push(u.to_string());
                }
            }
        }
        if let Some(flows) = res["codeFlows"].as_array() {
            for cf in flows {
                if let Some(tfs) = cf["threadFlows"].as_array() {
                    for tf in tfs {
                        if let Some(tlocs) = tf["locations"].as_array() {
                            for tl in tlocs {
                                if let Some(m) = tl["location"]["message"]["text"].as_str() {
                                    parts.push(m.to_string());
                                }
                                if let Some(u) =
                                    tl["location"]["physicalLocation"]["artifactLocation"]["uri"]
                                        .as_str()
                                {
                                    parts.push(u.to_string());
                                }
                            }
                        }
                    }
                }
            }
        }
        out.push(SarifFinding {
            rule_id,
            basis,
            text: parts.join("\n"),
        });
    }
    out
}

fn assert_sarif_rules(
    label: &str,
    report_dir: &Path,
    required_rules: &[&str],
    forbidden_rules: &[&str],
    required_snippets: &[&str],
) {
    let findings = load_sarif_findings(report_dir);
    let found_rules: Vec<&str> = findings.iter().map(|f| f.rule_id.as_str()).collect();
    assert!(
        !findings.is_empty(),
        "expected SARIF findings for `{label}`, got 0"
    );
    for &rule in required_rules {
        assert!(
            findings.iter().any(|f| f.rule_id == rule),
            "expected rule `{rule}` in SARIF for `{label}`, found rules: {found_rules:?}"
        );
    }
    for &forbid in forbidden_rules {
        assert!(
            findings.iter().all(|f| f.rule_id != forbid),
            "unexpected forbidden rule `{forbid}` in SARIF for `{label}`, found rules: {found_rules:?}"
        );
    }
    if !required_snippets.is_empty() {
        let matched_text: String = findings
            .iter()
            .filter(|f| required_rules.is_empty() || required_rules.contains(&f.rule_id.as_str()))
            .map(|f| f.text.as_str())
            .collect::<Vec<_>>()
            .join("\n---\n");
        for &snippet in required_snippets {
            assert!(
                matched_text.contains(snippet),
                "expected snippet `{snippet}` in matched SARIF findings ({required_rules:?}) for `{label}`, got:\n{matched_text}"
            );
        }
    }
}

fn assert_sarif_rule_basis(label: &str, report_dir: &Path, rule: &str, expected_basis: &str) {
    let findings = load_sarif_findings(report_dir);
    let matched: Vec<&SarifFinding> = findings.iter().filter(|f| f.rule_id == rule).collect();
    assert!(
        !matched.is_empty(),
        "expected rule `{rule}` in SARIF for `{label}`"
    );
    for f in matched {
        assert_eq!(
            f.basis, expected_basis,
            "expected verificationBasis `{expected_basis}` for rule `{rule}` in `{label}`, got `{}`",
            f.basis
        );
    }
}

fn rustc_sysroot_lib_dir() -> PathBuf {
    let output = Command::new("rustc")
        .args(["--print", "sysroot"])
        .output()
        .expect("failed to execute `rustc --print sysroot`");
    assert!(
        output.status.success(),
        "`rustc --print sysroot` failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let sysroot = String::from_utf8_lossy(&output.stdout).trim().to_string();
    let sub = if cfg!(windows) { "bin" } else { "lib" };
    PathBuf::from(sysroot).join(sub)
}

/// Returns the platform-appropriate dynamic library search environment variable and
/// value with the active `rustc` sysroot library directory prepended (`PATH` on Windows,
/// `DYLD_LIBRARY_PATH` on macOS, `LD_LIBRARY_PATH` on Linux/Unix).
fn dynamic_lib_env() -> (&'static str, std::ffi::OsString) {
    let lib_dir = rustc_sysroot_lib_dir();
    let var = if cfg!(windows) {
        "PATH"
    } else if cfg!(target_os = "macos") {
        "DYLD_LIBRARY_PATH"
    } else {
        "LD_LIBRARY_PATH"
    };
    let existing = std::env::var_os(var).unwrap_or_default();
    let mut paths = vec![lib_dir];
    if !existing.is_empty() {
        paths.extend(std::env::split_paths(&existing));
    }
    let joined = std::env::join_paths(paths).expect("failed to join dynamic library path entries");
    (var, joined)
}

fn to_forward_slashes(p: &Path) -> String {
    p.to_string_lossy().replace('\\', "/")
}

fn parse_bug_count(report_txt: &str) -> Option<usize> {
    for line in report_txt.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("Bug count:") {
            return rest.trim().parse::<usize>().ok();
        }
    }
    None
}

fn run_bench_case(
    repo_root: &Path,
    pn_bin: &Path,
    shared_target: &Path,
    out_root: &Path,
    lib_env: &(&str, std::ffi::OsString),
    rel_dir: &str,
    pkg_name: &str,
    label: &str,
    mode: &str,
    extra_flags: &str,
) -> BenchResult {
    let manifest = repo_root.join(rel_dir).join("Cargo.toml");
    assert!(
        manifest.exists(),
        "benchmark manifest does not exist: {}",
        manifest.display()
    );

    let clean_status = Command::new("cargo")
        .args(["clean", "-p", pkg_name, "--manifest-path"])
        .arg(&manifest)
        .env("CARGO_TARGET_DIR", shared_target)
        .env(lib_env.0, &lib_env.1)
        .output()
        .expect("failed to run `cargo clean`");
    if !clean_status.status.success() {
        eprintln!(
            "note: cargo clean -p {} exited with {}: {}",
            pkg_name,
            clean_status.status,
            String::from_utf8_lossy(&clean_status.stderr)
        );
    }

    let case_out_base = out_root.join(label);
    std::fs::create_dir_all(&case_out_base).expect("failed to create case analysis directory");

    let mut flags = format!(
        "-p {} -m {} --pn-analysis-dir {}",
        pkg_name,
        mode,
        to_forward_slashes(&case_out_base)
    );
    if !extra_flags.is_empty() {
        flags.push(' ');
        flags.push_str(extra_flags);
    }

    let build_out = Command::new("cargo")
        .args(["build", "--manifest-path"])
        .arg(&manifest)
        .env("CARGO_TARGET_DIR", shared_target)
        .env("RUSTC_WRAPPER", pn_bin)
        .env("PN_FLAGS", &flags)
        .env(lib_env.0, &lib_env.1)
        .output()
        .expect("failed to spawn `cargo build` under pn wrapper");

    assert!(
        build_out.status.success(),
        "cargo build failed for `{}` (flags: `{}`):\nstdout:\n{}\nstderr:\n{}",
        label,
        flags,
        String::from_utf8_lossy(&build_out.stdout),
        String::from_utf8_lossy(&build_out.stderr)
    );

    let report_dir = case_out_base.join(pkg_name);
    let report_path = report_dir.join("report.txt");
    let report_txt = std::fs::read_to_string(&report_path).unwrap_or_else(|e| {
        panic!(
            "failed to read `{}` for `{}`: {}\nstderr:\n{}",
            report_path.display(),
            label,
            e,
            String::from_utf8_lossy(&build_out.stderr)
        )
    });

    let bug_count = parse_bug_count(&report_txt).unwrap_or_else(|| {
        panic!(
            "could not find `Bug count:` in `{}`:\n{}",
            report_path.display(),
            report_txt
        )
    });

    eprintln!(
        "[regression] {:<38} mode={:<8} -> Bug count: {}",
        label, mode, bug_count
    );

    BenchResult {
        bug_count,
        report_dir,
    }
}

#[test]
fn end_to_end_regression_suite() {
    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let pn_bin = PathBuf::from(env!("CARGO_BIN_EXE_pn"));
    let path_env = dynamic_lib_env();

    let shared_target = std::env::temp_dir().join("conc_bug_dect_regression_target");
    let out_root = std::env::temp_dir().join(format!(
        "conc_bug_dect_regression_out_{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&out_root);
    std::fs::create_dir_all(&shared_target).expect("failed to create shared target dir");
    std::fs::create_dir_all(&out_root).expect("failed to create output root dir");

    // 1. Sync deadlocks (-m deadlock, strict rule + target location/symbol assertions)
    let sync_deadlocks: [(&str, &[&str], &[&str], &[&str]); 6] = [
        ("intra", &["PN004"], &[], &["src/main.rs"]),
        ("inter", &["PN004"], &[], &["src/main.rs"]),
        ("conflict-inter", &["PN001"], &[], &["src/main.rs"]),
        ("lock-closure", &["PN001"], &[], &["src/main.rs"]),
        ("async-deadlock", &["PN001"], &[], &["task1", "task2"]),
        (
            "condvar-closure",
            &["PN001", "PN005"],
            &["PN004"],
            &["src/main.rs"],
        ),
    ];
    for (pkg, req_rules, forbid_rules, req_snippets) in sync_deadlocks {
        let res = run_bench_case(
            &repo_root,
            &pn_bin,
            &shared_target,
            &out_root,
            &path_env,
            &format!("bench/deadlock/{pkg}"),
            pkg,
            pkg,
            "deadlock",
            "",
        );
        assert!(
            res.bug_count > 0,
            "expected deadlock bugs > 0 for `{pkg}`, got 0"
        );
        assert_sarif_rules(pkg, &res.report_dir, req_rules, forbid_rules, req_snippets);
    }

    // 2. Sync non-deadlocks (-m deadlock, expect bugs == 0)
    for pkg in [
        "call-no-deadlock",
        "wait-lock-no-deadlock",
        "async-no-deadlock",
        "correlated-flag-no-deadlock",
        "vec-mutex-shards-ok",
    ] {
        let res = run_bench_case(
            &repo_root,
            &pn_bin,
            &shared_target,
            &out_root,
            &path_env,
            &format!("bench/deadlock/{pkg}"),
            pkg,
            pkg,
            "deadlock",
            "",
        );
        assert_eq!(
            res.bug_count, 0,
            "expected 0 deadlock bugs for safe crate `{pkg}`, got {}",
            res.bug_count
        );
    }

    // 3. Data races (-m datarace, expect PN010 formal Petri-net findings)
    for pkg in ["unsafe-write-read", "unsafe-write-write"] {
        let res = run_bench_case(
            &repo_root,
            &pn_bin,
            &shared_target,
            &out_root,
            &path_env,
            &format!("bench/data-race/{pkg}"),
            pkg,
            pkg,
            "datarace",
            "",
        );
        assert!(
            res.bug_count > 0,
            "expected data-race bugs > 0 for `{pkg}`, got 0"
        );
        assert_sarif_rules(pkg, &res.report_dir, &["PN010"], &[], &["src/main.rs"]);
        assert_sarif_rule_basis(pkg, &res.report_dir, "PN010", "petri_net_model_check");
    }

    let res_rr = run_bench_case(
        &repo_root,
        &pn_bin,
        &shared_target,
        &out_root,
        &path_env,
        "bench/data-race/unsafe-read-read-ok",
        "unsafe-read-read-ok",
        "unsafe-read-read-ok",
        "datarace",
        "",
    );
    assert_eq!(
        res_rr.bug_count, 0,
        "expected 0 data-race bugs for concurrent read-only `unsafe-read-read-ok`, got {}",
        res_rr.bug_count
    );

    // 4. Atomicity violations (-m atomic, expect PN020 static pattern lint findings)
    for pkg in [
        "av1-load-store-store",
        "av2-store-store-load",
        "av3-load-store-load",
        "weak-mp-relaxed",
    ] {
        let res = run_bench_case(
            &repo_root,
            &pn_bin,
            &shared_target,
            &out_root,
            &path_env,
            &format!("bench/atomic-violation/{pkg}"),
            pkg,
            pkg,
            "atomic",
            "",
        );
        assert!(
            res.bug_count > 0,
            "expected atomicity violation bugs > 0 for `{pkg}`, got 0"
        );
        assert_sarif_rules(pkg, &res.report_dir, &["PN020"], &[], &["src/main.rs"]);
        assert_sarif_rule_basis(pkg, &res.report_dir, "PN020", "static_pattern_lint");
    }

    // 5. Tokio async ecosystem suite
    let res = run_bench_case(
        &repo_root,
        &pn_bin,
        &shared_target,
        &out_root,
        &path_env,
        "bench/tokio-async/tokio-mutex-deadlock",
        "tokio-mutex-deadlock",
        "tokio-mutex-deadlock",
        "deadlock",
        "",
    );
    assert!(
        res.bug_count > 0,
        "expected bugs > 0 for `tokio-mutex-deadlock`, got 0"
    );
    assert_sarif_rules(
        "tokio-mutex-deadlock",
        &res.report_dir,
        &["PN001"],
        &[],
        &["src/main.rs"],
    );

    let res = run_bench_case(
        &repo_root,
        &pn_bin,
        &shared_target,
        &out_root,
        &path_env,
        "bench/tokio-async/tokio-mutex-ok",
        "tokio-mutex-ok",
        "tokio-mutex-ok",
        "all",
        "",
    );
    assert_eq!(
        res.bug_count, 0,
        "expected 0 bugs under `-m all` for `tokio-mutex-ok`, got {}",
        res.bug_count
    );

    let res = run_bench_case(
        &repo_root,
        &pn_bin,
        &shared_target,
        &out_root,
        &path_env,
        "bench/tokio-async/tokio-notify-lost-wakeup",
        "tokio-notify-lost-wakeup",
        "tokio-notify-lost-wakeup",
        "deadlock",
        "",
    );
    assert!(
        res.bug_count > 0,
        "expected bugs > 0 for `tokio-notify-lost-wakeup`, got 0"
    );
    assert_sarif_rules(
        "tokio-notify-lost-wakeup",
        &res.report_dir,
        &["PN005"],
        &[],
        &["src/main.rs"],
    );

    let res = run_bench_case(
        &repo_root,
        &pn_bin,
        &shared_target,
        &out_root,
        &path_env,
        "bench/tokio-async/tokio-mpsc-bounded-deadlock",
        "tokio-mpsc-bounded-deadlock",
        "tokio-mpsc-bounded-deadlock",
        "deadlock",
        "",
    );
    assert!(
        res.bug_count > 0,
        "expected bugs > 0 for `tokio-mpsc-bounded-deadlock`, got 0"
    );
    assert_sarif_rules(
        "tokio-mpsc-bounded-deadlock",
        &res.report_dir,
        &["PN001"],
        &[],
        &["src/main.rs"],
    );

    let res_dl = run_bench_case(
        &repo_root,
        &pn_bin,
        &shared_target,
        &out_root,
        &path_env,
        "bench/tokio-async/tokio-sync-lock-across-await",
        "tokio-sync-lock-across-await",
        "tokio-sync-lock-across-await-dl",
        "deadlock",
        "",
    );
    assert_eq!(
        res_dl.bug_count, 0,
        "expected 0 deadlock bugs for `tokio-sync-lock-across-await` under `-m deadlock`, got {}",
        res_dl.bug_count
    );

    let res_async = run_bench_case(
        &repo_root,
        &pn_bin,
        &shared_target,
        &out_root,
        &path_env,
        "bench/tokio-async/tokio-sync-lock-across-await",
        "tokio-sync-lock-across-await",
        "tokio-sync-lock-across-await-async",
        "async",
        "",
    );
    assert!(
        res_async.bug_count > 0,
        "expected async hazard bug > 0 for `tokio-sync-lock-across-await` under `-m async`, got 0"
    );
    assert_sarif_rules(
        "tokio-sync-lock-across-await-async",
        &res_async.report_dir,
        &["PN040"],
        &[],
        &["src/main.rs"],
    );

    let res_sel_ok = run_bench_case(
        &repo_root,
        &pn_bin,
        &shared_target,
        &out_root,
        &path_env,
        "bench/tokio-async/tokio-select-cancel-release-ok",
        "tokio-select-cancel-release-ok",
        "tokio-select-cancel-release-ok",
        "all",
        "",
    );
    assert_eq!(
        res_sel_ok.bug_count, 0,
        "expected 0 bugs under `-m all` for `tokio-select-cancel-release-ok`, got {}",
        res_sel_ok.bug_count
    );

    let res_sel_unsafe = run_bench_case(
        &repo_root,
        &pn_bin,
        &shared_target,
        &out_root,
        &path_env,
        "bench/tokio-async/tokio-select-cancel-unsafe",
        "tokio-select-cancel-unsafe",
        "tokio-select-cancel-unsafe",
        "async",
        "",
    );
    assert!(
        res_sel_unsafe.bug_count > 0,
        "expected cancel-safety bugs > 0 for `tokio-select-cancel-unsafe` under `-m async`, got 0"
    );
    assert_sarif_rules(
        "tokio-select-cancel-unsafe",
        &res_sel_unsafe.report_dir,
        &["PN042"],
        &[],
        &["src/main.rs"],
    );

    let res_blk_async = run_bench_case(
        &repo_root,
        &pn_bin,
        &shared_target,
        &out_root,
        &path_env,
        "bench/tokio-async/tokio-blocking-sleep-in-async",
        "tokio-blocking-sleep-in-async",
        "tokio-blocking-sleep-in-async",
        "async",
        "",
    );
    assert!(
        res_blk_async.bug_count > 0,
        "expected blocking-in-async bugs > 0 for `tokio-blocking-sleep-in-async` under `-m async`, got 0"
    );
    assert_sarif_rules(
        "tokio-blocking-sleep-in-async",
        &res_blk_async.report_dir,
        &["PN043"],
        &[],
        &["src/main.rs"],
    );
    assert_sarif_rule_basis(
        "tokio-blocking-sleep-in-async",
        &res_blk_async.report_dir,
        "PN043",
        "static_pattern_lint",
    );

    let res_orphan_dl = run_bench_case(
        &repo_root,
        &pn_bin,
        &shared_target,
        &out_root,
        &path_env,
        "bench/tokio-async/tokio-orphan-sender-hang",
        "tokio-orphan-sender-hang",
        "tokio-orphan-sender-hang-dl",
        "deadlock",
        "",
    );
    assert!(
        res_orphan_dl.bug_count > 0,
        "expected deadlock bugs > 0 for `tokio-orphan-sender-hang` under `-m deadlock`, got 0"
    );
    assert_sarif_rules(
        "tokio-orphan-sender-hang-dl",
        &res_orphan_dl.report_dir,
        &["PN001"],
        &[],
        &["src/main.rs"],
    );

    let res_orphan_async = run_bench_case(
        &repo_root,
        &pn_bin,
        &shared_target,
        &out_root,
        &path_env,
        "bench/tokio-async/tokio-orphan-sender-hang",
        "tokio-orphan-sender-hang",
        "tokio-orphan-sender-hang-async",
        "async",
        "",
    );
    assert!(
        res_orphan_async.bug_count > 0,
        "expected async shutdown-hang bugs > 0 for `tokio-orphan-sender-hang` under `-m async`, got 0"
    );
    assert_sarif_rules(
        "tokio-orphan-sender-hang-async",
        &res_orphan_async.report_dir,
        &["PN044"],
        &[],
        &["src/main.rs"],
    );

    let res_sel_dl = run_bench_case(
        &repo_root,
        &pn_bin,
        &shared_target,
        &out_root,
        &path_env,
        "bench/tokio-async/tokio-select-branch-deadlock",
        "tokio-select-branch-deadlock",
        "tokio-select-branch-deadlock",
        "deadlock",
        "",
    );
    assert!(
        res_sel_dl.bug_count > 0,
        "expected deadlock bugs > 0 for `tokio-select-branch-deadlock`, got 0"
    );
    assert_sarif_rules(
        "tokio-select-branch-deadlock",
        &res_sel_dl.report_dir,
        &["PN001"],
        &[],
        &["src/main.rs"],
    );

    let res_cross_dl = run_bench_case(
        &repo_root,
        &pn_bin,
        &shared_target,
        &out_root,
        &path_env,
        "bench/tokio-async/cross-domain-thread-task-deadlock",
        "cross-domain-thread-task-deadlock",
        "cross-domain-thread-task-deadlock",
        "deadlock",
        "",
    );
    assert!(
        res_cross_dl.bug_count > 0,
        "expected deadlock bugs > 0 for `cross-domain-thread-task-deadlock`, got 0"
    );
    assert_sarif_rules(
        "cross-domain-thread-task-deadlock",
        &res_cross_dl.report_dir,
        &["PN001"],
        &[],
        &["src/main.rs"],
    );

    let res_cross_ok = run_bench_case(
        &repo_root,
        &pn_bin,
        &shared_target,
        &out_root,
        &path_env,
        "bench/tokio-async/cross-domain-thread-task-ok",
        "cross-domain-thread-task-ok",
        "cross-domain-thread-task-ok",
        "all",
        "",
    );
    assert_eq!(
        res_cross_ok.bug_count, 0,
        "expected 0 bugs for `cross-domain-thread-task-ok`, got {}",
        res_cross_ok.bug_count
    );

    let res_timer_ok_default = run_bench_case(
        &repo_root,
        &pn_bin,
        &shared_target,
        &out_root,
        &path_env,
        "bench/tokio-async/tokio-timer-order-ok",
        "tokio-timer-order-ok",
        "tokio-timer-order-ok-default",
        "deadlock",
        "",
    );
    assert!(
        res_timer_ok_default.bug_count > 0,
        "expected deadlock bugs > 0 for `tokio-timer-order-ok` without --timer-order, got 0"
    );
    assert_sarif_rules(
        "tokio-timer-order-ok-default",
        &res_timer_ok_default.report_dir,
        &["PN001"],
        &[],
        &["src/main.rs"],
    );

    let res_timer_ok_ordered = run_bench_case(
        &repo_root,
        &pn_bin,
        &shared_target,
        &out_root,
        &path_env,
        "bench/tokio-async/tokio-timer-order-ok",
        "tokio-timer-order-ok",
        "tokio-timer-order-ok-ordered",
        "all",
        "--timer-order",
    );
    assert_eq!(
        res_timer_ok_ordered.bug_count, 0,
        "expected 0 bugs for `tokio-timer-order-ok` with --timer-order, got {}",
        res_timer_ok_ordered.bug_count
    );

    let res_timer_dl = run_bench_case(
        &repo_root,
        &pn_bin,
        &shared_target,
        &out_root,
        &path_env,
        "bench/tokio-async/tokio-timer-order-deadlock",
        "tokio-timer-order-deadlock",
        "tokio-timer-order-deadlock",
        "deadlock",
        "--timer-order",
    );
    assert!(
        res_timer_dl.bug_count > 0,
        "expected deadlock bugs > 0 for `tokio-timer-order-deadlock` with --timer-order, got 0"
    );
    assert_sarif_rules(
        "tokio-timer-order-deadlock",
        &res_timer_dl.report_dir,
        &["PN001"],
        &[],
        &["src/main.rs"],
    );

    let res_rw_sandwich = run_bench_case(
        &repo_root,
        &pn_bin,
        &shared_target,
        &out_root,
        &path_env,
        "bench/tokio-async/tokio-rwlock-writer-sandwich-deadlock",
        "tokio-rwlock-writer-sandwich-deadlock",
        "tokio-rwlock-writer-sandwich-deadlock",
        "deadlock",
        "",
    );
    assert!(
        res_rw_sandwich.bug_count > 0,
        "expected deadlock bugs > 0 for `tokio-rwlock-writer-sandwich-deadlock`, got 0"
    );
    assert_sarif_rules(
        "tokio-rwlock-writer-sandwich-deadlock",
        &res_rw_sandwich.report_dir,
        &["PN001"],
        &[],
        &["src/main.rs"],
    );

    let res_custom_drop = run_bench_case(
        &repo_root,
        &pn_bin,
        &shared_target,
        &out_root,
        &path_env,
        "bench/deadlock/custom-drop-lock-deadlock",
        "custom-drop-lock-deadlock",
        "custom-drop-lock-deadlock",
        "deadlock",
        "",
    );
    assert!(
        res_custom_drop.bug_count > 0,
        "expected deadlock bugs > 0 for `custom-drop-lock-deadlock`, got 0"
    );
    assert_sarif_rules(
        "custom-drop-lock-deadlock",
        &res_custom_drop.report_dir,
        &["PN001"],
        &[],
        &["src/main.rs"],
    );

    let res_indirect = run_bench_case(
        &repo_root,
        &pn_bin,
        &shared_target,
        &out_root,
        &path_env,
        "bench/deadlock/fn-ptr-indirect-deadlock",
        "fn-ptr-indirect-deadlock",
        "fn-ptr-indirect-deadlock",
        "deadlock",
        "",
    );
    assert!(
        res_indirect.bug_count > 0,
        "expected deadlock bugs > 0 for `fn-ptr-indirect-deadlock`, got 0"
    );
    assert_sarif_rules(
        "fn-ptr-indirect-deadlock",
        &res_indirect.report_dir,
        &["PN001"],
        &[],
        &["src/main.rs"],
    );

    let res_loop_mpsc = run_bench_case(
        &repo_root,
        &pn_bin,
        &shared_target,
        &out_root,
        &path_env,
        "bench/tokio-async/tokio-loop-bounded-mpsc-deadlock",
        "tokio-loop-bounded-mpsc-deadlock",
        "tokio-loop-bounded-mpsc-deadlock",
        "deadlock",
        "",
    );
    assert!(
        res_loop_mpsc.bug_count > 0,
        "expected deadlock bugs > 0 for `tokio-loop-bounded-mpsc-deadlock`, got 0"
    );
    assert_sarif_rules(
        "tokio-loop-bounded-mpsc-deadlock",
        &res_loop_mpsc.report_dir,
        &["PN001"],
        &[],
        &["src/main.rs"],
    );

    let res_enum_cegar = run_bench_case(
        &repo_root,
        &pn_bin,
        &shared_target,
        &out_root,
        &path_env,
        "bench/deadlock/correlated-enum-cegar-ok",
        "correlated-enum-cegar-ok",
        "correlated-enum-cegar-ok",
        "deadlock",
        "",
    );
    assert_eq!(
        res_enum_cegar.bug_count, 0,
        "expected 0 deadlock bugs after CEGAR refinement on `correlated-enum-cegar-ok`, got {}",
        res_enum_cegar.bug_count
    );

    let res_shared_helper = run_bench_case(
        &repo_root,
        &pn_bin,
        &shared_target,
        &out_root,
        &path_env,
        "bench/deadlock/shared-helper-summary-ok",
        "shared-helper-summary-ok",
        "shared-helper-summary-ok",
        "deadlock",
        "",
    );
    assert_eq!(
        res_shared_helper.bug_count, 0,
        "expected 0 deadlock bugs for `shared-helper-summary-ok`, got {}",
        res_shared_helper.bug_count
    );

    // 6. Custom temporal formula DSL & rich output artifact verification
    let spec_intra = run_bench_case(
        &repo_root,
        &pn_bin,
        &shared_target,
        &out_root,
        &path_env,
        "bench/deadlock/intra",
        "intra",
        "intra-spec",
        "check",
        "--spec 'INV: !deadlocked'",
    );
    assert!(
        spec_intra.bug_count > 0,
        "expected spec violation on `intra` for `INV: !deadlocked`, got 0"
    );
    assert_sarif_rules(
        "intra-spec",
        &spec_intra.report_dir,
        &["PN050"],
        &[],
        &["src/main.rs"],
    );

    let html_path = spec_intra.report_dir.join("report.html");
    let html = std::fs::read_to_string(&html_path)
        .unwrap_or_else(|e| panic!("failed to read `{}`: {}", html_path.display(), e));
    assert!(!html.is_empty(), "report.html should not be empty");
    assert!(
        !html.contains("http://") && !html.contains("https://"),
        "report.html must be strictly offline self-contained without http(s) URLs"
    );

    let sarif_path = spec_intra.report_dir.join("report.sarif");
    let sarif_raw = std::fs::read_to_string(&sarif_path)
        .unwrap_or_else(|e| panic!("failed to read `{}`: {}", sarif_path.display(), e));
    let sarif_json: serde_json::Value = serde_json::from_str(&sarif_raw)
        .unwrap_or_else(|e| panic!("report.sarif is not valid JSON: {e}"));
    assert_eq!(sarif_json["version"], "2.1.0");

    let summary_path = spec_intra.report_dir.join("summary.json");
    let summary_raw = std::fs::read_to_string(&summary_path)
        .unwrap_or_else(|e| panic!("failed to read `{}`: {}", summary_path.display(), e));
    assert!(
        summary_raw.contains("\"p_invariants\""),
        "summary.json should include `p_invariants`"
    );

    let spec_report_path = spec_intra.report_dir.join("spec_report.txt");
    let spec_report_txt = std::fs::read_to_string(&spec_report_path)
        .unwrap_or_else(|e| panic!("failed to read `{}`: {}", spec_report_path.display(), e));
    assert!(
        spec_report_txt.contains("Result: BUG FOUND") && spec_report_txt.contains("PN050"),
        "spec_report.txt must report PN050 violation:\n{spec_report_txt}"
    );

    let slice_path = spec_intra.report_dir.join("incident_1_slice.dot");
    let slice_raw = std::fs::read_to_string(&slice_path)
        .unwrap_or_else(|e| panic!("failed to read `{}`: {}", slice_path.display(), e));
    assert!(
        slice_raw.contains("digraph"),
        "incident_1_slice.dot should be a DOT digraph"
    );
    assert!(
        !slice_raw.contains("\\\\n[init="),
        "incident_1_slice.dot must not double-escape \\n in initial-token place labels:\n{slice_raw}"
    );

    // CTL custom specification (whose finding carries trace steps rather than direct spans)
    // must populate SARIF `locations` via trace-step anchor fallback.
    let spec_ctl = run_bench_case(
        &repo_root,
        &pn_bin,
        &shared_target,
        &out_root,
        &path_env,
        "bench/deadlock/intra",
        "intra",
        "intra-ctl-spec",
        "check",
        "--spec 'CTL: AG(!deadlocked)'",
    );
    assert!(
        spec_ctl.bug_count > 0,
        "expected CTL spec violation on `intra` for `CTL: AG(!deadlocked)`, got 0"
    );
    let ctl_sarif_raw = std::fs::read_to_string(spec_ctl.report_dir.join("report.sarif"))
        .expect("read CTL report.sarif");
    let ctl_sarif: serde_json::Value =
        serde_json::from_str(&ctl_sarif_raw).expect("valid CTL report.sarif");
    let ctl_locs = ctl_sarif["runs"][0]["results"][0]["locations"]
        .as_array()
        .expect("CTL PN050 finding must populate SARIF locations via trace fallback");
    assert!(
        !ctl_locs.is_empty(),
        "CTL PN050 SARIF locations must be non-empty"
    );

    let spec_ok = run_bench_case(
        &repo_root,
        &pn_bin,
        &shared_target,
        &out_root,
        &path_env,
        "bench/deadlock/call-no-deadlock",
        "call-no-deadlock",
        "call-no-deadlock-spec",
        "check",
        "--spec 'INV: !deadlocked'",
    );
    assert_eq!(
        spec_ok.bug_count, 0,
        "expected 0 spec violations for `call-no-deadlock`, got {}",
        spec_ok.bug_count
    );

    // 7. Layered cross-crate MIR expansion policy across Cargo workspace members
    let res_ws_default = run_bench_case(
        &repo_root,
        &pn_bin,
        &shared_target,
        &out_root,
        &path_env,
        "bench/workspace-deadlock",
        "workspace-deadlock",
        "workspace-deadlock-default",
        "deadlock",
        "",
    );
    assert!(
        res_ws_default.bug_count > 0,
        "expected cross-crate deadlock bugs > 0 under default Workspace scope, got 0"
    );
    assert_sarif_rules(
        "workspace-deadlock-default",
        &res_ws_default.report_dir,
        &["PN001"],
        &[],
        &["store/src/lib.rs", "ga#", "gb#"],
    );

    let res_ws_local = run_bench_case(
        &repo_root,
        &pn_bin,
        &shared_target,
        &out_root,
        &path_env,
        "bench/workspace-deadlock",
        "workspace-deadlock",
        "workspace-deadlock-local",
        "deadlock",
        "--expand-scope local",
    );
    assert_eq!(
        res_ws_local.bug_count, 0,
        "expected 0 bugs under `--expand-scope local`, got {}",
        res_ws_local.bug_count
    );

    let res_ws_explicit = run_bench_case(
        &repo_root,
        &pn_bin,
        &shared_target,
        &out_root,
        &path_env,
        "bench/workspace-deadlock",
        "workspace-deadlock",
        "workspace-deadlock-explicit",
        "deadlock",
        "--expand-scope local --expand-crates ws-store",
    );
    assert!(
        res_ws_explicit.bug_count > 0,
        "expected cross-crate deadlock bugs > 0 under `--expand-scope local --expand-crates ws-store`, got 0"
    );
    assert_sarif_rules(
        "workspace-deadlock-explicit",
        &res_ws_explicit.report_dir,
        &["PN001"],
        &[],
        &["store/src/lib.rs", "ga#", "gb#"],
    );

    let res_ws_blacklisted = run_bench_case(
        &repo_root,
        &pn_bin,
        &shared_target,
        &out_root,
        &path_env,
        "bench/workspace-deadlock",
        "workspace-deadlock",
        "workspace-deadlock-blacklisted",
        "deadlock",
        "--crate-blacklist ws_store",
    );
    assert_eq!(
        res_ws_blacklisted.bug_count, 0,
        "expected 0 bugs under `--crate-blacklist ws_store`, got {}",
        res_ws_blacklisted.bug_count
    );

    let _ = std::fs::remove_dir_all(&out_root);
}

#[test]
fn entry_fn_required_negative_and_example_suite() {
    let pn_bin = PathBuf::from(env!("CARGO_BIN_EXE_pn"));
    let path_env = dynamic_lib_env();
    let shared_target = std::env::temp_dir().join("conc_bug_dect_entry_gate_target");
    let src_root = std::env::temp_dir().join(format!(
        "conc_bug_dect_entry_gate_src_{}",
        std::process::id()
    ));
    let out_root = std::env::temp_dir().join(format!(
        "conc_bug_dect_entry_gate_out_{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&src_root);
    let _ = std::fs::remove_dir_all(&out_root);
    std::fs::create_dir_all(&shared_target).expect("create shared target dir");
    std::fs::create_dir_all(src_root.join("src")).expect("create src dir");
    std::fs::create_dir_all(src_root.join("examples")).expect("create examples dir");
    std::fs::create_dir_all(&out_root).expect("create out root");

    let manifest = src_root.join("Cargo.toml");
    std::fs::write(
        &manifest,
        r#"[package]
name = "entry-gate-lib"
version = "0.1.0"
edition = "2021"

[workspace]
"#,
    )
    .expect("write Cargo.toml");

    std::fs::write(
        src_root.join("src/lib.rs"),
        r#"use std::sync::Mutex;

pub struct DualLock {
    a: Mutex<i32>,
    b: Mutex<i32>,
}

impl DualLock {
    pub fn new() -> Self {
        Self {
            a: Mutex::new(0),
            b: Mutex::new(0),
        }
    }

    pub fn lock_ab(&self) {
        let _ga = self.a.lock().unwrap();
        let _gb = self.b.lock().unwrap();
    }

    pub fn lock_ba(&self) {
        let _gb = self.b.lock().unwrap();
        let _ga = self.a.lock().unwrap();
    }
}

#[cfg(test)]
mod tests {
    use super::DualLock;
    use std::sync::Arc;
    use std::thread;

    #[test]
    fn test_abba_deadlock() {
        let d = Arc::new(DualLock::new());
        let d1 = Arc::clone(&d);
        let t1 = thread::spawn(move || d1.lock_ab());
        let d2 = Arc::clone(&d);
        let t2 = thread::spawn(move || d2.lock_ba());
        let _ = t1.join();
        let _ = t2.join();
    }
}
"#,
    )
    .expect("write src/lib.rs");

    std::fs::write(
        src_root.join("examples/demo_deadlock.rs"),
        r#"use entry_gate_lib::DualLock;
use std::sync::Arc;
use std::thread;

fn main() {
    let d = Arc::new(DualLock::new());
    let d1 = Arc::clone(&d);
    let t1 = thread::spawn(move || d1.lock_ab());
    let d2 = Arc::clone(&d);
    let t2 = thread::spawn(move || d2.lock_ba());
    let _ = t1.join();
    let _ = t2.join();
}
"#,
    )
    .expect("write examples/demo_deadlock.rs");

    // 1. Standalone library crate (no `fn main()`) MUST be skipped cleanly with no report.
    let _ = Command::new("cargo")
        .args(["clean", "-p", "entry-gate-lib", "--manifest-path"])
        .arg(&manifest)
        .env("CARGO_TARGET_DIR", &shared_target)
        .env(path_env.0, &path_env.1)
        .output();
    let lib_out = out_root.join("lib-only");
    std::fs::create_dir_all(&lib_out).expect("create lib_out");
    let lib_flags = format!(
        "-p entry-gate-lib -m deadlock --pn-analysis-dir {}",
        to_forward_slashes(&lib_out)
    );
    let lib_run = Command::new("cargo")
        .args(["build", "--lib", "--manifest-path"])
        .arg(&manifest)
        .env("CARGO_TARGET_DIR", &shared_target)
        .env("RUSTC_WRAPPER", &pn_bin)
        .env("PN_FLAGS", &lib_flags)
        .env(path_env.0, &path_env.1)
        .output()
        .expect("run cargo build --lib under pn");
    assert!(
        lib_run.status.success(),
        "cargo build --lib should succeed cleanly when skipped:\nstderr:\n{}",
        String::from_utf8_lossy(&lib_run.stderr)
    );
    assert!(
        !lib_out.join("entry-gate-lib/report.txt").exists(),
        "library crate without fn main() must NOT emit a report"
    );

    // 2. Test harness (`cargo test --no-run`) MUST be skipped cleanly with no report.
    let test_out = out_root.join("test-harness");
    std::fs::create_dir_all(&test_out).expect("create test_out");
    let test_flags = format!(
        "-p entry-gate-lib -m deadlock --pn-analysis-dir {}",
        to_forward_slashes(&test_out)
    );
    let test_run = Command::new("cargo")
        .args(["test", "--no-run", "--manifest-path"])
        .arg(&manifest)
        .env("CARGO_TARGET_DIR", &shared_target)
        .env("RUSTC_WRAPPER", &pn_bin)
        .env("PN_FLAGS", &test_flags)
        .env(path_env.0, &path_env.1)
        .output()
        .expect("run cargo test --no-run under pn");
    assert!(
        test_run.status.success(),
        "cargo test --no-run should succeed cleanly when skipped:\nstderr:\n{}",
        String::from_utf8_lossy(&test_run.stderr)
    );
    assert!(
        !test_out.join("entry-gate-lib/report.txt").exists(),
        "#[test] harness must NOT emit a report"
    );

    // 3. Executable example binary (`--example demo_deadlock`, has `fn main()`) MUST be analyzed
    //    and expand into its package library (`entry_gate_lib`) to detect the AB-BA deadlock.
    let _ = Command::new("cargo")
        .args(["clean", "-p", "entry-gate-lib", "--manifest-path"])
        .arg(&manifest)
        .env("CARGO_TARGET_DIR", &shared_target)
        .env(path_env.0, &path_env.1)
        .output();
    let ex_out = out_root.join("example-bin");
    std::fs::create_dir_all(&ex_out).expect("create ex_out");
    let ex_flags = format!(
        "-p entry-gate-lib --example demo_deadlock -m deadlock --pn-analysis-dir {}",
        to_forward_slashes(&ex_out)
    );
    let ex_run = Command::new("cargo")
        .args(["build", "--example", "demo_deadlock", "--manifest-path"])
        .arg(&manifest)
        .env("CARGO_TARGET_DIR", &shared_target)
        .env("RUSTC_WRAPPER", &pn_bin)
        .env("PN_FLAGS", &ex_flags)
        .env(path_env.0, &path_env.1)
        .output()
        .expect("run cargo build --example demo_deadlock under pn");
    assert!(
        ex_run.status.success(),
        "cargo build --example demo_deadlock failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&ex_run.stdout),
        String::from_utf8_lossy(&ex_run.stderr)
    );
    let ex_report_dir = ex_out.join("demo_deadlock");
    assert_sarif_rules(
        "entry-gate-example-demo-deadlock",
        &ex_report_dir,
        &["PN001"],
        &[],
        &["examples/demo_deadlock.rs", "src/lib.rs", "_ga#", "_gb#"],
    );
    eprintln!("[entry-gate] lib=skipped, test-harness=skipped, example=PN001 OK");

    let _ = std::fs::remove_dir_all(&src_root);
    let _ = std::fs::remove_dir_all(&out_root);
}

fn write_temp_crate(root: &Path, name: &str, deps: &str, main_rs: &str) -> PathBuf {
    let dir = root.join(name);
    let src = dir.join("src");
    std::fs::create_dir_all(&src).expect("create temp crate src dir");
    let cargo_toml = format!(
        "[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[workspace]\n\n[dependencies]\n{deps}\n"
    );
    std::fs::write(dir.join("Cargo.toml"), cargo_toml).expect("write temp Cargo.toml");
    std::fs::write(src.join("main.rs"), main_rs).expect("write temp main.rs");
    dir
}

#[test]
fn precision_negative_regression_suite() {
    let pn_bin = PathBuf::from(env!("CARGO_BIN_EXE_pn"));
    let path_env = dynamic_lib_env();
    // Dedicated target dir isolated from `end_to_end_regression_suite` so parallel test
    // execution never collides on Cargo locks or cached crate fingerprints.
    let shared_target = std::env::temp_dir().join("conc_bug_dect_precision_target");
    let src_root = std::env::temp_dir().join(format!(
        "conc_bug_dect_precision_src_{}",
        std::process::id()
    ));
    let out_root = std::env::temp_dir().join(format!(
        "conc_bug_dect_precision_out_{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&src_root);
    let _ = std::fs::remove_dir_all(&out_root);
    std::fs::create_dir_all(&shared_target).expect("create shared target dir");
    std::fs::create_dir_all(&src_root).expect("create temp src root");
    std::fs::create_dir_all(&out_root).expect("create temp out root");

    let cases: [(&str, &str, &str, &str); 5] = [
        (
            "disjoint-arg0-mutexes-ok",
            "",
            "deadlock",
            r#"use std::sync::{Arc, Mutex};
use std::thread;

fn lock_pair(a: &Mutex<i32>, b: &Mutex<i32>) {
    let _g1 = a.lock().unwrap();
    let _g2 = b.lock().unwrap();
}

fn main() {
    let a = Arc::new(Mutex::new(0));
    let b = Arc::new(Mutex::new(0));
    let c = Arc::new(Mutex::new(0));
    let d = Arc::new(Mutex::new(0));
    let (a1, b1) = (Arc::clone(&a), Arc::clone(&b));
    let (c1, d1) = (Arc::clone(&c), Arc::clone(&d));
    let t1 = thread::spawn(move || lock_pair(&a1, &b1));
    let t2 = thread::spawn(move || lock_pair(&d1, &c1));
    let _ = t1.join();
    let _ = t2.join();
}
"#,
        ),
        (
            "tokio-spawn-blocking-ok",
            "tokio = { version = \"1\", features = [\"rt-multi-thread\", \"macros\", \"sync\", \"time\"] }",
            "async",
            r#"#[tokio::main]
async fn main() {
    let h = tokio::task::spawn_blocking(|| {
        std::thread::sleep(std::time::Duration::from_millis(1));
    });
    let _ = h.await;
}
"#,
        ),
        (
            "condvar-wait-unwrap-ok",
            "",
            "deadlock",
            r#"use std::sync::{Arc, Condvar, Mutex};
use std::thread;

fn main() {
    let pair = Arc::new((Mutex::new(false), Condvar::new()));
    let p2 = Arc::clone(&pair);
    let t = thread::spawn(move || {
        let (lock, cvar) = &*p2;
        let mut started = lock.lock().unwrap();
        *started = true;
        cvar.notify_one();
    });
    let (lock, cvar) = &*pair;
    let mut started = lock.lock().unwrap();
    while !*started {
        started = cvar.wait(started).unwrap();
    }
    drop(started);
    let _ = t.join();
}
"#,
        ),
        (
            "custom-load-not-atomic-ok",
            "",
            "atomic",
            r#"use std::sync::Arc;
use std::thread;

struct Custom(usize);
impl Custom {
    fn load(&self, x: usize) -> usize {
        self.0 + x
    }
    fn store(&self, _x: usize, _y: usize) {}
}

fn main() {
    let c = Arc::new(Custom(1));
    let c2 = Arc::clone(&c);
    let t = thread::spawn(move || {
        let _ = c2.load(0);
        c2.store(1, 0);
    });
    let _ = c.load(0);
    c.store(2, 0);
    let _ = t.join();
}
"#,
        ),
        (
            "factory-helper-distinct-locks-ok",
            "",
            "deadlock",
            r#"use std::sync::{Arc, Mutex};
use std::thread;

fn make_lock() -> Arc<Mutex<i32>> {
    Arc::new(Mutex::new(0))
}

struct Counter {
    mu: Mutex<i32>,
}

fn make_counter() -> Counter {
    Counter { mu: Mutex::new(0) }
}

fn main() {
    let a = make_lock();
    let b = make_lock();
    let a2 = Arc::clone(&a);
    let b2 = Arc::clone(&b);
    let t = thread::spawn(move || {
        let _g1 = a2.lock().unwrap();
        let _g2 = b2.lock().unwrap();
    });
    let c1 = make_counter();
    let c2 = make_counter();
    let _g3 = c1.mu.lock().unwrap();
    let _g4 = c2.mu.lock().unwrap();
    let _ = t.join();
}
"#,
        ),
    ];

    for (name, deps, mode, src) in cases {
        let crate_dir = write_temp_crate(&src_root, name, deps, src);
        let manifest = crate_dir.join("Cargo.toml");
        let _ = Command::new("cargo")
            .args(["clean", "-p", name, "--manifest-path"])
            .arg(&manifest)
            .env("CARGO_TARGET_DIR", &shared_target)
            .env(path_env.0, &path_env.1)
            .output();
        let report_dir = out_root.join(name);
        std::fs::create_dir_all(&report_dir).expect("create report dir");
        let pn_flags = format!(
            "-m {mode} -p {name} --pn-analysis-dir {}",
            to_forward_slashes(&out_root)
        );
        let output = Command::new("cargo")
            .args(["build", "--manifest-path"])
            .arg(&manifest)
            .env("CARGO_TARGET_DIR", &shared_target)
            .env("RUSTC_WRAPPER", &pn_bin)
            .env("PN_FLAGS", &pn_flags)
            .env(path_env.0, &path_env.1)
            .output()
            .unwrap_or_else(|e| panic!("failed to run cargo build for {name}: {e}"));
        assert!(
            output.status.success(),
            "cargo build failed for `{name}`:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        let report_path = out_root.join(name).join("report.txt");
        let report_txt = std::fs::read_to_string(&report_path).unwrap_or_else(|e| {
            panic!("missing report.txt for `{name}`: {e}")
        });
        let bug_count = parse_bug_count(&report_txt)
            .unwrap_or_else(|| panic!("missing Bug count in report for `{name}`:\n{report_txt}"));
        eprintln!("[precision] {name:<32} mode={mode:<8} -> Bug count: {bug_count}");
        if name == "tokio-spawn-blocking-ok" {
            assert!(
                !report_txt.contains("PN043"),
                "expected no PN043 for `{name}`, got:\n{report_txt}"
            );
            assert_eq!(
                bug_count, 0,
                "expected 0 bugs for `{name}`, got {bug_count}:\n{report_txt}"
            );
        } else if name == "condvar-wait-unwrap-ok" {
            // `while !*started` intentionally over-approximates mutex-guarded data
            // conditions (so `PN005`/`PN001` may fire), while `cvar.wait(started).unwrap()`
            // must never emit a spurious `PN004` double-lock.
            assert!(
                !report_txt.contains("PN004") && !report_txt.contains("Double-lock"),
                "expected no PN004 double-lock for `{name}`, got:\n{report_txt}"
            );
        } else {
            assert_eq!(
                bug_count, 0,
                "expected 0 bugs for `{name}`, got {bug_count}:\n{report_txt}"
            );
        }
    }

    let _ = std::fs::remove_dir_all(&src_root);
    let _ = std::fs::remove_dir_all(&out_root);
}

#[test]
fn correctness_and_basis_e2e_regression_suite() {
    let pn_bin = PathBuf::from(env!("CARGO_BIN_EXE_pn"));
    let path_env = dynamic_lib_env();
    let shared_target = std::env::temp_dir().join("conc_bug_dect_correctness_target");
    let src_root = std::env::temp_dir().join(format!(
        "conc_bug_dect_correctness_src_{}",
        std::process::id()
    ));
    let out_root = std::env::temp_dir().join(format!(
        "conc_bug_dect_correctness_out_{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&src_root);
    let _ = std::fs::remove_dir_all(&out_root);
    std::fs::create_dir_all(&shared_target).expect("create shared target dir");
    std::fs::create_dir_all(&src_root).expect("create temp src root");
    std::fs::create_dir_all(&out_root).expect("create temp out root");

    let cases: [(&str, &str, &str); 6] = [
        (
            "raw-ptr-mut-ref-datarace-bug",
            "datarace",
            r#"use std::thread;

#[derive(Clone, Copy)]
struct SendPtr(*mut i32);
unsafe impl Send for SendPtr {}

fn main() {
    let mut val = Box::new(0i32);
    let p = SendPtr(&mut *val as *mut i32);
    let t1 = thread::spawn(move || {
        let p = p;
        unsafe {
            let r = &mut *p.0;
            *r = 42;
        }
    });
    let t2 = thread::spawn(move || {
        let p = p;
        unsafe {
            let _v = *p.0;
        }
    });
    let _ = t1.join();
    let _ = t2.join();
}
"#,
        ),
        (
            "condvar-notify-one-lost-wakeup-bug",
            "deadlock",
            r#"use std::sync::{Arc, Condvar, Mutex};
use std::thread;

fn main() {
    let pair = Arc::new((Mutex::new(false), Condvar::new()));
    let p1 = Arc::clone(&pair);
    let p2 = Arc::clone(&pair);
    let t1 = thread::spawn(move || {
        let (lock, cvar) = &*p1;
        let guard = lock.lock().unwrap();
        let _guard = cvar.wait(guard).unwrap();
    });
    let t2 = thread::spawn(move || {
        let (_, cvar) = &*p2;
        cvar.notify_one();
    });
    let _ = t1.join();
    let _ = t2.join();
}
"#,
        ),
        (
            "weakmp-mutex-synced-ok",
            "atomic",
            r#"use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;

struct Shared {
    mu: Mutex<()>,
    data: AtomicUsize,
    flag: AtomicUsize,
}

fn main() {
    let s = Arc::new(Shared {
        mu: Mutex::new(()),
        data: AtomicUsize::new(0),
        flag: AtomicUsize::new(0),
    });
    let s1 = Arc::clone(&s);
    let s2 = Arc::clone(&s);
    let t1 = thread::spawn(move || {
        let _g = s1.mu.lock().unwrap();
        s1.data.store(42, Ordering::Relaxed);
        s1.flag.store(1, Ordering::Relaxed);
    });
    let t2 = thread::spawn(move || {
        let _g = s2.mu.lock().unwrap();
        let _f = s2.flag.load(Ordering::Relaxed);
        let _d = s2.data.load(Ordering::Relaxed);
    });
    let _ = t1.join();
    let _ = t2.join();
}
"#,
        ),
        (
            "weakmp-unsynced-bug",
            "atomic",
            r#"use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::thread;

struct Shared {
    data: AtomicUsize,
    flag: AtomicUsize,
}

fn main() {
    let s = Arc::new(Shared {
        data: AtomicUsize::new(0),
        flag: AtomicUsize::new(0),
    });
    let s1 = Arc::clone(&s);
    let s2 = Arc::clone(&s);
    let t1 = thread::spawn(move || {
        s1.data.store(42, Ordering::Relaxed);
        s1.flag.store(1, Ordering::Relaxed);
    });
    let t2 = thread::spawn(move || {
        let _f = s2.flag.load(Ordering::Relaxed);
        let _d = s2.data.load(Ordering::Relaxed);
    });
    let _ = t1.join();
    let _ = t2.join();
}
"#,
        ),
        (
            "spin-livelock-soundness-bug",
            "soundness",
            r#"use std::sync::atomic::{AtomicBool, Ordering};

fn main() {
    let flag = AtomicBool::new(false);
    if std::env::args().len() > 99 {
        return;
    }
    loop {
        let _ = flag.load(Ordering::Relaxed);
        flag.store(false, Ordering::Relaxed);
    }
}
"#,
        ),
        (
            "once-reentrant-zero-capture-deadlock-bug",
            "deadlock",
            r#"use std::sync::Once;
use std::thread;

static INIT_ONCE: Once = Once::new();
static mut INIT_VAL: usize = 0;

fn init() {
    let nested = get();
    unsafe {
        INIT_VAL = nested + 1;
    }
}

fn get() -> usize {
    INIT_ONCE.call_once(|| {
        init();
    });
    unsafe { INIT_VAL }
}

fn main() {
    let t = thread::spawn(|| {
        let v = get();
        std::hint::black_box(v);
    });
    let _ = t.join();
}
"#,
        ),
    ];

    for (name, mode, src) in cases {
        let crate_dir = write_temp_crate(&src_root, name, "", src);
        let manifest = crate_dir.join("Cargo.toml");
        let _ = Command::new("cargo")
            .args(["clean", "-p", name, "--manifest-path"])
            .arg(&manifest)
            .env("CARGO_TARGET_DIR", &shared_target)
            .env(path_env.0, &path_env.1)
            .output();
        let report_dir = out_root.join(name);
        std::fs::create_dir_all(&report_dir).expect("create report dir");
        let pn_flags = format!(
            "-m {mode} -p {name} --pn-analysis-dir {}",
            to_forward_slashes(&out_root)
        );
        let output = Command::new("cargo")
            .args(["build", "--manifest-path"])
            .arg(&manifest)
            .env("CARGO_TARGET_DIR", &shared_target)
            .env("RUSTC_WRAPPER", &pn_bin)
            .env("PN_FLAGS", &pn_flags)
            .env(path_env.0, &path_env.1)
            .output()
            .unwrap_or_else(|e| panic!("failed to run cargo build for {name}: {e}"));
        assert!(
            output.status.success(),
            "cargo build failed for `{name}`:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        let report_txt = std::fs::read_to_string(report_dir.join("report.txt"))
            .unwrap_or_else(|e| panic!("missing report.txt for `{name}`: {e}"));
        let summary_txt = std::fs::read_to_string(report_dir.join("summary.json"))
            .unwrap_or_else(|e| panic!("missing summary.json for `{name}`: {e}"));
        let summary: serde_json::Value =
            serde_json::from_str(&summary_txt).expect("valid summary.json");
        let bug_count = parse_bug_count(&report_txt)
            .unwrap_or_else(|| panic!("missing Bug count for `{name}`:\n{report_txt}"));
        eprintln!("[correctness] {name:<36} mode={mode:<8} -> Bug count: {bug_count}");

        match name {
            "raw-ptr-mut-ref-datarace-bug" => {
                assert!(
                    bug_count >= 1 && report_txt.contains("PN010"),
                    "expected PN010 DataRace for `&mut *raw_ptr` write vs read:\n{report_txt}"
                );
                assert!(summary["metrics"]["formal_findings_count"].as_u64().unwrap_or(0) >= 1);
                assert_eq!(summary["metrics"]["static_lint_findings_count"].as_u64().unwrap_or(99), 0);
            }
            "condvar-notify-one-lost-wakeup-bug" => {
                assert_sarif_rules(
                    name,
                    &report_dir,
                    &["PN005"],
                    &["PN004"],
                    &["src/main.rs"],
                );
                assert!(summary["metrics"]["formal_findings_count"].as_u64().unwrap_or(0) >= 1);
            }
            "weakmp-mutex-synced-ok" => {
                assert_eq!(
                    bug_count, 0,
                    "Mutex-synchronized Relaxed message passing must NOT report WeakMP:\n{report_txt}"
                );
            }
            "weakmp-unsynced-bug" => {
                assert!(
                    bug_count >= 1 && report_txt.contains("PN020"),
                    "Unsynchronized Relaxed message passing must report PN020 WeakMP:\n{report_txt}"
                );
                assert!(
                    report_txt.contains("Basis: static pattern lint"),
                    "PN020 report must explicitly disclose static pattern lint basis:\n{report_txt}"
                );
                assert!(summary["metrics"]["static_lint_findings_count"].as_u64().unwrap_or(0) >= 1);
                assert_eq!(summary["metrics"]["formal_findings_count"].as_u64().unwrap_or(99), 0);
            }
            "spin-livelock-soundness-bug" => {
                let soundness_txt = std::fs::read_to_string(report_dir.join("soundness_report.txt"))
                    .unwrap_or_else(|e| panic!("missing soundness_report.txt for `{name}`: {e}"));
                assert!(
                    soundness_txt.contains("Result: BUG FOUND") && soundness_txt.contains("PN007"),
                    "soundness_report.txt must contain PN007 Livelock (not silently drop it as OK):\n{soundness_txt}"
                );
                assert_sarif_rules(name, &report_dir, &["PN007"], &[], &["src/main.rs"]);
            }
            "once-reentrant-zero-capture-deadlock-bug" => {
                assert!(
                    bug_count >= 1,
                    "expected deadlock bug >= 1 for `{name}`, got 0:\n{report_txt}"
                );
                assert_sarif_rules(name, &report_dir, &["PN001"], &[], &["src/main.rs"]);
                assert!(summary["metrics"]["formal_findings_count"].as_u64().unwrap_or(0) >= 1);
            }
            _ => unreachable!(),
        }
    }

    let _ = std::fs::remove_dir_all(&src_root);
    let _ = std::fs::remove_dir_all(&out_root);
}

#[test]
fn unipn_export_e2e_lpn_and_data_profiles() {
    use pn_backend::unipn_bridge::unipn::{
        AnalysisConfig, BackendVerdict, BuiltinLpnBackend, ExternalCodec, JsonCodec, PnBackend,
        ProfileFlag, QuerySpec, UNIPN_MODEL_SCHEMA, UNIPN_REPORT_SCHEMA, UnipnReportEnvelope,
    };

    let pn_bin = PathBuf::from(env!("CARGO_BIN_EXE_pn"));
    let path_env = dynamic_lib_env();
    let shared_target = std::env::temp_dir().join("conc_bug_dect_unipn_target");
    let src_root = std::env::temp_dir().join(format!(
        "conc_bug_dect_unipn_src_{}",
        std::process::id()
    ));
    let out_root = std::env::temp_dir().join(format!(
        "conc_bug_dect_unipn_out_{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&src_root);
    let _ = std::fs::remove_dir_all(&out_root);
    std::fs::create_dir_all(&shared_target).expect("create shared target dir");
    std::fs::create_dir_all(&src_root).expect("create temp src root");
    std::fs::create_dir_all(&out_root).expect("create temp out root");

    let crate_name = "unipn-abba-deadlock";
    let src = r#"use std::sync::{Arc, Mutex};
use std::thread;

fn main() {
    let a = Arc::new(Mutex::new(0u32));
    let b = Arc::new(Mutex::new(0u32));
    let a1 = Arc::clone(&a);
    let b1 = Arc::clone(&b);
    let t1 = thread::spawn(move || {
        let _ga = a1.lock().unwrap();
        let _gb = b1.lock().unwrap();
    });
    let _gb = b.lock().unwrap();
    let _ga = a.lock().unwrap();
    let _ = t1.join();
}
"#;
    let crate_dir = write_temp_crate(&src_root, crate_name, "", src);
    let manifest = crate_dir.join("Cargo.toml");

    // 1. Export LPN profile across all 4 discrete formats (json, pnml, tina, lola) stopping after petrinet.
    let lpn_out = out_root.join("lpn");
    std::fs::create_dir_all(&lpn_out).expect("create lpn out dir");
    let _ = Command::new("cargo")
        .args(["clean", "-p", crate_name, "--manifest-path"])
        .arg(&manifest)
        .env("CARGO_TARGET_DIR", &shared_target)
        .env(path_env.0, &path_env.1)
        .output();
    let pn_flags_lpn = format!(
        "-m deadlock -p {crate_name} --stop-after petrinet --export-unipn json,pnml,tina,lola --unipn-profile lpn --pn-analysis-dir {}",
        to_forward_slashes(&lpn_out)
    );
    let output = Command::new("cargo")
        .args(["build", "--manifest-path"])
        .arg(&manifest)
        .env("CARGO_TARGET_DIR", &shared_target)
        .env("RUSTC_WRAPPER", &pn_bin)
        .env("PN_FLAGS", &pn_flags_lpn)
        .env(path_env.0, &path_env.1)
        .output()
        .expect("run cargo build for UniPN LPN export");
    assert!(
        output.status.success(),
        "UniPN LPN export build failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );

    let lpn_crate_dir = lpn_out.join(crate_name);
    let json_raw = std::fs::read_to_string(lpn_crate_dir.join("unipn_net.unipn.json"))
        .expect("missing unipn_net.unipn.json");
    assert!(json_raw.contains(UNIPN_MODEL_SCHEMA));
    assert!(lpn_crate_dir.join("unipn_net.pnml").is_file());
    assert!(lpn_crate_dir.join("unipn_net.net").is_file());
    assert!(lpn_crate_dir.join("unipn_net.lola").is_file());

    let manifest_raw = std::fs::read_to_string(lpn_crate_dir.join("unipn_net_manifest.json"))
        .expect("missing unipn_net_manifest.json");
    let env: UnipnReportEnvelope<pn_backend::unipn_bridge::UnipnExportManifest> =
        serde_json::from_str(&manifest_raw).expect("parse UniPN export manifest");
    assert_eq!(env.schema, UNIPN_REPORT_SCHEMA);
    assert_eq!(env.payload.profile_mode, "lpn");
    assert_eq!(env.payload.exports.len(), 4);

    // Re-import the exported unipn-model/3 JSON and verify AB-BA deadlock directly via UniPN's BuiltinLpnBackend!
    let (model, id_map, import_deg) = JsonCodec
        .import(&json_raw)
        .expect("JsonCodec re-import of exported MIR Petri net");
    assert!(import_deg.is_exact());
    assert!(model.profiles.is_lpn_subset());
    assert!(!model.profiles.has_timing());
    assert!(!model.profiles.has_color_or_data());
    assert!(!model.profiles.has_parametric());
    let allowed_places: std::collections::BTreeSet<_> = model
        .net
        .places
        .iter()
        .filter(|p| {
            matches!(
                p.ext.metadata.get("pn.role").map(String::as_str),
                Some(
                    "FuncEnd"
                        | "ResourcePool"
                        | "ChannelSlotsFree"
                        | "ChannelClosed"
                        | "ChannelLiveSenders"
                        | "BarrierPhase"
                        | "HeldGuard"
                        | "ParkedWaiter"
                        | "WriterWaiting"
                        | "TimerEpoch"
                        | "PredicateFlag"
                        | "UncommittedEffect"
                )
            )
        })
        .map(|p| p.id)
        .collect();
    let mut verdict = BuiltinLpnBackend::new(AnalysisConfig::default()).verify(
        &model,
        &QuerySpec::DeadlockFreedomOutside { allowed_places },
    );
    verdict.resolve_witness_ids(&id_map);
    assert_eq!(
        verdict.verdict,
        BackendVerdict::Violated,
        "UniPN BuiltinLpnBackend must detect MIR-extracted AB-BA deadlock: {verdict:?}"
    );
    assert!(verdict.degradations.is_exact());
    assert!(!verdict.witness.is_empty());

    // 2. Export Data profile on a crate with atomic access and verify no timed/color/parametric flags appear.
    let data_out = out_root.join("data");
    std::fs::create_dir_all(&data_out).expect("create data out dir");
    let data_crate_name = "unipn-data-atomic";
    let data_src = r#"use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::thread;

fn main() {
    let x = Arc::new(AtomicUsize::new(0));
    let x1 = Arc::clone(&x);
    let t = thread::spawn(move || {
        x1.store(1, Ordering::Release);
    });
    let _ = x.load(Ordering::Acquire);
    let _ = t.join();
}
"#;
    let data_crate_dir = write_temp_crate(&src_root, data_crate_name, "", data_src);
    let data_manifest = data_crate_dir.join("Cargo.toml");
    let _ = Command::new("cargo")
        .args(["clean", "-p", data_crate_name, "--manifest-path"])
        .arg(&data_manifest)
        .env("CARGO_TARGET_DIR", &shared_target)
        .env(path_env.0, &path_env.1)
        .output();
    let pn_flags_data = format!(
        "-m all -p {data_crate_name} --stop-after petrinet --export-unipn json --unipn-profile data --pn-analysis-dir {}",
        to_forward_slashes(&data_out)
    );
    let data_output = Command::new("cargo")
        .args(["build", "--manifest-path"])
        .arg(&data_manifest)
        .env("CARGO_TARGET_DIR", &shared_target)
        .env("RUSTC_WRAPPER", &pn_bin)
        .env("PN_FLAGS", &pn_flags_data)
        .env(path_env.0, &path_env.1)
        .output()
        .expect("run cargo build for UniPN Data export");
    assert!(
        data_output.status.success(),
        "UniPN Data export build failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&data_output.stdout),
        String::from_utf8_lossy(&data_output.stderr)
    );
    let data_json = std::fs::read_to_string(
        data_out
            .join(data_crate_name)
            .join("unipn_net.unipn.json"),
    )
    .expect("missing data unipn_net.unipn.json");
    let (data_model, _, _) = JsonCodec
        .import(&data_json)
        .expect("JsonCodec re-import of Data model");
    assert!(data_model.profiles.contains(ProfileFlag::Data));
    assert!(!data_model.profiles.has_timing());
    assert!(!data_model.profiles.contains(ProfileFlag::Color));
    assert!(!data_model.profiles.has_parametric());

    let _ = std::fs::remove_dir_all(&src_root);
    let _ = std::fs::remove_dir_all(&out_root);
}
