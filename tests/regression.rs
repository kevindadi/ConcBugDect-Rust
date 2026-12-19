use std::path::{Path, PathBuf};
use std::process::Command;

struct BenchResult {
    bug_count: usize,
    report_dir: PathBuf,
}

fn rustc_sysroot_bin() -> PathBuf {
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
    PathBuf::from(sysroot).join("bin")
}

fn augmented_path() -> std::ffi::OsString {
    let bin = rustc_sysroot_bin();
    let existing = std::env::var_os("PATH").unwrap_or_default();
    let mut paths = vec![bin];
    paths.extend(std::env::split_paths(&existing));
    std::env::join_paths(paths).expect("failed to join PATH entries")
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
    path_env: &std::ffi::OsStr,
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
        .env("PATH", path_env)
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
        .env("PATH", path_env)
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
    let path_env = augmented_path();

    let shared_target = std::env::temp_dir().join("conc_bug_dect_regression_target");
    let out_root = std::env::temp_dir().join("conc_bug_dect_regression_out");
    let _ = std::fs::remove_dir_all(&out_root);
    std::fs::create_dir_all(&shared_target).expect("failed to create shared target dir");
    std::fs::create_dir_all(&out_root).expect("failed to create output root dir");

    // 1. Sync deadlocks (-m deadlock, expect bugs > 0)
    for pkg in [
        "intra",
        "inter",
        "conflict-inter",
        "lock-closure",
        "async-deadlock",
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
        assert!(
            res.bug_count > 0,
            "expected deadlock bugs > 0 for `{pkg}`, got 0"
        );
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

    // 3. Data races (-m datarace, expect bugs > 0)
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

    // 4. Atomicity violations (-m atomic, expect bugs > 0)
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

    let slice_path = spec_intra.report_dir.join("incident_1_slice.dot");
    let slice_raw = std::fs::read_to_string(&slice_path)
        .unwrap_or_else(|e| panic!("failed to read `{}`: {}", slice_path.display(), e));
    assert!(
        slice_raw.contains("digraph"),
        "incident_1_slice.dot should be a DOT digraph"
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

    // 8. Two-stage library audit for standalone `lib` crates & workspace-lib exclusion
    let res_lib_dl_auto = run_bench_case(
        &repo_root,
        &pn_bin,
        &shared_target,
        &out_root,
        &path_env,
        "bench/lib-audit/deadlock-lib",
        "deadlock-lib",
        "lib-audit-deadlock-auto",
        "deadlock",
        "",
    );
    assert!(
        res_lib_dl_auto.bug_count >= 2,
        "expected at least 2 findings (AB-BA + PN004 reentrant) under auto lib-audit, got {}",
        res_lib_dl_auto.bug_count
    );
    let lib_dl_txt = std::fs::read_to_string(res_lib_dl_auto.report_dir.join("report.txt"))
        .expect("read lib-audit deadlock report.txt");
    assert!(
        lib_dl_txt.contains("PN004"),
        "expected PN004 double-lock finding in deadlock-lib report:\n{lib_dl_txt}"
    );
    assert!(
        lib_dl_txt.contains("PN001") || lib_dl_txt.contains("PN002"),
        "expected PN001/PN002 AB-BA deadlock finding in deadlock-lib report:\n{lib_dl_txt}"
    );
    assert!(
        !lib_dl_txt.contains("ExclusivePair::mut_xy") && !lib_dl_txt.contains("ExclusivePair::mut_yx"),
        "borrow-incompatible &mut self methods must not produce cross-method deadlock:\n{lib_dl_txt}"
    );
    let lib_html = std::fs::read_to_string(res_lib_dl_auto.report_dir.join("report.html"))
        .expect("read lib-audit report.html");
    assert!(
        !lib_html.contains("http://") && !lib_html.contains("https://"),
        "lib-audit report.html must remain 100% offline self-contained"
    );
    let lib_sarif = std::fs::read_to_string(res_lib_dl_auto.report_dir.join("report.sarif"))
        .expect("read lib-audit report.sarif");
    let lib_sarif_json: serde_json::Value =
        serde_json::from_str(&lib_sarif).expect("valid lib-audit report.sarif");
    assert_eq!(lib_sarif_json["version"], "2.1.0");

    let res_lib_dl_off = run_bench_case(
        &repo_root,
        &pn_bin,
        &shared_target,
        &out_root,
        &path_env,
        "bench/lib-audit/deadlock-lib",
        "deadlock-lib",
        "lib-audit-deadlock-disabled",
        "deadlock",
        "--no-lib-audit",
    );
    assert_eq!(
        res_lib_dl_off.bug_count, 0,
        "expected 0 findings under `--no-lib-audit`, got {}",
        res_lib_dl_off.bug_count
    );

    let res_lib_atomic = run_bench_case(
        &repo_root,
        &pn_bin,
        &shared_target,
        &out_root,
        &path_env,
        "bench/lib-audit/atomic-lib",
        "atomic-lib",
        "lib-audit-atomic-auto",
        "atomic",
        "",
    );
    assert!(
        res_lib_atomic.bug_count > 0,
        "expected PN020 atomicity violation in `atomic-lib`, got 0"
    );
    let lib_atom_txt = std::fs::read_to_string(res_lib_atomic.report_dir.join("report.txt"))
        .expect("read lib-audit atomic report.txt");
    assert!(
        lib_atom_txt.contains("PN020"),
        "expected PN020 in atomic-lib report:\n{lib_atom_txt}"
    );

    let res_ws_lib_skip = run_bench_case(
        &repo_root,
        &pn_bin,
        &shared_target,
        &out_root,
        &path_env,
        "bench/workspace-deadlock",
        "ws-store",
        "workspace-lib-auto-skipped",
        "deadlock",
        "",
    );
    assert_eq!(
        res_ws_lib_skip.bug_count, 0,
        "workspace member lib `ws-store` must NOT auto-enable lib-audit, got {} findings",
        res_ws_lib_skip.bug_count
    );

    let res_ws_lib_explicit = run_bench_case(
        &repo_root,
        &pn_bin,
        &shared_target,
        &out_root,
        &path_env,
        "bench/workspace-deadlock",
        "ws-store",
        "workspace-lib-explicit-audit",
        "deadlock",
        "--lib-audit",
    );
    assert!(
        res_ws_lib_explicit.bug_count > 0,
        "explicit `--lib-audit` on workspace lib `ws-store` should detect DualStore AB-BA deadlock"
    );

    // 9. Polymorphic generic library MIR supplement + `--tests` / `--example` harness targets
    let res_gen_poly_dl = run_bench_case(
        &repo_root,
        &pn_bin,
        &shared_target,
        &out_root,
        &path_env,
        "bench/lib-audit/generic-lib",
        "generic-lib",
        "lib-audit-generic-poly-deadlock",
        "deadlock",
        "",
    );
    assert!(
        res_gen_poly_dl.bug_count > 0,
        "expected polymorphic GenericBank<T>/GenericBank<U> AB-BA deadlock, got 0"
    );
    let gen_dl_txt = std::fs::read_to_string(res_gen_poly_dl.report_dir.join("report.txt"))
        .expect("read generic-lib deadlock report.txt");
    assert!(
        gen_dl_txt.contains("PN001") || gen_dl_txt.contains("PN002"),
        "expected PN001/PN002 on GenericBank<T>:\n{gen_dl_txt}"
    );

    let res_gen_poly_atom = run_bench_case(
        &repo_root,
        &pn_bin,
        &shared_target,
        &out_root,
        &path_env,
        "bench/lib-audit/generic-lib",
        "generic-lib",
        "lib-audit-generic-poly-atomic",
        "atomic",
        "",
    );
    assert!(
        res_gen_poly_atom.bug_count > 0,
        "expected polymorphic GenericCounter<T> PN020 atomicity violation, got 0"
    );
    let gen_atom_txt = std::fs::read_to_string(res_gen_poly_atom.report_dir.join("report.txt"))
        .expect("read generic-lib atomic report.txt");
    assert!(
        gen_atom_txt.contains("PN020"),
        "expected PN020 on GenericCounter<T>:\n{gen_atom_txt}"
    );

    let res_gen_poly_off = run_bench_case(
        &repo_root,
        &pn_bin,
        &shared_target,
        &out_root,
        &path_env,
        "bench/lib-audit/generic-lib",
        "generic-lib",
        "lib-audit-generic-poly-disabled",
        "deadlock",
        "--no-polymorphic-lib",
    );
    assert_eq!(
        res_gen_poly_off.bug_count, 0,
        "expected 0 findings on pure generic library under `--no-polymorphic-lib`, got {}",
        res_gen_poly_off.bug_count
    );

    // 9b. `--tests` unit & integration test harness verification
    let gen_manifest = repo_root.join("bench/lib-audit/generic-lib/Cargo.toml");
    let tests_out_base = out_root.join("lib-audit-generic-tests");
    std::fs::create_dir_all(&tests_out_base).expect("create tests_out_base");
    let _ = Command::new("cargo")
        .args(["clean", "-p", "generic-lib", "--manifest-path"])
        .arg(&gen_manifest)
        .env("CARGO_TARGET_DIR", &shared_target)
        .env("PATH", &path_env)
        .output();
    let tests_flags = format!(
        "-p generic-lib --tests -m deadlock --pn-analysis-dir {}",
        to_forward_slashes(&tests_out_base)
    );
    let tests_out = Command::new("cargo")
        .args(["test", "--no-run", "--manifest-path"])
        .arg(&gen_manifest)
        .env("CARGO_TARGET_DIR", &shared_target)
        .env("RUSTC_WRAPPER", &pn_bin)
        .env("PN_FLAGS", &tests_flags)
        .env("PATH", &path_env)
        .output()
        .expect("run cargo test --no-run under pn");
    assert!(
        tests_out.status.success(),
        "cargo test --no-run failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&tests_out.stdout),
        String::from_utf8_lossy(&tests_out.stderr)
    );
    let unit_test_txt =
        std::fs::read_to_string(tests_out_base.join("generic-lib/report.txt")).unwrap_or_else(|e| {
            panic!(
                "missing unit-test report.txt: {e}\nstderr:\n{}",
                String::from_utf8_lossy(&tests_out.stderr)
            )
        });
    assert!(
        unit_test_txt.contains("PN004"),
        "expected PN004 from monomorphized closure unit test:\n{unit_test_txt}"
    );
    let it_test_txt =
        std::fs::read_to_string(tests_out_base.join("it_generic/report.txt")).unwrap_or_else(|e| {
            panic!(
                "missing integration-test report.txt: {e}\nstderr:\n{}",
                String::from_utf8_lossy(&tests_out.stderr)
            )
        });
    assert!(
        it_test_txt.contains("PN001") || it_test_txt.contains("PN002"),
        "expected PN001/PN002 from integration test `it_generic`:\n{it_test_txt}"
    );
    eprintln!(
        "[regression] {:<38} mode=deadlock -> Bug count: unit={} it={}",
        "lib-audit-generic-tests",
        parse_bug_count(&unit_test_txt).unwrap_or(0),
        parse_bug_count(&it_test_txt).unwrap_or(0)
    );

    // 9c. `--example demo_deadlock` target verification
    let ex_out_base = out_root.join("lib-audit-generic-example");
    std::fs::create_dir_all(&ex_out_base).expect("create ex_out_base");
    let _ = Command::new("cargo")
        .args(["clean", "-p", "generic-lib", "--manifest-path"])
        .arg(&gen_manifest)
        .env("CARGO_TARGET_DIR", &shared_target)
        .env("PATH", &path_env)
        .output();
    let ex_flags = format!(
        "-p generic-lib --example demo_deadlock -m deadlock --pn-analysis-dir {}",
        to_forward_slashes(&ex_out_base)
    );
    let ex_out = Command::new("cargo")
        .args(["build", "--example", "demo_deadlock", "--manifest-path"])
        .arg(&gen_manifest)
        .env("CARGO_TARGET_DIR", &shared_target)
        .env("RUSTC_WRAPPER", &pn_bin)
        .env("PN_FLAGS", &ex_flags)
        .env("PATH", &path_env)
        .output()
        .expect("run cargo build --example demo_deadlock under pn");
    assert!(
        ex_out.status.success(),
        "cargo build --example demo_deadlock failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&ex_out.stdout),
        String::from_utf8_lossy(&ex_out.stderr)
    );
    let ex_txt =
        std::fs::read_to_string(ex_out_base.join("demo_deadlock/report.txt")).unwrap_or_else(|e| {
            panic!(
                "missing example report.txt: {e}\nstderr:\n{}",
                String::from_utf8_lossy(&ex_out.stderr)
            )
        });
    assert!(
        ex_txt.contains("PN001") || ex_txt.contains("PN002"),
        "expected PN001/PN002 from example `demo_deadlock`:\n{ex_txt}"
    );
    eprintln!(
        "[regression] {:<38} mode=deadlock -> Bug count: {}",
        "lib-audit-generic-example",
        parse_bug_count(&ex_txt).unwrap_or(0)
    );

    let _ = std::fs::remove_dir_all(&out_root);
}
