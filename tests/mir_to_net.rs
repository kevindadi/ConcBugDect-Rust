//! White-box MIR -> CIR -> Petri Net conformance test suite.
//!
//! Unlike `tests/regression.rs` (which asserts end-to-end SARIF/text diagnostics),
//! this suite compiles real Rust MIR through `pn` (`rustc_driver` -> PTA ->
//! `extract_mir_cir` -> `compile_cir_to_net` -> `PropertyPreservingReducer`),
//! deserializes the emitted `cir.json`, `net_raw.json`, `net_reduced.json`, and
//! `diag.json` snapshots, and verifies:
//!   1. Universal structural contracts (`validate_cir`, `validate_net`, zero silent
//!      `UnresolvedPrimitiveFallback` warnings on modeled primitives).
//!   2. Exact CIR terminators, statement ops, PTA unification, and CompiledNet
//!      place roles / capacities / arc kinds / weights for every Rust construct family.
//!   3. Differential formal invariants:
//!      - Every Farkas P-semiflow holds (`y^T M == y^T M_0`) across all reachable markings.
//!      - `net_raw` and `net_reduced` agree on deadlock reachability and detector rule sets.
//!      - `PorMode::Off` and `PorMode::Branching` agree on deadlock and non-DataRace rules.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;

use pn_backend::check::{CheckConfig, CheckMode, p_semiflows, run_checks};
use pn_backend::engine::{ExploreConfig, PorMode, explore};
use pn_backend::ir::{
    ApproximationWarning, AtomicOpKind, AtomicOrd, ChannelKind, CirProgram, CirStmtOp,
    CirTerminator, CompiledNet, DiagnosticSnapshot, ExecUnitKind, LockKind, NetArcKind,
    PlaceRoleKind, ResourceKind, SemanticAction, SpawnKind, validate_cir, validate_net,
};

struct MirNetArtifact {
    cir: CirProgram,
    net_raw: CompiledNet,
    net_reduced: CompiledNet,
    diag: DiagnosticSnapshot,
}

impl MirNetArtifact {
    fn func_name(&self, func_id: u32) -> &str {
        self.cir
            .func(func_id)
            .and_then(|f| self.diag.resolve(f.def_path))
            .unwrap_or("<unknown>")
    }

    fn all_terms(&self) -> Vec<&CirTerminator> {
        self.cir
            .funcs
            .iter()
            .flat_map(|f| f.blocks.iter().map(|b| &b.term))
            .collect()
    }

    fn all_ops(&self) -> Vec<&CirStmtOp> {
        self.cir
            .funcs
            .iter()
            .flat_map(|f| f.blocks.iter().flat_map(|b| b.ops.iter()))
            .collect()
    }

    fn assert_universal_contracts(&self, label: &str, allow_fallback: bool) {
        let cir_issues = validate_cir(&self.cir);
        assert!(
            cir_issues.is_empty(),
            "[{label}] CirProgram failed validate_cir: {cir_issues:?}"
        );
        let db = self.diag.to_diagnostic_db();
        let raw_issues = validate_net(&self.net_raw, Some(&db));
        assert!(
            raw_issues.is_empty(),
            "[{label}] net_raw failed validate_net: {raw_issues:?}"
        );
        let red_issues = validate_net(&self.net_reduced, Some(&db));
        assert!(
            red_issues.is_empty(),
            "[{label}] net_reduced failed validate_net: {red_issues:?}"
        );
        assert!(
            self.cir.entry_func.is_some(),
            "[{label}] CirProgram must have entry_func"
        );
        assert!(
            self.net_raw.entry_start.is_some() && self.net_raw.entry_end.is_some(),
            "[{label}] net_raw must define entry_start and entry_end"
        );
        if !allow_fallback {
            let fallbacks: Vec<_> = self
                .diag
                .warnings
                .iter()
                .filter(|w| matches!(w, ApproximationWarning::UnresolvedPrimitiveFallback { .. }))
                .collect();
            assert!(
                fallbacks.is_empty(),
                "[{label}] unexpected UnresolvedPrimitiveFallback warnings: {fallbacks:?}"
            );
        }
    }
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
    let sub = if cfg!(windows) { "bin" } else { "lib" };
    PathBuf::from(sysroot).join(sub)
}

fn configure_dynamic_lib_path(cmd: &mut Command) {
    let lib_dir = rustc_sysroot_bin();
    let var = if cfg!(windows) {
        "PATH"
    } else if cfg!(target_os = "macos") {
        "DYLD_LIBRARY_PATH"
    } else {
        "LD_LIBRARY_PATH"
    };
    let mut paths = vec![lib_dir];
    if let Some(existing) = std::env::var_os(var) {
        paths.extend(std::env::split_paths(&existing));
    }
    if let Ok(joined) = std::env::join_paths(paths) {
        cmd.env(var, joined);
    }
}

fn load_artifact(label: &str, analysis_dir: &Path) -> MirNetArtifact {
    let read_json = |fname: &str| -> String {
        let p = analysis_dir.join(fname);
        std::fs::read_to_string(&p)
            .unwrap_or_else(|e| panic!("[{label}] failed to read `{}`: {e}", p.display()))
    };
    let cir: CirProgram = serde_json::from_str(&read_json("cir.json"))
        .unwrap_or_else(|e| panic!("[{label}] invalid cir.json: {e}"));
    let net_raw: CompiledNet = serde_json::from_str(&read_json("net_raw.json"))
        .unwrap_or_else(|e| panic!("[{label}] invalid net_raw.json: {e}"));
    let net_reduced: CompiledNet = serde_json::from_str(&read_json("net_reduced.json"))
        .unwrap_or_else(|e| panic!("[{label}] invalid net_reduced.json: {e}"));
    let diag: DiagnosticSnapshot = serde_json::from_str(&read_json("diag.json"))
        .unwrap_or_else(|e| panic!("[{label}] invalid diag.json: {e}"));
    MirNetArtifact {
        cir,
        net_raw,
        net_reduced,
        diag,
    }
}

/// Compiles a standalone std-only Rust MIR fixture directly through `pn` without Cargo overhead.
fn compile_std_mir_fixture(
    name: &str,
    src: &str,
    extra_flags: &str,
    allow_fallback: bool,
) -> MirNetArtifact {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let pn_bin = PathBuf::from(env!("CARGO_BIN_EXE_pn"));
    let work_dir = repo_root.join("target/pn-mir-conformance").join(name);
    let analysis_dir = work_dir.join("analysis");
    let _ = std::fs::remove_dir_all(&work_dir);
    std::fs::create_dir_all(&analysis_dir).expect("create mir fixture dir");

    let src_path = work_dir.join("main.rs");
    std::fs::write(&src_path, src).expect("write mir fixture source");
    let out_bin = work_dir.join(if cfg!(windows) { "bin.exe" } else { "bin" });

    let dir_str = analysis_dir.to_string_lossy().replace('\\', "/");
    let pn_flags = format!(
        "-p {name} --pn-analysis-dir {dir_str} --stop-after petrinet --dump-cir-json --dump-net-json -m all {extra_flags}"
    );

    let mut cmd = Command::new(&pn_bin);
    cmd.current_dir(repo_root)
        .env_remove("CARGO_PKG_NAME")
        .env_remove("CARGO_CRATE_NAME")
        .env("PN_FLAGS", pn_flags)
        .env("PN_LOG", "warn")
        .args([
            "--crate-name",
            name,
            "--crate-type",
            "bin",
            "--edition=2021",
            "-A",
            "warnings",
            "-o",
        ])
        .arg(&out_bin)
        .arg(&src_path);
    configure_dynamic_lib_path(&mut cmd);

    let output = cmd.output().expect("failed to invoke pn driver");
    assert!(
        output.status.success(),
        "[{name}] pn driver failed (status={}):\nstdout:\n{}\nstderr:\n{}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );

    let art = load_artifact(name, &analysis_dir.join(name));
    art.assert_universal_contracts(name, allow_fallback);
    art
}

/// Compiles a Cargo bench crate (e.g., offline `bench/tokio-async/*`) and loads its CIR/Net JSON.
fn compile_bench_mir_fixture(
    bench_rel: &str,
    crate_name: &str,
    extra_flags: &str,
    allow_fallback: bool,
) -> MirNetArtifact {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let pn_bin = PathBuf::from(env!("CARGO_BIN_EXE_pn"));
    let bench_dir = repo_root.join(bench_rel);
    let analysis_dir = repo_root
        .join("target/pn-mir-conformance-bench")
        .join(crate_name);
    let _ = std::fs::remove_dir_all(&analysis_dir);
    std::fs::create_dir_all(&analysis_dir).expect("create bench mir dir");

    let target_dir = repo_root.join("target/pn-mir-bench-target");
    let pkg_name = crate_name.replace('_', "-");

    let dir_str = analysis_dir.to_string_lossy().replace('\\', "/");
    let pn_flags = format!(
        "-p {crate_name} --pn-analysis-dir {dir_str} --stop-after petrinet --dump-cir-json --dump-net-json -m all {extra_flags}"
    );

    // Clean only the target package so cargo re-invokes rustc_wrapper on the root crate
    // while keeping pre-built external dependencies (like tokio) cached!
    let mut clean_cmd = Command::new("cargo");
    clean_cmd
        .current_dir(&bench_dir)
        .env("CARGO_TARGET_DIR", &target_dir)
        .args(["clean", "-p", &pkg_name]);
    let _ = clean_cmd.status();

    let mut cmd = Command::new("cargo");
    cmd.current_dir(&bench_dir)
        .env("RUSTC_WRAPPER", &pn_bin)
        .env("PN_FLAGS", pn_flags)
        .env("PN_LOG", "warn")
        .env("CARGO_TARGET_DIR", &target_dir)
        .args(["build", "--offline"]);
    configure_dynamic_lib_path(&mut cmd);

    let output = cmd.output().expect("failed to invoke cargo build");
    assert!(
        output.status.success(),
        "[{crate_name}] cargo build failed (status={}):\nstdout:\n{}\nstderr:\n{}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );

    let art = load_artifact(crate_name, &analysis_dir.join(crate_name));
    art.assert_universal_contracts(crate_name, allow_fallback);
    art
}

/// Verifies three formal differential properties on a MIR-compiled net:
/// 1. Every Farkas P-semiflow holds (`y^T M == y^T M_0`) on every reachable state.
/// 2. Reduction (`net_raw` vs `net_reduced`) preserves deadlock reachability and detector rule IDs.
/// 3. Branching POR (`PorMode::Off` vs `PorMode::Branching`) preserves deadlock reachability and
///    non-DataRace detector rule IDs.
/// 4. Safe fixtures (`expected_deadlock == false` with `CheckMode::Deadlock`) emit no spurious
///    deadlock/lost-wakeup/sync-lock-across-await findings (`PN001`–`PN005`, `PN040`).
///
/// Returns the verified rule-code set emitted on `net_reduced`.
fn assert_differential_invariants(
    label: &str,
    art: &MirNetArtifact,
    check_modes: &[CheckMode],
    expected_deadlock: bool,
) -> BTreeSet<String> {
    let db = art.diag.to_diagnostic_db();
    let cfg_off = ExploreConfig {
        state_limit: Some(25_000),
        por_mode: PorMode::Off,
        ..ExploreConfig::default()
    };
    let g_raw = explore(&art.net_raw, &cfg_off, &[]);
    let g_red = explore(&art.net_reduced, &cfg_off, &[]);

    assert!(
        !g_raw.truncated && !g_red.truncated,
        "[{label}] MIR conformance fixture unexpectedly truncated (raw={}, red={})",
        g_raw.state_count(),
        g_red.state_count()
    );

    let raw_dl = !g_raw.deadlock_states.is_empty();
    let red_dl = !g_red.deadlock_states.is_empty();
    assert_eq!(
        raw_dl, expected_deadlock,
        "[{label}] net_raw deadlock mismatch (expected {expected_deadlock}, got {raw_dl})"
    );
    assert_eq!(
        red_dl, raw_dl,
        "[{label}] PropertyPreservingReducer changed deadlock reachability (raw={raw_dl}, red={red_dl})"
    );

    // 1. P-semiflow conservation holds on EVERY reachable marking of net_reduced.
    let invs = p_semiflows(&art.net_reduced);
    let mut buf = vec![0u16; art.net_reduced.num_places()];
    for (si, m) in g_red.states.iter().enumerate() {
        m.unpack_into(&g_red.layout, &mut buf);
        for inv in &invs {
            assert_eq!(
                inv.eval(&buf),
                inv.invariant_value,
                "[{label}] P-semiflow {inv:?} violated at reachable state {si}: marking={buf:?}"
            );
        }
    }

    // 2. Detector verdict equivalence across raw vs reduced net.
    let check_cfg = CheckConfig {
        modes: check_modes.to_vec(),
        ..CheckConfig::default()
    };
    let rep_raw = run_checks(&art.net_raw, &db, &g_raw, &check_cfg);
    let rep_red = run_checks(&art.net_reduced, &db, &g_red, &check_cfg);
    let codes_raw: BTreeSet<&str> = rep_raw.findings.iter().map(|f| f.kind.code()).collect();
    let codes_red: BTreeSet<&str> = rep_red.findings.iter().map(|f| f.kind.code()).collect();
    assert_eq!(
        codes_raw, codes_red,
        "[{label}] reduction altered finding rule set (raw={codes_raw:?}, red={codes_red:?})"
    );

    if !expected_deadlock
        && check_modes
            .iter()
            .any(|m| m.includes(CheckMode::Deadlock))
    {
        let spurious: Vec<&str> = codes_red
            .iter()
            .copied()
            .filter(|c| matches!(*c, "PN001" | "PN002" | "PN003" | "PN004" | "PN005" | "PN040"))
            .collect();
        assert!(
            spurious.is_empty(),
            "[{label}] safe fixture (expected_deadlock=false) reported spurious deadlock findings: {spurious:?}"
        );
    }

    // 3. Branching POR equivalence (when DataRace is not in check_modes, as DataRace requires POR=Off).
    let has_data_race = check_modes
        .iter()
        .any(|m| matches!(m, CheckMode::DataRace | CheckMode::All));
    if !has_data_race {
        let g_por = explore(
            &art.net_reduced,
            &ExploreConfig {
                state_limit: Some(25_000),
                use_por: true,
                por_mode: PorMode::Branching,
                ..ExploreConfig::default()
            },
            &[],
        );
        assert_eq!(
            !g_por.deadlock_states.is_empty(),
            red_dl,
            "[{label}] Branching POR altered deadlock reachability"
        );
        let rep_por = run_checks(&art.net_reduced, &db, &g_por, &check_cfg);
        let codes_por: BTreeSet<&str> = rep_por.findings.iter().map(|f| f.kind.code()).collect();
        assert_eq!(
            codes_por, codes_red,
            "[{label}] Branching POR altered finding rule set (por={codes_por:?}, off={codes_red:?})"
        );
    }

    codes_red.into_iter().map(str::to_string).collect()
}

// ============================================================================
// Suite 1: MIR CFG, Predicates, Interprocedural Calls, Summaries & Unwind
// ============================================================================

#[test]
fn mir_cfg_and_interproc_conformance() {
    // 1.1 Boolean predicate SwitchInt + Mutex lock/unlock (path feasibility & P-invariant)
    let art_bool = compile_std_mir_fixture(
        "mir_cfg_bool_pred",
        r#"
        use std::sync::Mutex;
        fn main() {
            let m = Mutex::new(0);
            let flag = std::env::args().len() > 1;
            let _g = if flag { Some(m.lock().unwrap()) } else { None };
            if !flag {
                let _g2 = m.lock().unwrap();
            }
        }
        "#,
        "",
        false,
    );
    assert!(
        art_bool
            .all_terms()
            .iter()
            .any(|t| matches!(t, CirTerminator::Switch { .. })),
        "expected Switch terminator for if/else"
    );
    assert!(
        art_bool
            .cir
            .funcs
            .iter()
            .any(|f| !f.predicates.is_empty()),
        "expected bool predicate declaration in CirFunc"
    );
    assert!(
        art_bool
            .net_raw
            .places()
            .iter()
            .any(|p| matches!(p.label.role, PlaceRoleKind::PredicateFlag { .. })),
        "expected complementary 1-safe PredicateFlag places in net_raw"
    );
    assert!(
        art_bool
            .net_raw
            .all_arcs()
            .any(|a| matches!(a.kind, NetArcKind::Read(1))),
        "expected Read(1) guard arc on PredicateFlag"
    );
    assert_differential_invariants("mir_cfg_bool_pred", &art_bool, &[CheckMode::Deadlock], false);

    // 1.2 Enum discriminant SetDiscriminant -> lazy enum predicate
    let art_enum = compile_std_mir_fixture(
        "mir_cfg_enum_pred",
        r#"
        use std::sync::Mutex;
        enum Phase { Locked, Unlocked, Done }
        fn main() {
            let m = Mutex::new(1);
            let phase = if std::env::args().len() > 1 { Phase::Locked } else { Phase::Unlocked };
            match phase {
                Phase::Locked => { let _g = m.lock().unwrap(); }
                Phase::Unlocked => { let _g = m.lock().unwrap(); }
                Phase::Done => {}
            }
        }
        "#,
        "",
        false,
    );
    assert!(
        art_enum
            .all_ops()
            .iter()
            .any(|op| matches!(op, CirStmtOp::PredicateAssign { .. })),
        "expected PredicateAssign op for enum SetDiscriminant"
    );
    assert_differential_invariants("mir_cfg_enum_pred", &art_enum, &[CheckMode::Deadlock], false);

    // 1.3 Multi-return + Pure & InlineLeaf modular summaries avoid FuncStart(1) contention
    let art_sum = compile_std_mir_fixture(
        "mir_interproc_summaries",
        r#"
        use std::sync::{Arc, Mutex};
        use std::thread;

        #[inline(never)]
        fn pure_helper(x: i32) -> i32 {
            if x > 0 { return x + 1; }
            x - 1
        }

        #[inline(never)]
        fn lock_helper(m: &Mutex<i32>) {
            let mut g = m.lock().unwrap();
            *g = pure_helper(*g);
        }

        fn main() {
            let m1 = Arc::new(Mutex::new(0));
            let m2 = Arc::new(Mutex::new(0));
            let c1 = Arc::clone(&m1);
            let c2 = Arc::clone(&m2);
            let t1 = thread::spawn(move || lock_helper(&c1));
            let t2 = thread::spawn(move || lock_helper(&c2));
            t1.join().unwrap();
            t2.join().unwrap();
        }
        "#,
        "",
        false,
    );
    assert!(
        art_sum
            .cir
            .funcs
            .iter()
            .any(|f| art_sum.func_name(f.id).contains("lock_helper")),
        "expected lock_helper in CirProgram"
    );
    assert!(
        !art_sum
            .diag
            .exec_units
            .iter()
            .any(|u| u.name.contains("pure_helper") || u.name.contains("lock_helper")),
        "expected pure_helper (Pure) and lock_helper (InlineLeaf) to be summarized inline without FuncStart(1) exec units, got {:?}",
        art_sum.diag.exec_units
    );
    assert!(
        art_sum
            .diag
            .resources
            .iter()
            .any(|r| r.kind == ResourceKind::SyncMutex),
        "expected SyncMutex resource in summarized helper"
    );
    assert_differential_invariants(
        "mir_interproc_summaries",
        &art_sum,
        &[CheckMode::Deadlock],
        false,
    );

    // 1.4 Indirect function-pointer call resolution via PTA
    let art_fnptr = compile_std_mir_fixture(
        "mir_indirect_fnptr",
        r#"
        use std::sync::{Arc, Mutex};
        use std::thread;

        #[inline(never)]
        fn lock_ab(a: &Mutex<i32>, b: &Mutex<i32>) {
            let _ga = a.lock().unwrap();
            let _gb = b.lock().unwrap();
        }

        #[inline(never)]
        fn lock_ba(a: &Mutex<i32>, b: &Mutex<i32>) {
            let _gb = b.lock().unwrap();
            let _ga = a.lock().unwrap();
        }

        fn main() {
            let a = Arc::new(Mutex::new(0));
            let b = Arc::new(Mutex::new(0));
            let f1: fn(&Mutex<i32>, &Mutex<i32>) = lock_ab;
            let f2: fn(&Mutex<i32>, &Mutex<i32>) = lock_ba;
            let (a1, b1) = (Arc::clone(&a), Arc::clone(&b));
            let (a2, b2) = (Arc::clone(&a), Arc::clone(&b));
            let t1 = thread::spawn(move || f1(&a1, &b1));
            let t2 = thread::spawn(move || f2(&a2, &b2));
            t1.join().unwrap();
            t2.join().unwrap();
        }
        "#,
        "",
        false,
    );
    assert!(
        art_fnptr
            .all_terms()
            .iter()
            .any(|t| matches!(t, CirTerminator::Call { callee_funcs, .. } if !callee_funcs.is_empty())),
        "expected PTA indirect call resolution to populate Call::callee_funcs"
    );
    assert_differential_invariants(
        "mir_indirect_fnptr",
        &art_fnptr,
        &[CheckMode::Deadlock],
        true,
    );

    // 1.5 Panic + Unwind + Custom DropGlueCall releasing a lock on unwind
    let art_unwind = compile_std_mir_fixture(
        "mir_panic_drop_glue",
        r#"
        use std::sync::{Arc, Mutex};
        struct CustomHolder { m: Arc<Mutex<i32>> }
        impl Drop for CustomHolder {
            fn drop(&mut self) {
                let _g = self.m.lock().unwrap();
            }
        }
        fn main() {
            let m = Arc::new(Mutex::new(0));
            let _g = m.lock().unwrap();
            let _h = CustomHolder { m: Arc::clone(&m) };
            if std::env::args().len() > 99 {
                panic!("boom while holding lock");
            }
        }
        "#,
        "",
        false,
    );
    assert!(
        !art_unwind
            .all_terms()
            .iter()
            .any(|t| matches!(t, CirTerminator::Panic { .. } | CirTerminator::Unwind { .. })),
        "expected MIR panic/unwind blocks to be filtered out during MIR->CIR lowering"
    );
    assert!(
        art_unwind
            .cir
            .funcs
            .iter()
            .all(|f| f.blocks.iter().all(|b| !b.is_cleanup)),
        "expected MIR cleanup blocks to be filtered out during MIR->CIR lowering"
    );
    assert!(
        art_unwind
            .all_terms()
            .iter()
            .any(|t| matches!(t, CirTerminator::DropGlueCall { .. })),
        "expected normal-path CirTerminator::DropGlueCall for CustomHolder::drop"
    );
    // CustomHolder::drop runs on the normal scope-exit path while `_g` is still held,
    // so the self-deadlock on the normal path is still detected cleanly without unwind modeling.
    assert_differential_invariants(
        "mir_panic_drop_glue",
        &art_unwind,
        &[CheckMode::Deadlock],
        true,
    );

    // 1.6 Scoped threads (`std::thread::scope`)
    let art_scope = compile_std_mir_fixture(
        "mir_scoped_thread",
        r#"
        use std::sync::Mutex;
        use std::thread;
        fn main() {
            let m = Mutex::new(0);
            thread::scope(|s| {
                s.spawn(|| {
                    let mut g = m.lock().unwrap();
                    *g += 1;
                });
            });
        }
        "#,
        "",
        false,
    );
    assert!(
        art_scope
            .all_terms()
            .iter()
            .any(|t| matches!(t, CirTerminator::Spawn { kind: SpawnKind::ScopedThread, .. })),
        "expected SpawnKind::ScopedThread for std::thread::scope"
    );
    assert!(
        art_scope
            .diag
            .exec_units
            .iter()
            .any(|u| u.kind == ExecUnitKind::ScopedThread),
        "expected ExecUnitKind::ScopedThread in DiagnosticSnapshot"
    );
    assert_differential_invariants("mir_scoped_thread", &art_scope, &[CheckMode::Deadlock], false);
}

// ============================================================================
// Suite 2: Sync Locks, RwLock, Atomics, Shared Memory & Container Summary
// ============================================================================

#[test]
fn mir_sync_locks_atomics_and_shared_mem_conformance() {
    // 2.1 Std Mutex AB-BA with Arc PTA unification & exact 2-step ContendWait + Release topology
    let art_abba = compile_std_mir_fixture(
        "mir_std_mutex_abba",
        r#"
        use std::sync::{Arc, Mutex};
        use std::thread;
        fn main() {
            let a = Arc::new(Mutex::new(1));
            let b = Arc::new(Mutex::new(2));
            let (a1, b1) = (Arc::clone(&a), Arc::clone(&b));
            let t1 = thread::spawn(move || {
                let _ga = a1.lock().unwrap();
                let _gb = b1.lock().unwrap();
            });
            let _gb = b.lock().unwrap();
            let _ga = a.lock().unwrap();
            t1.join().unwrap();
        }
        "#,
        "",
        false,
    );
    let mtx_pools: Vec<_> = art_abba
        .net_raw
        .places()
        .iter()
        .filter(|p| {
            matches!(p.label.role, PlaceRoleKind::ResourcePool(rid)
                if art_abba.diag.resource(rid).is_some_and(|r| r.kind == ResourceKind::SyncMutex))
        })
        .collect();
    assert_eq!(mtx_pools.len(), 2, "expected exactly 2 unified SyncMutex pools");
    for p in &mtx_pools {
        let pid = pn_backend::ir::PlaceId(p.id.index() as u32);
        assert_eq!(art_abba.net_raw.place_initial(pid), 1);
        assert_eq!(p.capacity.limit, Some(1));
        let in_acquires = art_abba
            .net_raw
            .arcs_of_place(pid)
            .filter(|a| matches!(a.kind, NetArcKind::Input(1)))
            .count();
        let out_releases = art_abba
            .net_raw
            .arcs_of_place(pid)
            .filter(|a| matches!(a.kind, NetArcKind::Output(1)))
            .count();
        assert!(
            in_acquires >= 2 && out_releases >= 2,
            "each mutex pool must have >=2 acquire inputs and >=2 release outputs, got in={in_acquires}, out={out_releases}"
        );
    }
    assert!(
        art_abba
            .net_raw
            .places()
            .iter()
            .any(|p| matches!(p.label.role, PlaceRoleKind::ContendWait { .. })),
        "expected ContendWait places for Mutex::lock"
    );
    assert_differential_invariants("mir_std_mutex_abba", &art_abba, &[CheckMode::Deadlock], true);

    // 2.2 Std RwLock read/write with WriterWaiting write-preference inhibitor arc
    let art_rw = compile_std_mir_fixture(
        "mir_std_rwlock_pref",
        r#"
        use std::sync::{Arc, RwLock};
        use std::thread;
        fn main() {
            let rw = Arc::new(RwLock::new(0));
            let rw2 = Arc::clone(&rw);
            let t = thread::spawn(move || {
                let mut w = rw2.write().unwrap();
                *w += 1;
            });
            let _r1 = rw.read().unwrap();
            let _r2 = rw.read().unwrap();
            t.join().unwrap();
        }
        "#,
        "",
        false,
    );
    assert!(
        art_rw
            .all_terms()
            .iter()
            .any(|t| matches!(t, CirTerminator::LockAcquire { kind: LockKind::StdRwLockRead, .. })),
        "expected StdRwLockRead LockAcquire"
    );
    assert!(
        art_rw
            .all_terms()
            .iter()
            .any(|t| matches!(t, CirTerminator::LockAcquire { kind: LockKind::StdRwLockWrite, .. })),
        "expected StdRwLockWrite LockAcquire"
    );
    let ww_place = art_rw
        .net_raw
        .places()
        .iter()
        .find(|p| matches!(p.label.role, PlaceRoleKind::WriterWaiting(_)))
        .expect("expected WriterWaiting place for RwLock");
    assert!(
        art_rw
            .net_raw
            .arcs_of_place(pn_backend::ir::PlaceId(ww_place.id.index() as u32))
            .any(|a| matches!(a.kind, NetArcKind::Inhibitor(1))),
        "expected Inhibitor(1) arc from WriterWaiting blocking new readers"
    );
    assert!(
        art_rw
            .net_raw
            .all_arcs()
            .any(|a| matches!(a.kind, NetArcKind::Input(10))),
        "expected full-capacity Input(10) write arc on RwLock pool"
    );
    // Write-preferring sandwich: main holds r1, t queues writer (WriterWaiting=1), main requests r2 -> deadlock!
    assert_differential_invariants("mir_std_rwlock_pref", &art_rw, &[CheckMode::Deadlock], true);

    // 2.3 Atomics with exact AtomicOpKind and AtomicOrd
    let art_atom = compile_std_mir_fixture(
        "mir_std_atomics",
        r#"
        use std::sync::Arc;
        use std::sync::atomic::{AtomicUsize, Ordering};
        use std::thread;
        fn main() {
            let a = Arc::new(AtomicUsize::new(0));
            let a1 = Arc::clone(&a);
            let t = thread::spawn(move || {
                a1.store(1, Ordering::Release);
                let _ = a1.fetch_add(1, Ordering::AcqRel);
            });
            let _ = a.load(Ordering::Acquire);
            let _ = a.compare_exchange(1, 2, Ordering::SeqCst, Ordering::Relaxed);
            t.join().unwrap();
        }
        "#,
        "",
        false,
    );
    let atomic_terms: Vec<(AtomicOpKind, AtomicOrd)> = art_atom
        .all_terms()
        .iter()
        .filter_map(|t| match t {
            CirTerminator::AtomicAccess { op, ord, .. } => Some((*op, *ord)),
            _ => None,
        })
        .collect();
    assert!(atomic_terms.contains(&(AtomicOpKind::Store, AtomicOrd::Release)));
    assert!(atomic_terms.contains(&(AtomicOpKind::Load, AtomicOrd::Acquire)));
    assert!(atomic_terms.contains(&(AtomicOpKind::Rmw, AtomicOrd::AcqRel)));
    assert!(atomic_terms.contains(&(AtomicOpKind::CmpXchg, AtomicOrd::SeqCst)));
    assert!(
        art_atom
            .diag
            .resources
            .iter()
            .any(|r| matches!(r.kind, ResourceKind::AtomicCell { .. })),
        "expected AtomicCell resource"
    );
    assert_differential_invariants("mir_std_atomics", &art_atom, &[CheckMode::Deadlock], false);

    // 2.4 Raw-pointer shared-memory deref -> SharedMemAccess -> PN010 DataRace
    let art_race = compile_std_mir_fixture(
        "mir_shared_mem_raw_ptr",
        r#"
        use std::thread;
        #[derive(Clone, Copy)]
        struct Ptr(*mut i32);
        unsafe impl Send for Ptr {}
        fn main() {
            let mut x = 0i32;
            let p = Ptr(&mut x as *mut i32);
            let t = thread::spawn(move || unsafe {
                let p_copy = p;
                *p_copy.0 = 42;
            });
            unsafe {
                let _v = *p.0;
            }
            t.join().unwrap();
        }
        "#,
        "",
        false,
    );
    assert!(
        art_race
            .all_ops()
            .iter()
            .any(|op| matches!(op, CirStmtOp::SharedMemAccess { is_write: true, .. })),
        "expected write SharedMemAccess op"
    );
    assert!(
        art_race
            .all_ops()
            .iter()
            .any(|op| matches!(op, CirStmtOp::SharedMemAccess { is_write: false, .. })),
        "expected read SharedMemAccess op"
    );
    assert!(
        art_race
            .net_raw
            .transitions()
            .iter()
            .any(|t| matches!(t.label.action, SemanticAction::SharedMem(_))),
        "expected SharedMem transitions in net_raw"
    );
    let race_codes = assert_differential_invariants(
        "mir_shared_mem_raw_ptr",
        &art_race,
        &[CheckMode::DataRace],
        false,
    );
    assert!(
        race_codes.contains("PN010"),
        "expected PN010 DataRace on mir_shared_mem_raw_ptr, got {race_codes:?}"
    );

    // 2.5 Interior mutability (`RefCell::borrow_mut`) & `core::ptr::write_volatile` recognizers
    let art_im = compile_std_mir_fixture(
        "mir_shared_mem_interior_mut",
        r#"
        use std::cell::RefCell;
        fn main() {
            let cell = RefCell::new(0i32);
            *cell.borrow_mut() = 1;
            let mut v = 0i32;
            unsafe { core::ptr::write_volatile(&mut v, 2); }
        }
        "#,
        "",
        false,
    );
    assert!(
        art_im
            .all_ops()
            .iter()
            .filter(|op| matches!(op, CirStmtOp::SharedMemAccess { is_write: true, .. }))
            .count()
            >= 2,
        "expected SharedMemAccess ops from both RefCell::borrow_mut and ptr::write_volatile"
    );

    // 2.6 Indexed container summary mutex (`Vec<Mutex<i32>>`) gets is_summary_resource + capacity=2
    let art_vec_mtx = compile_std_mir_fixture(
        "mir_vec_summary_mutex",
        r#"
        use std::sync::Mutex;
        fn main() {
            let v = vec![Mutex::new(0), Mutex::new(1)];
            let _g0 = v[0].lock().unwrap();
            let _g1 = v[1].lock().unwrap();
        }
        "#,
        "",
        false,
    );
    assert!(
        art_vec_mtx
            .diag
            .resources
            .iter()
            .any(|r| r.kind == ResourceKind::SyncMutex && r.is_summary_resource && r.capacity == 2),
        "expected Vec<Mutex> resource to be marked is_summary_resource=true with capacity=2, got {:?}",
        art_vec_mtx.diag.resources
    );
    assert_differential_invariants(
        "mir_vec_summary_mutex",
        &art_vec_mtx,
        &[CheckMode::Deadlock],
        false,
    );
}

// ============================================================================
// Suite 3: Condvar, Barrier, Once & Channels (Unbounded / Bounded / Rendezvous)
// ============================================================================

#[test]
fn mir_condvar_barrier_once_and_channels_conformance() {
    // 3.1 Condvar wait + notify_one + notify_all (BroadcastTo transfer arc)
    let art_cv = compile_std_mir_fixture(
        "mir_std_condvar",
        r#"
        use std::sync::{Arc, Condvar, Mutex};
        use std::thread;
        fn main() {
            let pair = Arc::new((Mutex::new(false), Condvar::new()));
            let p1 = Arc::clone(&pair);
            let t1 = thread::spawn(move || {
                let (lock, cv) = &*p1;
                let mut ready = lock.lock().unwrap();
                *ready = true;
                cv.notify_one();
                cv.notify_all();
            });
            let (lock, cv) = &*pair;
            let mut ready = lock.lock().unwrap();
            if !*ready {
                ready = cv.wait(ready).unwrap();
            }
            drop(ready);
            t1.join().unwrap();
        }
        "#,
        "",
        false,
    );
    assert!(
        art_cv
            .all_terms()
            .iter()
            .any(|t| matches!(t, CirTerminator::CondvarWait { .. })),
        "expected CondvarWait terminator"
    );
    assert!(
        art_cv
            .all_terms()
            .iter()
            .any(|t| matches!(t, CirTerminator::CondvarNotify { notify_all: true, .. })),
        "expected CondvarNotify(notify_all=true) terminator"
    );
    assert!(
        art_cv
            .net_raw
            .all_arcs()
            .any(|a| matches!(a.kind, NetArcKind::BroadcastTo(_))),
        "expected BroadcastTo transfer arc for Condvar::notify_all"
    );
    assert!(
        art_cv
            .net_raw
            .places()
            .iter()
            .any(|p| matches!(p.label.role, PlaceRoleKind::ParkWait { .. })),
        "expected ParkWait place for Condvar::wait"
    );
    // `if !*ready` is an over-approximated mutex-guarded condition so lost-wakeup deadlock
    // is reachable; verify P-semiflows, reduction, and Branching POR equivalence on BroadcastTo.
    assert_differential_invariants("mir_std_condvar", &art_cv, &[CheckMode::Deadlock], true);

    // 3.2 Barrier::new(3) multi-phase trip transition with Inhibitor guards
    let art_bar = compile_std_mir_fixture(
        "mir_std_barrier_3",
        r#"
        use std::sync::{Arc, Barrier};
        use std::thread;
        fn main() {
            let b = Arc::new(Barrier::new(3));
            let b1 = Arc::clone(&b);
            let b2 = Arc::clone(&b);
            let t1 = thread::spawn(move || { b1.wait(); });
            let t2 = thread::spawn(move || { b2.wait(); });
            b.wait();
            t1.join().unwrap();
            t2.join().unwrap();
        }
        "#,
        "",
        false,
    );
    assert!(
        art_bar
            .diag
            .resources
            .iter()
            .any(|r| r.kind == ResourceKind::Barrier { parties: 3 }),
        "expected Barrier {{ parties: 3 }} resource, got {:?}",
        art_bar.diag.resources
    );
    assert!(
        art_bar
            .net_raw
            .all_arcs()
            .any(|a| matches!(a.kind, NetArcKind::Input(3)))
            && art_bar
                .net_raw
                .all_arcs()
                .any(|a| matches!(a.kind, NetArcKind::Output(3))),
        "expected Barrier trip transition with Input(3) and Output(3)"
    );
    assert_differential_invariants("mir_std_barrier_3", &art_bar, &[CheckMode::Deadlock], false);

    // 3.3 std::sync::Once::call_once
    let art_once = compile_std_mir_fixture(
        "mir_std_once",
        r#"
        use std::sync::Once;
        static INIT: Once = Once::new();
        fn main() {
            INIT.call_once(|| {});
            INIT.call_once(|| {});
        }
        "#,
        "",
        false,
    );
    assert!(
        art_once
            .all_terms()
            .iter()
            .any(|t| matches!(t, CirTerminator::OnceCall { .. })),
        "expected OnceCall terminator"
    );
    assert!(
        art_once
            .diag
            .resources
            .iter()
            .any(|r| r.kind == ResourceKind::OnceCell),
        "expected OnceCell resource"
    );
    assert!(
        art_once
            .net_raw
            .all_arcs()
            .any(|a| matches!(a.kind, NetArcKind::Read(1))),
        "expected Read(1) fast-path arc on OnceCell done place"
    );
    assert_differential_invariants("mir_std_once", &art_once, &[CheckMode::Deadlock], false);

    // 3.4 Unbounded mpsc + Sender::clone + drop + recv EOF
    let art_mpsc = compile_std_mir_fixture(
        "mir_std_mpsc_unbounded_eof",
        r#"
        use std::sync::mpsc;
        use std::thread;
        fn main() {
            let (tx, rx) = mpsc::channel::<i32>();
            let tx2 = tx.clone();
            let t = thread::spawn(move || {
                let _ = tx2.send(1);
            });
            drop(tx);
            let _ = match rx.recv() {
                Ok(v) => v,
                Err(_) => 0,
            };
            t.join().unwrap();
        }
        "#,
        "",
        false,
    );
    assert!(
        art_mpsc
            .all_terms()
            .iter()
            .any(|t| matches!(t, CirTerminator::ChannelClone { .. })),
        "expected ChannelClone terminator for Sender::clone"
    );
    assert!(
        art_mpsc
            .all_terms()
            .iter()
            .any(|t| matches!(t, CirTerminator::ChannelClose { is_receiver: false, .. })),
        "expected sender ChannelClose terminator"
    );
    assert!(
        art_mpsc
            .all_terms()
            .iter()
            .any(|t| matches!(t, CirTerminator::ChannelRecv { eof_target: Some(_), .. })),
        "expected ChannelRecv with populated eof_target"
    );
    assert!(
        art_mpsc
            .net_raw
            .places()
            .iter()
            .any(|p| matches!(p.label.role, PlaceRoleKind::ChannelLiveSenders(_))),
        "expected ChannelLiveSenders place"
    );
    assert_differential_invariants(
        "mir_std_mpsc_unbounded_eof",
        &art_mpsc,
        &[CheckMode::Deadlock],
        false,
    );

    // 3.5 Bounded mpsc::sync_channel(2) -> ChannelSlotsFree(init=2, cap=2)
    let art_bounded = compile_std_mir_fixture(
        "mir_std_mpsc_bounded",
        r#"
        use std::sync::mpsc;
        use std::thread;
        fn main() {
            let (tx, rx) = mpsc::sync_channel::<i32>(2);
            let t = thread::spawn(move || {
                tx.send(1).unwrap();
                tx.send(2).unwrap();
            });
            let _ = rx.recv().unwrap();
            let _ = rx.recv().unwrap();
            t.join().unwrap();
        }
        "#,
        "",
        false,
    );
    assert!(
        art_bounded
            .diag
            .resources
            .iter()
            .any(|r| r.kind == ResourceKind::ChannelBounded { cap: 2 }),
        "expected ChannelBounded {{ cap: 2 }}, got {:?}",
        art_bounded.diag.resources
    );
    assert!(
        art_bounded.net_raw.places().iter().any(|p| {
            let pid = pn_backend::ir::PlaceId(p.id.index() as u32);
            matches!(p.label.role, PlaceRoleKind::ChannelSlotsFree(_))
                && art_bounded.net_raw.place_initial(pid) == 2
                && p.capacity.limit == Some(2)
        }),
        "expected ChannelSlotsFree place with initial=2, capacity=2"
    );
    assert_differential_invariants(
        "mir_std_mpsc_bounded",
        &art_bounded,
        &[CheckMode::Deadlock],
        false,
    );

    // 3.6 Rendezvous mpsc::sync_channel(0) -> zero-cap rendezvous_ack deadlock on single thread
    let art_rdv = compile_std_mir_fixture(
        "mir_std_mpsc_rendezvous",
        r#"
        use std::sync::mpsc;
        fn main() {
            let (tx, _rx) = mpsc::sync_channel::<i32>(0);
            let _ = tx.send(1);
        }
        "#,
        "",
        false,
    );
    assert!(
        art_rdv.cir.funcs.iter().any(|f| {
            f.locals.iter().any(|l| {
                matches!(
                    l.tag,
                    Some(pn_backend::ir::PrimitiveLocalTag::ChannelEndpoint {
                        channel_kind: ChannelKind::StdSyncChannel { bound: 0 },
                        ..
                    })
                )
            })
        }) || art_rdv
            .diag
            .resources
            .iter()
            .any(|r| r.kind == ResourceKind::ChannelBounded { cap: 0 }),
        "expected zero-cap rendezvous channel in CIR/resources"
    );
    assert_differential_invariants("mir_std_mpsc_rendezvous", &art_rdv, &[CheckMode::Deadlock], true);
}

// ============================================================================
// Suite 4: Async Coroutines & Tokio Primitives (Offline Bench MIR Instances)
// ============================================================================

#[test]
fn mir_tokio_async_conformance() {
    // 4.1 tokio::sync::Mutex deadlock (coroutine state machine + SuspendAwait/ResumeAwait + AsyncMutex)
    let art_tmtx = compile_bench_mir_fixture(
        "bench/tokio-async/tokio-mutex-deadlock",
        "tokio_mutex_deadlock",
        "",
        false,
    );
    assert!(
        art_tmtx.cir.funcs.iter().any(|f| f.is_coroutine),
        "expected async coroutine CirFunc"
    );
    assert!(
        art_tmtx
            .diag
            .resources
            .iter()
            .any(|r| r.kind == ResourceKind::AsyncMutex),
        "expected AsyncMutex resource"
    );
    assert!(
        art_tmtx
            .net_raw
            .transitions()
            .iter()
            .any(|t| matches!(t.label.action, SemanticAction::SuspendAwait { .. })),
        "expected SuspendAwait transition for async coroutine"
    );
    assert_differential_invariants(
        "tokio_mutex_deadlock",
        &art_tmtx,
        &[CheckMode::Deadlock, CheckMode::Async],
        true,
    );

    // 4.2 tokio::sync::RwLock writer-preference sandwich
    let art_trw = compile_bench_mir_fixture(
        "bench/tokio-async/tokio-rwlock-writer-sandwich-deadlock",
        "tokio_rwlock_writer_sandwich_deadlock",
        "",
        false,
    );
    assert!(
        art_trw
            .diag
            .resources
            .iter()
            .any(|r| matches!(r.kind, ResourceKind::AsyncRwLock { .. })),
        "expected AsyncRwLock resource"
    );
    assert!(
        art_trw
            .net_raw
            .places()
            .iter()
            .any(|p| matches!(p.label.role, PlaceRoleKind::WriterWaiting(_))),
        "expected WriterWaiting place on AsyncRwLock"
    );
    assert_differential_invariants(
        "tokio_rwlock_writer_sandwich_deadlock",
        &art_trw,
        &[CheckMode::Deadlock],
        true,
    );

    // 4.3 tokio::select! mid-suspend cancellation releases held guard via Reset + HeldGuard chain
    let art_sel = compile_bench_mir_fixture(
        "bench/tokio-async/tokio-select-cancel-release-ok",
        "tokio_select_cancel_release_ok",
        "",
        false,
    );
    assert!(
        art_sel
            .all_terms()
            .iter()
            .any(|t| matches!(t, CirTerminator::AsyncCombinator { is_select: true, .. })),
        "expected AsyncCombinator(is_select=true) for tokio::select!"
    );
    assert!(
        art_sel
            .net_raw
            .transitions()
            .iter()
            .any(|t| matches!(t.label.action, SemanticAction::SelectWinCancel { .. })),
        "expected SelectWinCancel transition"
    );
    assert!(
        art_sel
            .net_raw
            .all_arcs()
            .any(|a| matches!(a.kind, NetArcKind::Reset)),
        "expected Reset cancellation arcs on select! winning transition"
    );
    assert!(
        art_sel
            .net_raw
            .places()
            .iter()
            .any(|p| matches!(p.label.role, PlaceRoleKind::HeldGuard { .. })),
        "expected HeldGuard place tracking guard across suspend for cancellation release"
    );
    assert_differential_invariants(
        "tokio_select_cancel_release_ok",
        &art_sel,
        &[CheckMode::Deadlock],
        false,
    );

    // 4.4 tokio::sync::Notify lost wakeup
    let art_notify = compile_bench_mir_fixture(
        "bench/tokio-async/tokio-notify-lost-wakeup",
        "tokio_notify_lost_wakeup",
        "",
        false,
    );
    assert!(
        art_notify
            .diag
            .resources
            .iter()
            .any(|r| r.kind == ResourceKind::TokioNotify),
        "expected TokioNotify resource"
    );
    assert!(
        art_notify
            .net_raw
            .places()
            .iter()
            .any(|p| matches!(p.label.role, PlaceRoleKind::ParkWait { .. })),
        "expected ParkWait place for Notify::notified().await"
    );
    assert_differential_invariants(
        "tokio_notify_lost_wakeup",
        &art_notify,
        &[CheckMode::Deadlock],
        true,
    );

    // 4.5 tokio::time::sleep with --timer-order deadline epoch ordering
    let art_timer = compile_bench_mir_fixture(
        "bench/tokio-async/tokio-timer-order-ok",
        "tokio_timer_order_ok",
        "--timer-order",
        false,
    );
    assert!(
        art_timer
            .all_terms()
            .iter()
            .any(|t| matches!(t, CirTerminator::AsyncTimerWait { duration_ns: Some(_), .. })),
        "expected AsyncTimerWait with extracted duration_ns"
    );
    assert!(
        art_timer
            .net_raw
            .places()
            .iter()
            .any(|p| matches!(p.label.role, PlaceRoleKind::TimerEpoch(_))),
        "expected TimerEpoch places when --timer-order is active"
    );
    assert_differential_invariants(
        "tokio_timer_order_ok",
        &art_timer,
        &[CheckMode::Deadlock],
        false,
    );
}

// ============================================================================
// Suite 5: Explicit Degradation Boundaries & Single-Instance MIR Invariant
// ============================================================================

#[test]
fn mir_degradation_and_single_instance_invariant_conformance() {
    // 5.1 Opaque extern call + assert! must emit explicit OpaqueCalleeSkipped warning
    let art_opaque = compile_std_mir_fixture(
        "mir_opaque_extern_boundary",
        r#"
        unsafe extern "C" {
            fn abs(x: i32) -> i32;
        }
        fn main() {
            let v = unsafe { abs(-3) };
            assert!(v >= 0);
        }
        "#,
        "",
        false,
    );
    assert!(
        art_opaque
            .diag
            .warnings
            .iter()
            .any(|w| matches!(w, ApproximationWarning::OpaqueCalleeSkipped { callee } if callee.contains("abs"))),
        "expected explicit OpaqueCalleeSkipped warning for extern C abs, got {:?}",
        art_opaque.diag.warnings
    );

    // 5.2 Strict 1-to-1 MIR-faithful static topology: non-summarizable function compiles
    //     to EXACTLY ONE FuncStart(u) place even when called from 2 concurrent threads!
    let art_single = compile_std_mir_fixture(
        "mir_single_instance_func_start",
        r#"
        use std::sync::{Arc, Mutex};
        use std::thread;

        #[inline(never)]
        fn recursive_work(n: u32, m: &Mutex<u32>) {
            if n == 0 {
                return;
            }
            {
                let mut g = m.lock().unwrap();
                *g += 1;
            }
            recursive_work(n - 1, m);
        }

        fn main() {
            let m = Arc::new(Mutex::new(0));
            let m1 = Arc::clone(&m);
            let m2 = Arc::clone(&m);
            let t1 = thread::spawn(move || recursive_work(2, &m1));
            let t2 = thread::spawn(move || recursive_work(2, &m2));
            t1.join().unwrap();
            t2.join().unwrap();
        }
        "#,
        "",
        false,
    );
    let rec_starts: Vec<_> = art_single
        .net_raw
        .places()
        .iter()
        .filter(|p| {
            matches!(p.label.role, PlaceRoleKind::FuncStart(_)) && p.name.contains("recursive_work")
        })
        .collect();
    assert_eq!(
        rec_starts.len(),
        1,
        "MIR-faithful topology invariant: recursive_work must have exactly 1 static FuncStart(1) place, got {:?}",
        rec_starts
    );
    assert_eq!(rec_starts[0].capacity.limit, Some(1));
}

// ============================================================================
// Suite 6: New Formal P/T Net Detection Modes on Real Compiled Rust MIR
// ============================================================================

#[test]
fn mir_pt_soundness_and_boundedness_detectors() {
    // 6.1 PN008 ResourceLeak: `std::mem::forget(guard)` leaks a Mutex token on normal exit
    let art_leak = compile_std_mir_fixture(
        "mir_pn008_resource_leak",
        r#"
        use std::sync::Mutex;
        fn main() {
            let m = Mutex::new(0);
            let g = m.lock().unwrap();
            std::mem::forget(g);
        }
        "#,
        "",
        false,
    );
    let db_leak = art_leak.diag.to_diagnostic_db();
    let g_leak = explore(&art_leak.net_reduced, &ExploreConfig::default(), &[]);
    let rep_leak = run_checks(
        &art_leak.net_reduced,
        &db_leak,
        &g_leak,
        &CheckConfig {
            modes: vec![CheckMode::Soundness],
            ..CheckConfig::default()
        },
    );
    assert!(
        rep_leak
            .findings
            .iter()
            .any(|f| f.kind.code() == "PN008"),
        "expected PN008 ResourceLeak for std::mem::forget(guard), got {:?}",
        rep_leak.findings
    );

    // 6.2 PN009 OrphanedTask: detached `std::thread::spawn` without `.join()` before `main` exits
    let art_orphan = compile_std_mir_fixture(
        "mir_pn009_orphaned_task",
        r#"
        use std::sync::{Arc, Mutex};
        use std::thread;
        fn main() {
            let m = Arc::new(Mutex::new(0));
            let m1 = Arc::clone(&m);
            let _detached = thread::spawn(move || {
                let mut g = m1.lock().unwrap();
                *g += 1;
            });
        }
        "#,
        "",
        false,
    );
    let db_orphan = art_orphan.diag.to_diagnostic_db();
    let g_orphan = explore(&art_orphan.net_reduced, &ExploreConfig::default(), &[]);
    let rep_orphan = run_checks(
        &art_orphan.net_reduced,
        &db_orphan,
        &g_orphan,
        &CheckConfig {
            modes: vec![CheckMode::Soundness],
            ..CheckConfig::default()
        },
    );
    assert!(
        rep_orphan
            .findings
            .iter()
            .any(|f| f.kind.code() == "PN009"),
        "expected PN009 OrphanedTask for unjoined thread::spawn, got {:?}",
        rep_orphan.findings
    );

    // 6.3 PN011 CapacityOverflow + TokenPump: unbounded mpsc producer loop without consumer
    let art_pump = compile_std_mir_fixture(
        "mir_pn011_unbounded_channel_backlog",
        r#"
        use std::sync::mpsc;
        fn main() {
            let (tx, _rx) = mpsc::channel::<i32>();
            for i in 0..100 {
                let _ = tx.send(i);
            }
        }
        "#,
        "",
        false,
    );
    let db_pump = art_pump.diag.to_diagnostic_db();
    let g_pump = explore(&art_pump.net_reduced, &ExploreConfig::default(), &[]);
    let rep_pump = run_checks(
        &art_pump.net_reduced,
        &db_pump,
        &g_pump,
        &CheckConfig {
            modes: vec![CheckMode::Boundedness],
            ..CheckConfig::default()
        },
    );
    assert!(
        rep_pump
            .findings
            .iter()
            .any(|f| f.kind.code() == "PN011"),
        "expected PN011 CapacityOverflow for unbounded mpsc send loop, got {:?}",
        rep_pump.findings
    );
    assert!(
        rep_pump.stats.token_pumps_found >= 1,
        "expected structural token pump proof for unbounded mpsc send loop"
    );

    // 6.4 P-invariant algebraic race-freedom certification on mutex-protected raw pointer
    let art_prot = compile_std_mir_fixture(
        "mir_p_invariant_mutex_protected_race_free",
        r#"
        use std::sync::{Arc, Mutex};
        use std::thread;
        #[derive(Clone, Copy)]
        struct Ptr(*mut i32);
        unsafe impl Send for Ptr {}
        fn main() {
            let mut x = 0i32;
            let p = Ptr(&mut x as *mut i32);
            let m = Arc::new(Mutex::new(()));
            let m1 = Arc::clone(&m);
            let t = thread::spawn(move || {
                let _g = m1.lock().unwrap();
                let pc = p;
                unsafe { *pc.0 = 1; }
            });
            {
                let _g = m.lock().unwrap();
                unsafe { *p.0 = 2; }
            }
            t.join().unwrap();
        }
        "#,
        "",
        false,
    );
    let db_prot = art_prot.diag.to_diagnostic_db();
    let g_prot = explore(&art_prot.net_reduced, &ExploreConfig::default(), &[]);
    let rep_prot = run_checks(
        &art_prot.net_reduced,
        &db_prot,
        &g_prot,
        &CheckConfig {
            modes: vec![CheckMode::DataRace],
            ..CheckConfig::default()
        },
    );
    assert!(
        rep_prot.findings.is_empty(),
        "mutex-protected raw pointer must report 0 PN010 races, got {:?}",
        rep_prot.findings
    );
    assert!(
        rep_prot.stats.p_invariant_mutex_proofs >= 1,
        "expected P-invariant / relaxed LP to algebraically certify race-freedom on real MIR mutex-protected accesses"
    );
}

#[test]
fn mir_pta_interface_nested_fields_array_ssa_range_and_raw_ptr_fields() {
    // 7.1 Direct in-function nested struct locks (`outer.left.m1` + `outer.right.m1`)
    //     held simultaneously must stay 2 distinct SyncMutex resources with 0 false PN001.
    let art_nested = compile_std_mir_fixture(
        "mir_pta_nested_struct_direct_locks",
        r#"
        use std::sync::Mutex;
        struct Inner { m1: Mutex<i32>, m2: Mutex<i32> }
        struct Outer { left: Inner, right: Inner }
        #[inline(never)]
        fn lock_both(o: &Outer) {
            let _g1 = o.left.m1.lock().unwrap();
            let _g2 = o.right.m1.lock().unwrap();
        }
        fn main() {
            let o = Outer {
                left: Inner { m1: Mutex::new(1), m2: Mutex::new(2) },
                right: Inner { m1: Mutex::new(3), m2: Mutex::new(4) },
            };
            lock_both(&o);
        }
        "#,
        "",
        false,
    );
    let sync_mutexes = art_nested
        .diag
        .resources
        .iter()
        .filter(|r| matches!(r.kind, ResourceKind::SyncMutex))
        .count();
    assert_eq!(
        sync_mutexes, 2,
        "outer.left.m1 and outer.right.m1 must produce 2 distinct SyncMutex resources, got {:?}",
        art_nested.diag.resources
    );
    let db_nested = art_nested.diag.to_diagnostic_db();
    let g_nested = explore(&art_nested.net_reduced, &ExploreConfig::default(), &[]);
    let rep_nested = run_checks(
        &art_nested.net_reduced,
        &db_nested,
        &g_nested,
        &CheckConfig {
            modes: vec![CheckMode::Deadlock],
            ..CheckConfig::default()
        },
    );
    assert!(
        rep_nested.findings.is_empty(),
        "nested struct direct locks must have 0 PN001 false positives, got {:?}",
        rep_nested.findings
    );

    // 7.2 Direct in-function fixed-array locks (`arr[0]` + `arr[1]`) held
    //     simultaneously must stay 2 distinct SyncMutex resources with 0 false PN001.
    let art_arr = compile_std_mir_fixture(
        "mir_pta_fixed_array_direct_locks",
        r#"
        use std::sync::Mutex;
        #[inline(never)]
        fn lock_pair(arr: &[Mutex<i32>; 2]) {
            let _g0 = arr[0].lock().unwrap();
            let _g1 = arr[1].lock().unwrap();
        }
        fn main() {
            let arr = [Mutex::new(1), Mutex::new(2)];
            lock_pair(&arr);
        }
        "#,
        "",
        false,
    );
    let arr_mutexes = art_arr
        .diag
        .resources
        .iter()
        .filter(|r| matches!(r.kind, ResourceKind::SyncMutex))
        .count();
    assert_eq!(
        arr_mutexes, 2,
        "arr[0] and arr[1] must produce 2 distinct SyncMutex resources, got {:?}",
        art_arr.diag.resources
    );
    let db_arr = art_arr.diag.to_diagnostic_db();
    let g_arr = explore(&art_arr.net_reduced, &ExploreConfig::default(), &[]);
    let rep_arr = run_checks(
        &art_arr.net_reduced,
        &db_arr,
        &g_arr,
        &CheckConfig {
            modes: vec![CheckMode::Deadlock],
            ..CheckConfig::default()
        },
    );
    assert!(
        rep_arr.findings.is_empty(),
        "arr[0] and arr[1] locks must have 0 PN001 false positives, got {:?}",
        rep_arr.findings
    );

    // 7.3 Direct in-function reassigned `&Mutex<i32>` (`let mut r = &m1; r.lock(); r = &m2; r.lock()`)
    //     must preserve intra-procedural PTA SSA precision and avoid false PN001.
    let art_ssa = compile_std_mir_fixture(
        "mir_pta_reassigned_ref_direct_locks",
        r#"
        use std::sync::Mutex;
        fn main() {
            let m1 = Mutex::new(1);
            let m2 = Mutex::new(2);
            let mut r: &Mutex<i32> = &m1;
            let _g1 = Mutex::lock(r).unwrap();
            r = &m2;
            let _g2 = Mutex::lock(r).unwrap();
        }
        "#,
        "",
        false,
    );
    let ssa_mutexes = art_ssa
        .diag
        .resources
        .iter()
        .filter(|r| matches!(r.kind, ResourceKind::SyncMutex))
        .count();
    assert_eq!(
        ssa_mutexes, 2,
        "reassigned ref direct locks must produce 2 distinct SyncMutex resources via SSA, got {:?}",
        art_ssa.diag.resources
    );
    let db_ssa = art_ssa.diag.to_diagnostic_db();
    let g_ssa = explore(&art_ssa.net_reduced, &ExploreConfig::default(), &[]);
    let rep_ssa = run_checks(
        &art_ssa.net_reduced,
        &db_ssa,
        &g_ssa,
        &CheckConfig {
            modes: vec![CheckMode::Deadlock],
            ..CheckConfig::default()
        },
    );
    assert!(
        rep_ssa.findings.is_empty(),
        "reassigned ref direct locks must have 0 PN001 false positives, got {:?}",
        rep_ssa.findings
    );

    // 7.4 Range subslice soundness (`let sub = &arr[1..];`): `sub[0]` must alias `arr[1]`
    //     rather than double-indexing to `[*][*]`, detecting the real double-lock!
    let art_sub = compile_std_mir_fixture(
        "mir_pta_range_subslice_alias_soundness",
        r#"
        use std::sync::Mutex;
        fn main() {
            let arr = [Mutex::new(1), Mutex::new(2)];
            let sub = &arr[1..];
            let _g1 = arr[1].lock().unwrap();
            let _g2 = sub[0].lock().unwrap();
        }
        "#,
        "",
        false,
    );
    let db_sub = art_sub.diag.to_diagnostic_db();
    let g_sub = explore(&art_sub.net_reduced, &ExploreConfig::default(), &[]);
    let rep_sub = run_checks(
        &art_sub.net_reduced,
        &db_sub,
        &g_sub,
        &CheckConfig {
            modes: vec![CheckMode::Deadlock],
            ..CheckConfig::default()
        },
    );
    assert!(
        rep_sub.findings.iter().any(|f| f.kind.code() == "PN001"),
        "sub[0] must alias arr[1] and detect PN001 double-lock, got {:?}",
        rep_sub.findings
    );

    // 7.5 Field-sensitive raw-pointer derefs: disjoint fields `(*p).a` vs `(*p).b`
    //     have 0 PN010 races, while whole-struct `*p = Pair { .. }` vs `(*p).a`
    //     soundly detects PN010 DataRace!
    let art_disjoint_raw = compile_std_mir_fixture(
        "mir_pta_raw_ptr_disjoint_fields_race_free",
        r#"
        use std::thread;
        struct Pair { a: i32, b: i32 }
        #[derive(Clone, Copy)]
        struct Ptr(*mut Pair);
        unsafe impl Send for Ptr {}
        fn main() {
            let mut pair = Pair { a: 0, b: 0 };
            let p = Ptr(&mut pair as *mut Pair);
            let t = thread::spawn(move || unsafe {
                let pc = p;
                (*pc.0).a = 1;
            });
            unsafe {
                (*p.0).b = 2;
            }
            t.join().unwrap();
        }
        "#,
        "",
        false,
    );
    let db_dr = art_disjoint_raw.diag.to_diagnostic_db();
    let g_dr = explore(&art_disjoint_raw.net_reduced, &ExploreConfig::default(), &[]);
    let rep_dr = run_checks(
        &art_disjoint_raw.net_reduced,
        &db_dr,
        &g_dr,
        &CheckConfig {
            modes: vec![CheckMode::DataRace],
            ..CheckConfig::default()
        },
    );
    assert!(
        rep_dr.findings.is_empty(),
        "disjoint raw-pointer struct fields (*p).a vs (*p).b must report 0 PN010 races, got {:?}",
        rep_dr.findings
    );

    let art_whole_vs_field = compile_std_mir_fixture(
        "mir_pta_raw_ptr_whole_struct_vs_field_race",
        r#"
        use std::thread;
        struct Pair { a: i32, b: i32 }
        #[derive(Clone, Copy)]
        struct Ptr(*mut Pair);
        unsafe impl Send for Ptr {}
        fn main() {
            let mut pair = Pair { a: 0, b: 0 };
            let p = Ptr(&mut pair as *mut Pair);
            let t = thread::spawn(move || unsafe {
                let pc = p;
                *pc.0 = Pair { a: 1, b: 2 };
            });
            unsafe {
                let _v = (*p.0).a;
            }
            t.join().unwrap();
        }
        "#,
        "",
        false,
    );
    let db_wf = art_whole_vs_field.diag.to_diagnostic_db();
    let g_wf = explore(&art_whole_vs_field.net_reduced, &ExploreConfig::default(), &[]);
    let rep_wf = run_checks(
        &art_whole_vs_field.net_reduced,
        &db_wf,
        &g_wf,
        &CheckConfig {
            modes: vec![CheckMode::DataRace],
            ..CheckConfig::default()
        },
    );
    assert!(
        rep_wf.findings.iter().any(|f| f.kind.code() == "PN010"),
        "whole-struct write *p = Pair vs field read (*p).a must soundly detect PN010, got {:?}",
        rep_wf.findings
    );

    // 7.6 `Vec` range subslice (`&vec[1..]`) via `RangeIndexModel` (`Copy + Load`)
    //     must preserve `H_vec[*]` so `sub[0]` soundly aliases `vec[1]` (even through `&mut vec[1]`).
    let art_vec_sub = compile_std_mir_fixture(
        "mir_pta_vec_range_subslice_and_index_mut",
        r#"
        use std::sync::{Arc, Mutex};
        fn main() {
            let mut v: Vec<Arc<Mutex<i32>>> = Vec::new();
            v.push(Arc::new(Mutex::new(1)));
            v.push(Arc::new(Mutex::new(2)));
            let slot_mut: &mut Arc<Mutex<i32>> = &mut v[1];
            let m_copy = Arc::clone(slot_mut);
            let sub = &v[1..];
            let _g1 = m_copy.lock().unwrap();
            let _g2 = sub[0].lock().unwrap();
        }
        "#,
        "",
        false,
    );
    let db_vs = art_vec_sub.diag.to_diagnostic_db();
    let g_vs = explore(&art_vec_sub.net_reduced, &ExploreConfig::default(), &[]);
    let rep_vs = run_checks(
        &art_vec_sub.net_reduced,
        &db_vs,
        &g_vs,
        &CheckConfig {
            modes: vec![CheckMode::Deadlock],
            ..CheckConfig::default()
        },
    );
    // `v` stores concrete `Arc::new(Mutex::new(..))` heap allocations (non-summary `cap = 1`),
    // and `sub[0]` (`&v[1..][0]`) aliases `m_copy` (`Arc::clone(&mut v[1])`). Verify both direct
    // PTA aliasing in `PointsToIndex` AND end-to-end PN001/PN004 double-lock detection.
    let vec_lock_receivers: Vec<pn_backend::ir::AliasKey> = art_vec_sub
        .all_terms()
        .iter()
        .filter_map(|t| match t {
            CirTerminator::LockAcquire { receiver_key, .. } => Some(*receiver_key),
            _ => None,
        })
        .collect();
    assert_eq!(vec_lock_receivers.len(), 2, "expected 2 LockAcquire terminators");
    assert!(
        art_vec_sub
            .cir
            .pts
            .may_alias(&vec_lock_receivers[0], &vec_lock_receivers[1], false),
        "Vec IndexMut + range subslice `sub[0]` must soundly alias `v[1]` in PointsToIndex, got {:?}",
        art_vec_sub.cir.pts
    );
    assert!(
        rep_vs.findings.iter().any(|f| f.kind.code() == "PN001")
            && rep_vs.findings.iter().any(|f| f.kind.code() == "PN004"),
        "locking m_copy (`v[1]`) and `sub[0]` (`&v[1..][0]`) simultaneously must detect PN001/PN004 double-lock, got {:?}",
        rep_vs.findings
    );

    // 7.7 Double-indirection raw pointer (`(**pp).a` vs `(*p).a` races; `(**pp).a` vs `(*p).b` is race-free).
    let art_dbl_deref = compile_std_mir_fixture(
        "mir_pta_double_deref_raw_ptr_race",
        r#"
        use std::thread;
        struct Pair { a: i32, b: i32 }
        #[derive(Clone, Copy)]
        struct PtrPtr(*mut *mut Pair);
        #[derive(Clone, Copy)]
        struct Ptr(*mut Pair);
        unsafe impl Send for PtrPtr {}
        unsafe impl Send for Ptr {}
        fn main() {
            let mut pair = Pair { a: 0, b: 0 };
            let mut p: *mut Pair = &mut pair as *mut Pair;
            let pp = PtrPtr(&mut p as *mut *mut Pair);
            let p_wrap = Ptr(p);
            let t = thread::spawn(move || unsafe {
                let ppc = pp;
                (**ppc.0).a = 7;
            });
            unsafe {
                let _v = (*p_wrap.0).a;
            }
            t.join().unwrap();
        }
        "#,
        "",
        false,
    );
    let db_dd = art_dbl_deref.diag.to_diagnostic_db();
    let g_dd = explore(&art_dbl_deref.net_reduced, &ExploreConfig::default(), &[]);
    let rep_dd = run_checks(
        &art_dbl_deref.net_reduced,
        &db_dd,
        &g_dd,
        &CheckConfig {
            modes: vec![CheckMode::DataRace],
            ..CheckConfig::default()
        },
    );
    assert!(
        rep_dd.findings.iter().any(|f| f.kind.code() == "PN010"),
        "double-indirection (**pp).a vs (*p).a must soundly detect PN010, got {:?}",
        rep_dd.findings
    );

    // 7.8 Nested sub-struct write `(*p).inner = Inner { .. }` vs `(*p).inner.x` AND
    //     1-field wrapper `*w = Wrap(..)` vs `(*w).0.a` soundly detect PN010 via
    //     scoped SharedMemAccess prefix-to-descendant propagation.
    let art_nested_sub = compile_std_mir_fixture(
        "mir_pta_nested_substruct_raw_ptr_prefix_race",
        r#"
        use std::thread;
        struct Inner { x: i32, y: i32 }
        struct Wrap(Inner);
        #[derive(Clone, Copy)]
        struct Ptr(*mut Wrap);
        unsafe impl Send for Ptr {}
        fn main() {
            let mut w = Wrap(Inner { x: 0, y: 0 });
            let p = Ptr(&mut w as *mut Wrap);
            let t = thread::spawn(move || unsafe {
                let pc = p;
                (*pc.0).0 = Inner { x: 1, y: 2 };
            });
            unsafe {
                let _v = (*p.0).0.x;
            }
            t.join().unwrap();
        }
        "#,
        "",
        false,
    );
    let db_ns = art_nested_sub.diag.to_diagnostic_db();
    let g_ns = explore(&art_nested_sub.net_reduced, &ExploreConfig::default(), &[]);
    let rep_ns = run_checks(
        &art_nested_sub.net_reduced,
        &db_ns,
        &g_ns,
        &CheckConfig {
            modes: vec![CheckMode::DataRace],
            ..CheckConfig::default()
        },
    );
    assert!(
        rep_ns.findings.iter().any(|f| f.kind.code() == "PN010"),
        "nested sub-struct write (*p).0 = Inner vs (*p).0.x must soundly detect PN010, got {:?}",
        rep_ns.findings
    );

    // 7.9 Multi-field pointer deref `(*((*p).inner.ptr)).x` where intermediate `O.0`
    //     is never separately interned in `LocArena`: read-only `apply_chunk` must
    //     recover `Real(O.0.1)` via `Pending { origin, suffix }` and follow its pointee.
    let art_mf_deref = compile_std_mir_fixture(
        "mir_pta_multifield_intermediate_deref_race",
        r#"
        use std::thread;
        struct Target { x: i32, y: i32 }
        struct Inner { _pad: i32, ptr: *mut Target }
        struct Outer { inner: Inner }
        #[derive(Clone, Copy)]
        struct OuterPtr(*mut Outer);
        #[derive(Clone, Copy)]
        struct TargetPtr(*mut Target);
        unsafe impl Send for OuterPtr {}
        unsafe impl Send for TargetPtr {}
        fn main() {
            let mut tgt = Target { x: 0, y: 0 };
            let tptr = &mut tgt as *mut Target;
            let mut outer = Outer { inner: Inner { _pad: 0, ptr: tptr } };
            let op = OuterPtr(&mut outer as *mut Outer);
            let tp = TargetPtr(tptr);
            let t = thread::spawn(move || unsafe {
                let opc = op;
                (*((*opc.0).inner.ptr)).x = 99;
            });
            unsafe {
                let _v = (*tp.0).x;
            }
            t.join().unwrap();
        }
        "#,
        "",
        false,
    );
    let db_mf = art_mf_deref.diag.to_diagnostic_db();
    let g_mf = explore(&art_mf_deref.net_reduced, &ExploreConfig::default(), &[]);
    let rep_mf = run_checks(
        &art_mf_deref.net_reduced,
        &db_mf,
        &g_mf,
        &CheckConfig {
            modes: vec![CheckMode::DataRace],
            ..CheckConfig::default()
        },
    );
    assert!(
        rep_mf.findings.iter().any(|f| f.kind.code() == "PN010"),
        "multi-field pointer deref (*((*p).inner.ptr)).x vs (*tp).x must recover Real(O.0.1) and detect PN010, got {:?}",
        rep_mf.findings
    );
}

// ============================================================================
// Suite 8: Async Coroutine PTA, Boxed dyn Future Dispatch & Soundness Edge Cases
// ============================================================================

#[test]
fn mir_pta_async_coroutines_and_soundness_edge_cases() {
    // 8.1 Context-sensitive `async fn` called at two distinct `.await` sites (`k = 1`):
    //     canonical `CoroutineSavedLocal` projection + call-site-bound coroutine env
    //     keeps `r1` and `r2` strictly disjoint (2 distinct `SyncMutex` resources, 0 false PN001).
    let art_async_k1 = compile_std_mir_fixture(
        "mir_pta_async_k1_two_awaits",
        r#"
        use std::future::Future;
        use std::pin::Pin;
        use std::sync::{Arc, Mutex};
        use std::task::{Context, Poll, Waker};

        struct YieldOnce(bool);
        impl Future for YieldOnce {
            type Output = ();
            fn poll(mut self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<()> {
                if self.0 { Poll::Ready(()) } else { self.0 = true; Poll::Pending }
            }
        }
        fn block_on<F: Future>(fut: F) -> F::Output {
            let mut fut = std::pin::pin!(fut);
            let waker = Waker::noop();
            let mut cx = Context::from_waker(waker);
            loop {
                if let Poll::Ready(v) = fut.as_mut().poll(&mut cx) {
                    return v;
                }
            }
        }
        #[inline(never)]
        async fn passthrough(m: Arc<Mutex<i32>>) -> Arc<Mutex<i32>> {
            YieldOnce(false).await;
            m
        }
        async fn driver() {
            let m1 = Arc::new(Mutex::new(1));
            let m2 = Arc::new(Mutex::new(2));
            let r1 = passthrough(Arc::clone(&m1)).await;
            let r2 = passthrough(Arc::clone(&m2)).await;
            let _g1 = r1.lock().unwrap();
            let _g2 = r2.lock().unwrap();
        }
        fn main() {
            block_on(driver());
        }
        "#,
        "",
        false,
    );
    let async_k1_mutexes = art_async_k1
        .diag
        .resources
        .iter()
        .filter(|r| matches!(r.kind, ResourceKind::SyncMutex))
        .count();
    assert_eq!(
        async_k1_mutexes, 2,
        "async fn called at 2 awaits under k=1 must keep r1 and r2 as 2 distinct SyncMutex resources, got {:?}",
        art_async_k1.diag.resources
    );
    let db_ak1 = art_async_k1.diag.to_diagnostic_db();
    let g_ak1 = explore(&art_async_k1.net_reduced, &ExploreConfig::default(), &[]);
    let rep_ak1 = run_checks(
        &art_async_k1.net_reduced,
        &db_ak1,
        &g_ak1,
        &CheckConfig {
            modes: vec![CheckMode::Deadlock],
            ..CheckConfig::default()
        },
    );
    assert!(
        rep_ak1.findings.is_empty(),
        "locking disjoint async fn return values r1 and r2 must report 0 PN001 false positives, got {:?}",
        rep_ak1.findings
    );

    // 8.2 Type-erased `Pin<Box<dyn Future<Output = Arc<Mutex<i32>>>>>`:
    //     virtual dispatch through `<Pin<Box<dyn Future>> as Future>::poll` must resolve
    //     concrete coroutine `produce_a` so `out` soundly aliases `ma` and stays disjoint from `mb`.
    let art_pin_dyn = compile_std_mir_fixture(
        "mir_pta_pin_box_dyn_future_dispatch",
        r#"
        use std::future::Future;
        use std::pin::Pin;
        use std::sync::{Arc, Mutex};
        use std::task::{Context, Poll, Waker};

        struct YieldOnce(bool);
        impl Future for YieldOnce {
            type Output = ();
            fn poll(mut self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<()> {
                if self.0 { Poll::Ready(()) } else { self.0 = true; Poll::Pending }
            }
        }
        fn block_on<F: Future>(fut: F) -> F::Output {
            let mut fut = std::pin::pin!(fut);
            let waker = Waker::noop();
            let mut cx = Context::from_waker(waker);
            loop {
                if let Poll::Ready(v) = fut.as_mut().poll(&mut cx) {
                    return v;
                }
            }
        }
        #[inline(never)]
        async fn produce_a(m: Arc<Mutex<i32>>) -> Arc<Mutex<i32>> {
            YieldOnce(false).await;
            m
        }
        #[inline(never)]
        async fn produce_b(m: Arc<Mutex<i32>>) -> Arc<Mutex<i32>> {
            YieldOnce(false).await;
            m
        }
        #[inline(never)]
        fn probe_orig_a(m: &Mutex<i32>) { let _g = m.lock().unwrap(); }
        #[inline(never)]
        fn probe_dyn_a(m: &Mutex<i32>) { let _g = m.lock().unwrap(); }
        #[inline(never)]
        fn probe_dyn_b(m: &Mutex<i32>) { let _g = m.lock().unwrap(); }
        async fn poll_a(fut: Pin<Box<dyn Future<Output = Arc<Mutex<i32>>>>>) {
            let out = fut.await;
            probe_dyn_a(&out);
        }
        async fn poll_b(fut: Pin<Box<dyn Future<Output = Arc<Mutex<i32>>>>>) {
            let out = fut.await;
            probe_dyn_b(&out);
        }
        fn main() {
            let ma = Arc::new(Mutex::new(1));
            let mb = Arc::new(Mutex::new(2));
            probe_orig_a(&ma);
            let fa: Pin<Box<dyn Future<Output = Arc<Mutex<i32>>>>> = Box::pin(produce_a(Arc::clone(&ma)));
            let fb: Pin<Box<dyn Future<Output = Arc<Mutex<i32>>>>> = Box::pin(produce_b(Arc::clone(&mb)));
            block_on(poll_a(fa));
            block_on(poll_b(fb));
        }
        "#,
        "",
        false,
    );
    let find_lock_key = |art: &MirNetArtifact, fn_substr: &str| -> pn_backend::ir::AliasKey {
        let f = art
            .cir
            .funcs
            .iter()
            .find(|f| {
                art.diag
                    .resolve(f.def_path)
                    .is_some_and(|s| s.contains(fn_substr))
            })
            .unwrap_or_else(|| panic!("missing CIR func containing {fn_substr}"));
        f.blocks
            .iter()
            .find_map(|b| match b.term {
                CirTerminator::LockAcquire { receiver_key, .. } => Some(receiver_key),
                _ => None,
            })
            .unwrap_or_else(|| panic!("missing LockAcquire in {fn_substr}"))
    };
    let k_orig_a = find_lock_key(&art_pin_dyn, "probe_orig_a");
    let k_dyn_a = find_lock_key(&art_pin_dyn, "probe_dyn_a");
    let k_dyn_b = find_lock_key(&art_pin_dyn, "probe_dyn_b");
    assert!(
        art_pin_dyn.cir.pts.may_alias(&k_orig_a, &k_dyn_a, false),
        "Pin<Box<dyn Future>> virtual dispatch must alias probe_orig_a and probe_dyn_a"
    );
    assert!(
        !art_pin_dyn.cir.pts.may_alias(&k_orig_a, &k_dyn_b, false),
        "Pin<Box<dyn Future>> virtual dispatch must keep probe_orig_a and probe_dyn_b disjoint"
    );

    // 8.3 `?` operator (`Try::branch`), `vec![...]` (`box_new_uninit` + `ManuallyDrop`),
    //     and `core::mem::swap` must soundly propagate `Arc<Mutex<i32>>` aliases.
    let art_edge = compile_std_mir_fixture(
        "mir_pta_try_vec_macro_and_mem_swap",
        r#"
        use std::sync::{Arc, Mutex};
        #[inline(never)]
        fn unwrap_try(opt: Option<Arc<Mutex<i32>>>) -> Option<Arc<Mutex<i32>>> {
            let v = opt?;
            Some(v)
        }
        #[inline(never)]
        fn probe_orig(m: &Mutex<i32>) { let _g = m.lock().unwrap(); }
        #[inline(never)]
        fn probe_after_try_and_swap(m: &Mutex<i32>) { let _g = m.lock().unwrap(); }
        #[inline(never)]
        fn probe_vec_elem(m: &Mutex<i32>) { let _g = m.lock().unwrap(); }
        fn main() {
            let m1 = Arc::new(Mutex::new(1));
            let m2 = Arc::new(Mutex::new(2));
            probe_orig(&m1);
            let mut a = unwrap_try(Some(Arc::clone(&m1))).unwrap();
            let mut b = Arc::clone(&m2);
            std::mem::swap(&mut a, &mut b);
            probe_after_try_and_swap(&b);
            let v = vec![Arc::clone(&m1)];
            probe_vec_elem(&v[0]);
        }
        "#,
        "",
        false,
    );
    let k_e_orig = find_lock_key(&art_edge, "probe_orig");
    let k_e_swap = find_lock_key(&art_edge, "probe_after_try_and_swap");
    let k_e_vec = find_lock_key(&art_edge, "probe_vec_elem");
    assert!(
        art_edge.cir.pts.may_alias(&k_e_orig, &k_e_swap, false),
        "`?` operator + `mem::swap` must soundly alias probe_orig and probe_after_try_and_swap"
    );
    assert!(
        art_edge.cir.pts.may_alias(&k_e_orig, &k_e_vec, false),
        "`vec![...]` macro must soundly alias probe_orig and probe_vec_elem"
    );
}
