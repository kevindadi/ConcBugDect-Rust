use std::sync::Arc;

use pn_backend::check::{
    BlockedUnitSnapshot, CheckFinding, CheckReport, CheckStats, FindingKind, Severity, SpanLabel,
    WitnessTrace,
};
use pn_backend::engine::{ExploreConfig, StaticPor, explore};
use pn_backend::ir::{
    DiagnosticDb, ExecUnitKind, NetBuilder, PlaceRoleKind, ResourceKind, SemanticAction,
    SourceAnchor,
};
use pn_backend::report::{
    ReportEmitConfig, ReportFormat,
    html::render_html_report,
    refine_finding_trace,
    sarif::build_sarif,
    terminal::render_report_document,
};

fn build_ab_ba_sample() -> (
    pn_backend::ir::CompiledNet,
    DiagnosticDb,
    pn_backend::engine::CsrStateGraph,
    StaticPor,
    CheckReport,
) {
    let src = "\
fn demo() {
    let m1 = Mutex::new(1);
    let m2 = Mutex::new(2);
    lock_both(&m1, &m2);
}
";
    let mut db = DiagnosticDb::new();
    let fid = db.register_file("src/demo.rs", Some(Arc::from(src)));
    let fn_main = db.intern("main");
    let fn_t1 = db.intern("worker");
    let u0 = db.add_exec_unit(
        ExecUnitKind::MainThread,
        "main".into(),
        fn_main,
        pn_backend::ir::SourceAnchorId::NONE,
    );
    let u1 = db.add_exec_unit(
        ExecUnitKind::OsThread,
        "worker".into(),
        fn_t1,
        pn_backend::ir::SourceAnchorId::NONE,
    );

    let m1 = db.add_resource(
        "m1#0".into(),
        None,
        ResourceKind::SyncMutex,
        pn_backend::ir::SourceAnchorId::NONE,
        1,
        1,
    );
    let m2 = db.add_resource(
        "m2#1".into(),
        None,
        ResourceKind::SyncMutex,
        pn_backend::ir::SourceAnchorId::NONE,
        1,
        1,
    );

    let a_lock1 = db.add_anchor(SourceAnchor {
        file: fid,
        byte_start: src.find("Mutex::new(1)").unwrap() as u32,
        byte_end: (src.find("Mutex::new(1)").unwrap() + 13) as u32,
        start_line: 2,
        start_col: 14,
        end_line: 2,
        end_col: 27,
        enclosing_fn: fn_main,
        var_name: None,
        macro_callsite: None,
        macro_name: None,
    });
    let a_lock2 = db.add_anchor(SourceAnchor {
        file: fid,
        byte_start: src.find("Mutex::new(2)").unwrap() as u32,
        byte_end: (src.find("Mutex::new(2)").unwrap() + 13) as u32,
        start_line: 3,
        start_col: 14,
        end_line: 3,
        end_col: 27,
        enclosing_fn: fn_t1,
        var_name: None,
        macro_callsite: None,
        macro_name: None,
    });

    let mut b = NetBuilder::new();
    let p0_0 = b.add_place("p0_0".into(), PlaceRoleKind::Control(u0), 1, None, a_lock1);
    let p0_1 = b.add_place("p0_1".into(), PlaceRoleKind::Control(u0), 0, None, a_lock1);
    let p0_2 = b.add_place("p0_2".into(), PlaceRoleKind::Control(u0), 0, None, a_lock1);
    let p0_end = b.add_place("p0_end".into(), PlaceRoleKind::FuncEnd(u0), 0, None, a_lock1);

    let p1_0 = b.add_place("p1_0".into(), PlaceRoleKind::Control(u1), 1, None, a_lock2);
    let p1_1 = b.add_place("p1_1".into(), PlaceRoleKind::Control(u1), 0, None, a_lock2);
    let p1_2 = b.add_place("p1_2".into(), PlaceRoleKind::Control(u1), 0, None, a_lock2);
    let p1_end = b.add_place("p1_end".into(), PlaceRoleKind::FuncEnd(u1), 0, None, a_lock2);

    let p_m1 = b.add_place("m1#0".into(), PlaceRoleKind::ResourcePool(m1), 1, Some(1), a_lock1);
    let p_m2 = b.add_place("m2#1".into(), PlaceRoleKind::ResourcePool(m2), 1, Some(1), a_lock2);

    // Interleave u0(m1) -> u1(m2)
    let t0_acq_m1 = b.add_transition(
        "u0_acq_m1".into(),
        Some(u0),
        SemanticAction::AcquireEnter {
            unit: u0,
            res: m1,
            is_write: true,
        },
        a_lock1,
    );
    b.add_input(p0_0, t0_acq_m1, 1);
    b.add_input(p_m1, t0_acq_m1, 1);
    b.add_output(t0_acq_m1, p0_1, 1);

    let t0_step = b.add_transition(
        "u0_noop".into(),
        Some(u0),
        SemanticAction::NoopControl,
        a_lock1,
    );
    b.add_input(p0_1, t0_step, 1);
    b.add_output(t0_step, p0_2, 1);

    let t0_acq_m2 = b.add_transition(
        "u0_acq_m2".into(),
        Some(u0),
        SemanticAction::AcquireEnter {
            unit: u0,
            res: m2,
            is_write: true,
        },
        a_lock1,
    );
    b.add_input(p0_2, t0_acq_m2, 1);
    b.add_input(p_m2, t0_acq_m2, 1);
    b.add_output(t0_acq_m2, p0_end, 1);
    b.add_output(t0_acq_m2, p_m1, 1);
    b.add_output(t0_acq_m2, p_m2, 1);

    let t1_acq_m2 = b.add_transition(
        "u1_acq_m2".into(),
        Some(u1),
        SemanticAction::AcquireEnter {
            unit: u1,
            res: m2,
            is_write: true,
        },
        a_lock2,
    );
    b.add_input(p1_0, t1_acq_m2, 1);
    b.add_input(p_m2, t1_acq_m2, 1);
    b.add_output(t1_acq_m2, p1_1, 1);

    let t1_step = b.add_transition(
        "u1_noop".into(),
        Some(u1),
        SemanticAction::NoopControl,
        a_lock2,
    );
    b.add_input(p1_1, t1_step, 1);
    b.add_output(t1_step, p1_2, 1);

    let t1_acq_m1 = b.add_transition(
        "u1_acq_m1".into(),
        Some(u1),
        SemanticAction::AcquireEnter {
            unit: u1,
            res: m1,
            is_write: true,
        },
        a_lock2,
    );
    b.add_input(p1_2, t1_acq_m1, 1);
    b.add_input(p_m1, t1_acq_m1, 1);
    b.add_output(t1_acq_m1, p1_end, 1);
    b.add_output(t1_acq_m1, p_m1, 1);
    b.add_output(t1_acq_m1, p_m2, 1);

    let net = b.build();
    let por = StaticPor::build(&net, &[]);
    let graph = explore(&net, &ExploreConfig::default(), &[]);
    assert!(!graph.deadlock_states.is_empty());

    let finding = CheckFinding {
        kind: FindingKind::GlobalDeadlock,
        severity: Severity::Error,
        title: "Deadlock detected (2 execution unit(s) permanently blocked)".to_string(),
        summary: "T0 holds m1#0 and waits for m2#1; T1 holds m2#1 and waits for m1#0.".to_string(),
        hint: "Acquire m1 and m2 in a consistent global order.".to_string(),
        spans: vec![
            SpanLabel {
                anchor: a_lock1,
                label: "T0 holds m1#0 here".to_string(),
                primary: true,
            },
            SpanLabel {
                anchor: a_lock2,
                label: "T1 holds m2#1 here".to_string(),
                primary: false,
            },
        ],
        blocked_units: vec![
            BlockedUnitSnapshot {
                unit: u0,
                waiting_on: Some(m2),
                holding: vec![m1],
                anchor: a_lock1,
            },
            BlockedUnitSnapshot {
                unit: u1,
                waiting_on: Some(m1),
                holding: vec![m2],
                anchor: a_lock2,
            },
        ],
        trace: Some(WitnessTrace::finite(
            vec![
                pn_backend::check::TraceStep {
                    from_state: 0,
                    trans: t0_acq_m1,
                    to_state: 1,
                },
                pn_backend::check::TraceStep {
                    from_state: 1,
                    trans: t1_acq_m2,
                    to_state: 2,
                },
                pn_backend::check::TraceStep {
                    from_state: 2,
                    trans: t0_step,
                    to_state: 3,
                },
                pn_backend::check::TraceStep {
                    from_state: 3,
                    trans: t1_step,
                    to_state: 4,
                },
            ],
            graph.deadlock_states[0],
            "Interleaved AB-BA deadlock",
        )),
    };

    let report = CheckReport {
        findings: vec![finding],
        p_semiflows: Vec::new(),
        stats: CheckStats {
            p_invariants_found: 2,
            lp_pruned_targets: 0,
            detectors_run: vec!["deadlock".to_string()],
            spec_vacuous_warnings: Vec::new(),
            elapsed: std::time::Duration::from_millis(1),
            ..Default::default()
        },
    };
    (net, db, graph, por, report)
}

#[test]
fn terminal_report_and_foata_refiner_snapshot() {
    let (net, db, graph, por, mut report) = build_ab_ba_sample();
    let cfg = ReportEmitConfig {
        crate_name: "ab_ba_demo".to_string(),
        modes_label: "Deadlock".to_string(),
        formats: vec![ReportFormat::Text, ReportFormat::Html, ReportFormat::Sarif],
        ..Default::default()
    };
    let refined: Vec<_> = report
        .findings
        .iter()
        .map(|f| refine_finding_trace(&net, &db, &graph, &por, f))
        .collect();
    // 2 NoopControl steps elided!
    assert_eq!(refined[0].as_ref().unwrap().elided_noop_count, 2);

    // Fix check-time to deterministic 1.00ms so snapshot stays reproducible.
    report.stats.elapsed = std::time::Duration::from_millis(1);
    let doc = render_report_document(&net, &db, &report, &refined, &cfg, None, "Deadlock", false);
    insta::assert_snapshot!("deadlock_ariadne_swimlane", doc);
}

#[test]
fn sarif_validates_and_html_is_strictly_self_contained() {
    let (net, db, graph, por, report) = build_ab_ba_sample();
    let cfg = ReportEmitConfig {
        crate_name: "ab_ba_demo".to_string(),
        modes_label: "Deadlock".to_string(),
        ..Default::default()
    };
    let refined: Vec<_> = report
        .findings
        .iter()
        .map(|f| refine_finding_trace(&net, &db, &graph, &por, f))
        .collect();

    let sarif = build_sarif(&db, &report, &refined, &cfg).expect("SARIF must serialize cleanly");
    assert_eq!(sarif.runs.len(), 1);
    assert_eq!(sarif.runs[0].results.as_ref().unwrap().len(), 1);

    let sarif_val = serde_json::to_value(&sarif).expect("SARIF value");
    let rules = sarif_val["runs"][0]["tool"]["driver"]["rules"]
        .as_array()
        .expect("rules array");
    let pn041 = rules
        .iter()
        .find(|r| r["id"] == "PN041")
        .expect("PN041 rule present");
    assert_eq!(pn041["name"], "ChannelClosedSendOrDeadlock");
    assert_eq!(
        sarif_val["runs"][0]["results"][0]["properties"]["verificationBasis"],
        "petri_net_model_check"
    );

    let html = render_html_report(&net, &db, &graph, &report, &refined, &cfg);
    assert!(html.contains("__PN_REPORT_DATA__") == false);
    assert!(html.contains("ConcBugDetector Report"));
    assert!(html.contains("petri_net_model_check"));
    assert!(
        !html.contains("http://") && !html.contains("https://"),
        "HTML report must not contain external HTTP/HTTPS links"
    );
}

#[test]
fn static_lint_findings_disclose_basis_and_all_mode_emits_atomicity_report() {
    let (net, db, graph, por, mut report) = build_ab_ba_sample();
    report.findings.push(CheckFinding {
        kind: FindingKind::BlockingInAsync {
            unit: pn_backend::ir::ExecUnitId(0),
            api_name: "std::thread::sleep".to_string(),
        },
        severity: Severity::Error,
        title: "Blocking call `std::thread::sleep` inside async context".to_string(),
        summary: "Async unit calls std::thread::sleep.".to_string(),
        hint: "Use tokio::time::sleep.".to_string(),
        spans: Vec::new(),
        blocked_units: Vec::new(),
        trace: None,
    });

    let tmp_dir = std::env::temp_dir().join(format!(
        "pn_report_basis_test_{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&tmp_dir);
    let cfg = ReportEmitConfig {
        crate_name: "basis_demo".to_string(),
        modes_label: "All".to_string(),
        output_dir: tmp_dir.clone(),
        formats: vec![
            ReportFormat::Text,
            ReportFormat::Html,
            ReportFormat::Sarif,
            ReportFormat::Json,
        ],
        emit_stdout_color: false,
        emit_slice_dots: false,
    };

    pn_backend::report::emit_all_outputs(&net, &db, &graph, &por, &report, &cfg)
        .expect("emit_all_outputs must succeed");

    // 1. `-m all` must emit atomicity_report.txt
    assert!(
        tmp_dir.join("atomicity_report.txt").is_file(),
        "modes_label='All' must emit atomicity_report.txt"
    );

    // 2. Plain text report discloses static pattern lint basis for PN043
    let report_txt = std::fs::read_to_string(tmp_dir.join("report.txt")).unwrap();
    assert!(
        report_txt.contains("Basis: static pattern lint"),
        "terminal report must disclose static pattern lint basis for PN043:\n{report_txt}"
    );

    // 3. report.json records separate formal & static-lint counts
    let json_val: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(tmp_dir.join("report.json")).unwrap())
            .unwrap();
    assert_eq!(json_val["formal_findings_count"], 1);
    assert_eq!(json_val["static_lint_findings_count"], 1);
    assert_eq!(
        json_val["finding_verification_bases"],
        serde_json::json!(["petri_net_model_check", "static_pattern_lint"])
    );

    // 4. SARIF tags result 0 as petri_net_model_check and result 1 as static_pattern_lint
    let sarif_val: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(tmp_dir.join("report.sarif")).unwrap())
            .unwrap();
    assert_eq!(
        sarif_val["runs"][0]["results"][0]["properties"]["verificationBasis"],
        "petri_net_model_check"
    );
    assert_eq!(
        sarif_val["runs"][0]["results"][1]["properties"]["verificationBasis"],
        "static_pattern_lint"
    );

    // 5. HTML stays offline and includes both basis labels
    let html = std::fs::read_to_string(tmp_dir.join("report.html")).unwrap();
    assert!(!html.contains("http://") && !html.contains("https://"));
    assert!(html.contains("Static Lint"));
    assert!(html.contains("Formal PN"));

    let _ = std::fs::remove_dir_all(&tmp_dir);
}

#[test]
fn emit_all_outputs_routes_livelock_starvation_boundedness_and_spec_reports_accurately() {
    let (net, db, graph, por, mut report) = build_ab_ba_sample();
    // Replace initial findings with a representative cross-mode set:
    // PN005 (LostWakeup -> deadlock), PN006 (Starvation -> starvation),
    // PN007 (Livelock -> soundness), PN011 (CapacityOverflow -> boundedness),
    // PN050 (SpecViolation -> spec).
    report.findings = vec![
        CheckFinding {
            kind: FindingKind::LostWakeup {
                unit: pn_backend::ir::ExecUnitId(0),
                res: pn_backend::ir::ResourceId(0),
            },
            severity: Severity::Error,
            title: "Lost wakeup on cv".into(),
            summary: "Notify missed waiter.".into(),
            hint: String::new(),
            spans: Vec::new(),
            blocked_units: Vec::new(),
            trace: None,
        },
        CheckFinding {
            kind: FindingKind::Starvation {
                unit: pn_backend::ir::ExecUnitId(1),
                res: pn_backend::ir::ResourceId(0),
            },
            severity: Severity::Warning,
            title: "Starvation on m1".into(),
            summary: "T1 starved.".into(),
            hint: String::new(),
            spans: Vec::new(),
            blocked_units: Vec::new(),
            trace: None,
        },
        CheckFinding {
            kind: FindingKind::Livelock {
                active_units: vec![pn_backend::ir::ExecUnitId(0)],
                bscc_size: 2,
            },
            severity: Severity::Error,
            title: "Spin livelock BSCC".into(),
            summary: "Unit spins forever.".into(),
            hint: String::new(),
            spans: Vec::new(),
            blocked_units: Vec::new(),
            trace: None,
        },
        CheckFinding {
            kind: FindingKind::CapacityOverflow {
                place_name: "ch_buf".into(),
                res: Some(pn_backend::ir::ResourceId(0)),
                capacity: 4,
                kind: "unbounded_backlog".into(),
            },
            severity: Severity::Error,
            title: "Channel backlog overflow".into(),
            summary: "Unbounded token pump.".into(),
            hint: String::new(),
            spans: Vec::new(),
            blocked_units: Vec::new(),
            trace: None,
        },
        CheckFinding {
            kind: FindingKind::SpecViolation {
                spec_name: "INV: !deadlocked".into(),
            },
            severity: Severity::Error,
            title: "Custom invariant violated".into(),
            summary: "INV failed.".into(),
            hint: String::new(),
            spans: Vec::new(),
            blocked_units: Vec::new(),
            trace: None,
        },
    ];

    let tmp_dir = std::env::temp_dir().join(format!(
        "pn_report_routing_test_{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&tmp_dir);
    let cfg = ReportEmitConfig {
        crate_name: "routing_demo".to_string(),
        modes_label: "All".to_string(),
        output_dir: tmp_dir.clone(),
        formats: vec![ReportFormat::Text],
        emit_stdout_color: false,
        emit_slice_dots: false,
    };

    pn_backend::report::emit_all_outputs(&net, &db, &graph, &por, &report, &cfg)
        .expect("emit_all_outputs must succeed");

    // 1. soundness_report.txt MUST include PN007 Livelock and report BUG FOUND.
    let soundness_txt = std::fs::read_to_string(tmp_dir.join("soundness_report.txt")).unwrap();
    assert!(soundness_txt.contains("Result: BUG FOUND"));
    assert!(soundness_txt.contains("Bug count: 1"));
    assert!(soundness_txt.contains("PN007"));
    assert!(!soundness_txt.contains("PN005"));
    assert!(!soundness_txt.contains("PN006"));

    // 2. deadlock_report.txt MUST include PN005 LostWakeup and NOT PN006/PN007.
    let deadlock_txt = std::fs::read_to_string(tmp_dir.join("deadlock_report.txt")).unwrap();
    assert!(deadlock_txt.contains("Result: BUG FOUND"));
    assert!(deadlock_txt.contains("Bug count: 1"));
    assert!(deadlock_txt.contains("PN005"));
    assert!(!deadlock_txt.contains("PN006"));
    assert!(!deadlock_txt.contains("PN007"));

    // 3. starvation_report.txt MUST include PN006 Starvation and NOT PN005/PN007.
    let starvation_txt = std::fs::read_to_string(tmp_dir.join("starvation_report.txt")).unwrap();
    assert!(starvation_txt.contains("Result: BUG FOUND"));
    assert!(starvation_txt.contains("Bug count: 1"));
    assert!(starvation_txt.contains("PN006"));
    assert!(!starvation_txt.contains("PN005"));
    assert!(!starvation_txt.contains("PN007"));

    // 4. boundedness_report.txt MUST be emitted with PN011.
    let boundedness_txt =
        std::fs::read_to_string(tmp_dir.join("boundedness_report.txt")).unwrap();
    assert!(boundedness_txt.contains("Result: BUG FOUND"));
    assert!(boundedness_txt.contains("PN011"));

    // 5. spec_report.txt MUST be emitted with PN050.
    let spec_txt = std::fs::read_to_string(tmp_dir.join("spec_report.txt")).unwrap();
    assert!(spec_txt.contains("Result: BUG FOUND"));
    assert!(spec_txt.contains("PN050"));

    let _ = std::fs::remove_dir_all(&tmp_dir);
}
