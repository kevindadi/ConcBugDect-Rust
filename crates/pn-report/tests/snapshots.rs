use std::sync::Arc;

use pn_check::{
    BlockedUnitSnapshot, CheckFinding, CheckReport, CheckStats, FindingKind, Severity, SpanLabel,
    WitnessTrace,
};
use pn_engine::{ExploreConfig, StaticPor, explore};
use pn_ir::{
    DiagnosticDb, ExecUnitKind, NetBuilder, PlaceRoleKind, ResourceKind, SemanticAction,
    SourceAnchor,
};
use pn_report::{
    ReportEmitConfig, ReportFormat,
    html::render_html_report,
    refine_finding_trace,
    sarif::build_sarif,
    terminal::render_report_document,
};

fn build_ab_ba_sample() -> (
    pn_ir::CompiledNet,
    DiagnosticDb,
    pn_engine::CsrStateGraph,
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
        pn_ir::SourceAnchorId::NONE,
    );
    let u1 = db.add_exec_unit(
        ExecUnitKind::OsThread,
        "worker".into(),
        fn_t1,
        pn_ir::SourceAnchorId::NONE,
    );

    let m1 = db.add_resource(
        "m1#0".into(),
        None,
        ResourceKind::SyncMutex,
        pn_ir::SourceAnchorId::NONE,
        1,
        1,
    );
    let m2 = db.add_resource(
        "m2#1".into(),
        None,
        ResourceKind::SyncMutex,
        pn_ir::SourceAnchorId::NONE,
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
                pn_check::TraceStep {
                    from_state: 0,
                    trans: t0_acq_m1,
                    to_state: 1,
                },
                pn_check::TraceStep {
                    from_state: 1,
                    trans: t1_acq_m2,
                    to_state: 2,
                },
                pn_check::TraceStep {
                    from_state: 2,
                    trans: t0_step,
                    to_state: 3,
                },
                pn_check::TraceStep {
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

    let html = render_html_report(&net, &db, &graph, &report, &refined, &cfg);
    assert!(html.contains("__PN_REPORT_DATA__") == false);
    assert!(html.contains("ConcBugDetector Report"));
    assert!(
        !html.contains("http://") && !html.contains("https://"),
        "HTML report must not contain external HTTP/HTTPS links"
    );
}
