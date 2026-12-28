use std::collections::BTreeMap;

use pn_backend::engine::{ExploreConfig, explore};
use pn_backend::ir::{
    AtomicOrd, CirBlock, CirFunc, CirLocal, CirPredicateDecl, CirProgram, CirStmtOp,
    CirTerminator, CirTraceTag, CompiledNet, DiagnosticDb, ExecUnitId, ExecUnitKind, FileId,
    LockKind, NetArcKind, NetBuilder, PlaceRoleKind, PointsToIndex, PrimitiveLocalTag,
    ResourceKind, SemanticAction, SharedAccessEvent, SourceAnchor, SourceAnchorId, SpawnKind,
};
use pn_backend::model::{LowerOptions, ModelRegistry, compile_cir_to_net};
use pn_backend::unipn_bridge::{
    UnipnExportFormat, UnipnExportOptions, compiled_net_to_unipn, export_compiled_net,
    resolve_backend_witness, verify_with_builtin_data, verify_with_builtin_lpn,
    write_unipn_exports,
};
use unipn::{
    AnalysisConfig, BackendVerdict, ExternalCodec, HigherOrderConfig, JsonCodec, ProfileFlag,
    QuerySpec, UNIPN_MODEL_SCHEMA, UNIPN_REPORT_SCHEMA, UnipnReportEnvelope,
};

fn make_anchor(db: &mut DiagnosticDb, file: FileId, line: u32, fn_name: &str) -> SourceAnchorId {
    let fn_sym = db.intern(fn_name);
    db.add_anchor(SourceAnchor {
        file,
        byte_start: line * 10,
        byte_end: line * 10 + 8,
        start_line: line,
        start_col: 5,
        end_line: line,
        end_col: 13,
        enclosing_fn: fn_sym,
        ..Default::default()
    })
}

/// Builds a two-thread AB-BA (deadlocking) or AB-AB (deadlock-free) mutex net.
fn build_two_mutex_net(deadlock: bool) -> (CompiledNet, DiagnosticDb) {
    let mut db = DiagnosticDb::new();
    let file = db.register_file("src/mutex_demo.rs", None);
    let a_t1 = make_anchor(&mut db, file, 10, "worker_1");
    let a_t2 = make_anchor(&mut db, file, 20, "worker_2");
    let f1 = db.intern("worker_1");
    let f2 = db.intern("worker_2");
    let u1 = db.add_exec_unit(ExecUnitKind::MainThread, "t1".into(), f1, a_t1);
    let u2 = db.add_exec_unit(ExecUnitKind::OsThread, "t2".into(), f2, a_t2);

    let r_a = db.add_resource("mtx_a".into(), None, ResourceKind::SyncMutex, a_t1, 1, 1);
    let r_b = db.add_resource("mtx_b".into(), None, ResourceKind::SyncMutex, a_t2, 1, 1);

    let mut b = NetBuilder::new();
    let p_a = b.add_place("mtx_a".into(), PlaceRoleKind::ResourcePool(r_a), 1, Some(1), a_t1);
    let p_b = b.add_place("mtx_b".into(), PlaceRoleKind::ResourcePool(r_b), 1, Some(1), a_t2);

    // Thread 1 always acquires A then B.
    let t1_0 = b.add_place("t1_start".into(), PlaceRoleKind::FuncStart(u1), 1, Some(1), a_t1);
    let t1_1 = b.add_place("t1_holds_a".into(), PlaceRoleKind::Control(u1), 0, Some(1), a_t1);
    let t1_2 = b.add_place("t1_holds_ab".into(), PlaceRoleKind::Control(u1), 0, Some(1), a_t1);
    let t1_end = b.add_place("t1_end".into(), PlaceRoleKind::FuncEnd(u1), 0, Some(1), a_t1);

    let tr_t1_a = b.add_transition(
        "t1_lock_a".into(),
        Some(u1),
        SemanticAction::AcquireEnter {
            unit: u1,
            res: r_a,
            is_write: true,
        },
        a_t1,
    );
    b.add_input(t1_0, tr_t1_a, 1);
    b.add_input(p_a, tr_t1_a, 1);
    b.add_output(tr_t1_a, t1_1, 1);

    let tr_t1_b = b.add_transition(
        "t1_lock_b".into(),
        Some(u1),
        SemanticAction::AcquireEnter {
            unit: u1,
            res: r_b,
            is_write: true,
        },
        a_t1,
    );
    b.add_input(t1_1, tr_t1_b, 1);
    b.add_input(p_b, tr_t1_b, 1);
    b.add_output(tr_t1_b, t1_2, 1);

    let tr_t1_rel = b.add_transition(
        "t1_unlock_ab".into(),
        Some(u1),
        SemanticAction::Release {
            unit: u1,
            res: r_a,
            is_write: true,
            is_cleanup: false,
        },
        a_t1,
    );
    b.add_input(t1_2, tr_t1_rel, 1);
    b.add_output(tr_t1_rel, p_a, 1);
    b.add_output(tr_t1_rel, p_b, 1);
    b.add_output(tr_t1_rel, t1_end, 1);

    // Thread 2 acquires B then A (deadlock) or A then B (safe).
    let t2_0 = b.add_place("t2_start".into(), PlaceRoleKind::FuncStart(u2), 1, Some(1), a_t2);
    let t2_1 = b.add_place("t2_mid".into(), PlaceRoleKind::Control(u2), 0, Some(1), a_t2);
    let t2_2 = b.add_place("t2_both".into(), PlaceRoleKind::Control(u2), 0, Some(1), a_t2);
    let t2_end = b.add_place("t2_end".into(), PlaceRoleKind::FuncEnd(u2), 0, Some(1), a_t2);

    let (first_p, first_r, second_p, second_r) = if deadlock {
        (p_b, r_b, p_a, r_a)
    } else {
        (p_a, r_a, p_b, r_b)
    };

    let tr_t2_1 = b.add_transition(
        "t2_lock_1".into(),
        Some(u2),
        SemanticAction::AcquireEnter {
            unit: u2,
            res: first_r,
            is_write: true,
        },
        a_t2,
    );
    b.add_input(t2_0, tr_t2_1, 1);
    b.add_input(first_p, tr_t2_1, 1);
    b.add_output(tr_t2_1, t2_1, 1);

    let tr_t2_2 = b.add_transition(
        "t2_lock_2".into(),
        Some(u2),
        SemanticAction::AcquireEnter {
            unit: u2,
            res: second_r,
            is_write: true,
        },
        a_t2,
    );
    b.add_input(t2_1, tr_t2_2, 1);
    b.add_input(second_p, tr_t2_2, 1);
    b.add_output(tr_t2_2, t2_2, 1);

    let tr_t2_rel = b.add_transition(
        "t2_unlock_both".into(),
        Some(u2),
        SemanticAction::Release {
            unit: u2,
            res: first_r,
            is_write: true,
            is_cleanup: false,
        },
        a_t2,
    );
    b.add_input(t2_2, tr_t2_rel, 1);
    b.add_output(tr_t2_rel, p_a, 1);
    b.add_output(tr_t2_rel, p_b, 1);
    b.add_output(tr_t2_rel, t2_end, 1);

    b.entry_start = Some(t1_0);
    b.entry_end = Some(t1_end);
    (b.build(), db)
}

#[test]
fn lpn_deadlock_parity_and_witness_resolution_match_pn_engine() {
    for deadlock in [true, false] {
        let (net, db) = build_two_mutex_net(deadlock);
        let pn_graph = explore(&net, &ExploreConfig::default(), &[]);
        assert_eq!(!pn_graph.deadlock_states.is_empty(), deadlock);

        let (result, converted) = verify_with_builtin_lpn(
            &net,
            Some(&db),
            &UnipnExportOptions::lpn(),
            &QuerySpec::DeadlockFreedom,
            AnalysisConfig::default(),
        )
        .expect("LPN conversion and verification");

        assert!(converted.model.profiles.is_lpn_subset());
        assert!(!converted.model.profiles.has_timing());
        assert!(!converted.model.profiles.has_color_or_data());
        assert!(result.degradations.is_exact());

        if deadlock {
            assert_eq!(result.verdict, BackendVerdict::Violated);
            let steps = resolve_backend_witness(&result, &converted.id_map, &net, Some(&db));
            assert_eq!(steps.len(), 2, "AB-BA deadlock witness must be 2 lock steps");
            for step in &steps {
                assert!(step.trans_id.is_some());
                assert!(step.anchor.as_deref().is_some_and(|s| s.contains("src/mutex_demo.rs:")));
            }
        } else {
            assert_eq!(result.verdict, BackendVerdict::Satisfied);
            assert!(result.witness.is_empty());
        }

        // Exact reachable state-count parity between pn-engine and UniPN LPN explorer.
        let unipn_graph = converted.model.explore_lpn(&AnalysisConfig::default());
        assert_eq!(unipn_graph.state_count(), pn_graph.state_count());
    }
}

#[test]
fn extended_arcs_clamp_func_end_and_explicit_control_sink_align() {
    let mut db = DiagnosticDb::new();
    let f = db.intern("async_demo");
    let u0 = db.add_exec_unit(ExecUnitKind::AsyncTask, "task0".into(), f, SourceAnchorId::NONE);
    let res_n = db.add_resource("notify".into(), None, ResourceKind::TokioNotify, SourceAnchorId::NONE, 1, 1);

    let mut b = NetBuilder::new();
    let p_start = b.add_place("start".into(), PlaceRoleKind::FuncStart(u0), 1, Some(1), SourceAnchorId::NONE);
    let p_waiters = b.add_place("waiters".into(), PlaceRoleKind::ResourcePool(res_n), 2, Some(4), SourceAnchorId::NONE);
    let p_woke = b.add_place("woke".into(), PlaceRoleKind::ResourcePool(res_n), 0, Some(1), SourceAnchorId::NONE);
    let p_flag = b.add_place("flag".into(), PlaceRoleKind::ResourcePool(res_n), 1, Some(1), SourceAnchorId::NONE);
    let p_inh = b.add_place("inhibit".into(), PlaceRoleKind::ResourcePool(res_n), 0, Some(1), SourceAnchorId::NONE);
    let p_end = b.add_place("task0_end".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);

    let t_bcast = b.add_transition(
        "notify_waiters".into(),
        Some(u0),
        SemanticAction::Notify {
            unit: u0,
            res: res_n,
            notify_all: true,
        },
        SourceAnchorId::NONE,
    );
    b.add_input(p_start, t_bcast, 1);
    b.add_arc(p_flag, t_bcast, NetArcKind::Read(1));
    b.add_arc(p_inh, t_bcast, NetArcKind::Inhibitor(1));
    b.add_arc(p_flag, t_bcast, NetArcKind::Reset);
    b.add_arc(p_waiters, t_bcast, NetArcKind::BroadcastTo(p_woke));
    b.add_output(t_bcast, p_end, 1);
    b.entry_start = Some(p_start);
    b.entry_end = Some(p_end);

    let net = b.build();
    let converted = compiled_net_to_unipn(&net, Some(&db), &UnipnExportOptions::lpn())
        .expect("convert extended-arc net");

    assert!(converted.model.profiles.contains(ProfileFlag::ExtendedArcs));
    assert!(converted.model.degradations.is_exact());
    assert_eq!(
        converted.model.net.places[p_end.index()]
            .ext
            .metadata
            .get("pn.role")
            .map(String::as_str),
        Some("FuncEnd")
    );

    // Broadcast moves 2 tokens into p_woke (capacity 1, Clamp) -> saturates to 1 without blocking,
    // and FuncEnd is terminal so no deadlock is reported.
    let pn_graph = explore(&net, &ExploreConfig::default(), &[]);
    let (res, _) = verify_with_builtin_lpn(
        &net,
        Some(&db),
        &UnipnExportOptions::lpn(),
        &QuerySpec::DeadlockFreedom,
        AnalysisConfig::default(),
    )
    .expect("verify extended-arc net");
    assert!(pn_graph.deadlock_states.is_empty());
    assert_eq!(res.verdict, BackendVerdict::Satisfied);
    let unipn_graph = converted.model.explore_lpn(&AnalysisConfig::default());
    assert_eq!(unipn_graph.state_count(), pn_graph.state_count());
    let final_m = unipn_graph.states.last().unwrap();
    assert_eq!(final_m.tokens(converted.place_map[p_woke.index()]), 1);
    assert_eq!(final_m.tokens(converted.place_map[p_flag.index()]), 0);

    // Explicit non-terminal Control sink with zero outgoing arcs MUST be flagged as deadlock.
    let mut b_sink = NetBuilder::new();
    let stuck = b_sink.add_place(
        "stuck_bb".into(),
        PlaceRoleKind::Control(u0),
        1,
        Some(1),
        SourceAnchorId::NONE,
    );
    let _ = stuck;
    let sink_net = b_sink.build();
    let pn_sink = explore(&sink_net, &ExploreConfig::default(), &[]);
    let (unipn_sink, _) = verify_with_builtin_lpn(
        &sink_net,
        Some(&db),
        &UnipnExportOptions::lpn(),
        &QuerySpec::DeadlockFreedom,
        AnalysisConfig::default(),
    )
    .expect("verify control sink");
    assert_eq!(pn_sink.deadlock_states.len(), 1);
    assert_eq!(unipn_sink.verdict, BackendVerdict::Violated);
}

#[test]
fn reset_and_broadcast_on_same_place_align_exactly_with_unipn() {
    for reset_dst in [false, true] {
        let mut b = NetBuilder::new();
        let u0 = ExecUnitId(0);
        let p_ctrl = b.add_place("c".into(), PlaceRoleKind::FuncStart(u0), 1, Some(1), SourceAnchorId::NONE);
        let p_end = b.add_place("e".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);
        let p_src = b.add_place("src".into(), PlaceRoleKind::ResourcePool(pn_backend::ir::ResourceId(0)), 2, Some(4), SourceAnchorId::NONE);
        let p_dst = b.add_place("dst".into(), PlaceRoleKind::ResourcePool(pn_backend::ir::ResourceId(0)), 1, Some(4), SourceAnchorId::NONE);
        let t = b.add_transition("collide".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p_ctrl, t, 1);
        b.add_arc(if reset_dst { p_dst } else { p_src }, t, NetArcKind::Reset);
        b.add_arc(p_src, t, NetArcKind::BroadcastTo(p_dst));
        b.add_output(t, p_end, 1);

        let net = b.build();
        let pn_graph = explore(&net, &ExploreConfig::default(), &[]);
        let (res, converted) = verify_with_builtin_lpn(
            &net,
            None,
            &UnipnExportOptions::lpn(),
            &QuerySpec::DeadlockFreedom,
            AnalysisConfig::default(),
        )
        .expect("convert aligned reset+broadcast net");

        assert!(converted.model.degradations.is_exact());
        assert_eq!(res.verdict, BackendVerdict::Satisfied);

        let unipn_graph = converted.model.explore_lpn(&AnalysisConfig::default());
        assert_eq!(unipn_graph.state_count(), pn_graph.state_count());
        assert_eq!(pn_graph.state_count(), 2);

        // Compare exact post-marking token counts between pn-engine and UniPN.
        let mut pn_post = vec![0u16; net.num_places()];
        pn_graph.states[1].unpack_into(&pn_graph.layout, &mut pn_post);
        let unipn_post = &unipn_graph.states[1];
        for p in net.places() {
            let expected = unipn_post.tokens(converted.place_map[p.id.index()]);
            assert_eq!(
                usize::from(pn_post[p.id.index()]),
                expected,
                "post-marking mismatch on place {} (reset_dst={reset_dst})",
                p.name
            );
        }
        // reset_src: src(2)->0, dst(1)+2=3; reset_dst: dst(1)->0, then +2=2.
        assert_eq!(pn_post[p_src.index()], 0);
        assert_eq!(pn_post[p_dst.index()], if reset_dst { 2 } else { 3 });
    }
}

#[test]
fn data_mode_lifts_lazy_predicates_and_shared_mem_rw_vars() {
    let mut db = DiagnosticDb::new();
    let f = db.intern("pred_fn");
    let u0 = db.add_exec_unit(ExecUnitKind::MainThread, "main".into(), f, SourceAnchorId::NONE);
    let r_shm = db.add_resource(
        "counter".into(),
        None,
        ResourceKind::SharedMemLoc { is_static_mut: true },
        SourceAnchorId::NONE,
        1,
        1,
    );
    let r_atom = db.add_resource(
        "flag".into(),
        None,
        ResourceKind::AtomicCell {
            default_ord: AtomicOrd::SeqCst,
        },
        SourceAnchorId::NONE,
        1,
        1,
    );

    let mut b = NetBuilder::new();
    let p0 = b.add_place("bb0".into(), PlaceRoleKind::FuncStart(u0), 1, Some(1), SourceAnchorId::NONE);
    let p1 = b.add_place("bb1".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
    let p_dead = b.add_place("bb_dead".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
    let p_end = b.add_place("bb_end".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);

    // Assign lazy predicate (func 0, pred 0) = 1 while writing shared memory.
    let t_assign = b.add_transition(
        "assign_p1".into(),
        Some(u0),
        SemanticAction::SharedMem(vec![SharedAccessEvent {
            res: r_shm,
            is_write: true,
            bb: 0,
            anchor: SourceAnchorId::NONE,
        }]),
        SourceAnchorId::NONE,
    );
    b.add_transition_tag(
        t_assign,
        CirTraceTag::PredAssign {
            func_id: 0,
            pred_id: 0,
            variant: Some(1),
        },
    );
    b.add_input(p0, t_assign, 1);
    b.add_output(t_assign, p1, 1);

    // Infeasible arm (guard pred == 0) leads to a stuck control place (spurious deadlock in LPN).
    let t_bad = b.add_transition("arm_0".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
    b.add_transition_tag(
        t_bad,
        CirTraceTag::PredGuard {
            func_id: 0,
            pred_id: 0,
            variant: 0,
        },
    );
    b.add_input(p1, t_bad, 1);
    b.add_output(t_bad, p_dead, 1);

    // Feasible arm (guard pred == 1) performs an atomic load and terminates cleanly.
    let t_ok = b.add_transition(
        "arm_1".into(),
        Some(u0),
        SemanticAction::AtomicLoad {
            unit: u0,
            res: r_atom,
            ord: AtomicOrd::Acquire,
        },
        SourceAnchorId::NONE,
    );
    b.add_transition_tag(
        t_ok,
        CirTraceTag::PredGuard {
            func_id: 0,
            pred_id: 0,
            variant: 1,
        },
    );
    b.add_input(p1, t_ok, 1);
    b.add_output(t_ok, p_end, 1);

    // Fused self-contradictory transition (assign 1 then guard 0) must never fire.
    let t_contra = b.add_transition("fused_contra".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
    b.add_transition_tag(
        t_contra,
        CirTraceTag::PredAssign {
            func_id: 0,
            pred_id: 1,
            variant: Some(1),
        },
    );
    b.add_transition_tag(
        t_contra,
        CirTraceTag::PredGuard {
            func_id: 0,
            pred_id: 1,
            variant: 0,
        },
    );
    b.add_input(p1, t_contra, 1);
    b.add_output(t_contra, p_dead, 1);

    let net = b.build();

    // Pure LPN mode ignores data guards and reports the spurious deadlock.
    let (lpn_res, lpn_conv) = verify_with_builtin_lpn(
        &net,
        Some(&db),
        &UnipnExportOptions::lpn(),
        &QuerySpec::DeadlockFreedom,
        AnalysisConfig::default(),
    )
    .expect("LPN verify");
    assert!(!lpn_conv.model.profiles.contains(ProfileFlag::Data));
    assert_eq!(lpn_res.verdict, BackendVerdict::Violated);

    // Data mode prunes both infeasible branches and proves deadlock-freedom cleanly!
    let (data_res, data_conv) = verify_with_builtin_data(
        &net,
        Some(&db),
        &UnipnExportOptions::data(),
        &QuerySpec::DeadlockFreedom,
        AnalysisConfig::default(),
        HigherOrderConfig::default(),
    )
    .expect("Data verify");
    assert!(data_conv.model.profiles.contains(ProfileFlag::Data));
    assert!(!data_conv.model.profiles.has_timing());
    assert!(!data_conv.model.profiles.contains(ProfileFlag::Color));
    assert!(!data_conv.model.profiles.has_parametric());
    assert_eq!(data_res.verdict, BackendVerdict::Satisfied);
    assert!(data_res.degradations.is_exact());

    // Check SharedMem & Atomic read/write variable annotations.
    let assign_data = data_conv.model.net.transitions[t_assign.index()]
        .data_spec()
        .expect("assign data spec");
    assert!(
        assign_data
            .writes_vars
            .iter()
            .any(|v| v.contains("counter")),
        "expected counter write var, got {:?}",
        assign_data.writes_vars
    );
    let ok_data = data_conv.model.net.transitions[t_ok.index()]
        .data_spec()
        .expect("atomic load data spec");
    assert!(
        ok_data.reads_vars.iter().any(|v| v.contains("flag")),
        "expected atomic flag read var, got {:?}",
        ok_data.reads_vars
    );
}

#[test]
fn all_four_export_codecs_and_manifest_roundtrip_cleanly() {
    let (net, db) = build_two_mutex_net(true);
    let opts = UnipnExportOptions::lpn();

    // Lossless JSON v2 round-trip.
    let json_art = export_compiled_net(&net, Some(&db), &opts, UnipnExportFormat::Json)
        .expect("JSON export");
    assert!(json_art.degradations.is_exact());
    assert!(json_art.content.contains(UNIPN_MODEL_SCHEMA));

    let (reimported, _re_id_map, import_deg) =
        JsonCodec.import(&json_art.content).expect("JSON import");
    assert!(import_deg.is_exact());
    let orig = compiled_net_to_unipn(&net, Some(&db), &opts).expect("orig convert");
    assert_eq!(reimported, orig.model);

    // PNML / Tina / LoLA exports succeed and explicitly record clamping capacity degradation.
    for fmt in [
        UnipnExportFormat::Pnml,
        UnipnExportFormat::Tina,
        UnipnExportFormat::Lola,
    ] {
        let art = export_compiled_net(&net, Some(&db), &opts, fmt).expect("codec export");
        assert!(!art.content.is_empty());
        assert_eq!(art.id_map.place_to_ext.len(), net.num_places());
        assert_eq!(art.id_map.transition_to_ext.len(), net.num_transitions());
        assert!(
            !art.degradations.is_exact(),
            "{fmt:?} must explicitly report Clamp capacity relaxation"
        );
    }

    // Disk export + versioned unipn-report/1 manifest.
    let tmp_dir = std::env::temp_dir().join(format!(
        "pn_unipn_test_{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&tmp_dir);
    let manifest = write_unipn_exports(
        &net,
        Some(&db),
        &opts,
        &[
            UnipnExportFormat::Json,
            UnipnExportFormat::Pnml,
            UnipnExportFormat::Tina,
            UnipnExportFormat::Lola,
        ],
        &tmp_dir,
        "demo",
    )
    .expect("write_unipn_exports");
    assert_eq!(manifest.exports.len(), 4);
    for entry in &manifest.exports {
        assert!(tmp_dir.join(&entry.file_name).is_file());
    }
    let manifest_raw =
        std::fs::read_to_string(tmp_dir.join("demo_manifest.json")).expect("read manifest");
    let env: UnipnReportEnvelope<pn_backend::unipn_bridge::UnipnExportManifest> =
        serde_json::from_str(&manifest_raw).expect("parse manifest envelope");
    assert_eq!(env.schema, UNIPN_REPORT_SCHEMA);
    assert_eq!(env.payload.exports.len(), 4);
    let _ = std::fs::remove_dir_all(&tmp_dir);
}

#[test]
fn compiled_cir_net_from_pn_model_bridges_to_unipn_cleanly() {
    let mut db = DiagnosticDb::new();
    let f_main = db.intern("demo::main");
    let f_worker = db.intern("demo::worker");
    let mtx_var = db.intern("mtx");
    let guard_ty = db.intern("std::sync::MutexGuard<i32>");

    let mut pts = PointsToIndex::default();
    let mut alloc = roaring::RoaringBitmap::new();
    alloc.insert(42);
    pts.insert_points_to(pn_backend::ir::AliasKey::new(0, 1), alloc.clone());
    pts.insert_points_to(pn_backend::ir::AliasKey::new(1, 1), alloc);

    let cir = CirProgram {
        crate_name: "cir_bridge_demo".into(),
        entry_func: Some(0),
        funcs: vec![
            CirFunc {
                id: 0,
                def_path: f_main,
                is_coroutine: false,
                is_entry: true,
                is_concurrent_root: true,
                locals: vec![CirLocal {
                    idx: 1,
                    field: None,
                    var_name: Some(mtx_var),
                    ty_str: guard_ty,
                    tag: Some(PrimitiveLocalTag::LockGuard {
                        kind: LockKind::StdMutex,
                        receiver: Some(pn_backend::ir::AliasKey::new(0, 1)),
                        field: None,
                    }),
                    anchor: SourceAnchorId::NONE,
                }],
                projected_guards: Vec::new(),
                coroutine_drops: Vec::new(),
                predicates: vec![CirPredicateDecl {
                    id: 0,
                    num_variants: 2,
                    initial_variant: Some(1),
                    lazy: true,
                }],
                blocks: vec![
                    CirBlock {
                        id: 0,
                        is_cleanup: false,
                        ops: vec![CirStmtOp::PredicateAssign {
                            pred_id: 0,
                            variant: Some(1),
                            anchor: SourceAnchorId::NONE,
                        }],
                        term: CirTerminator::Spawn {
                            kind: SpawnKind::OsThread,
                            callee_func: Some(1),
                            handle_local: Some(pn_backend::ir::AliasKey::new(0, 2)),
                            vec_root_local: None,
                            target: Some(1),
                            anchor: SourceAnchorId::NONE,
                        },
                        anchor: SourceAnchorId::NONE,
                    },
                    CirBlock {
                        id: 1,
                        is_cleanup: false,
                        ops: Vec::new(),
                        term: CirTerminator::Join {
                            kind: SpawnKind::OsThread,
                            handle_key: Some(pn_backend::ir::AliasKey::new(0, 2)),
                            matching_callees: vec![1],
                            ordered_fallback: false,
                            vec_root_local: None,
                            target: Some(2),
                            anchor: SourceAnchorId::NONE,
                        },
                        anchor: SourceAnchorId::NONE,
                    },
                    CirBlock {
                        id: 2,
                        is_cleanup: false,
                        ops: Vec::new(),
                        term: CirTerminator::Return {
                            is_poll_pending: false,
                            suspend_resume_bb: None,
                            anchor: SourceAnchorId::NONE,
                        },
                        anchor: SourceAnchorId::NONE,
                    },
                ],
            },
            CirFunc {
                id: 1,
                def_path: f_worker,
                is_coroutine: false,
                is_entry: false,
                is_concurrent_root: true,
                locals: vec![CirLocal {
                    idx: 1,
                    field: None,
                    var_name: Some(mtx_var),
                    ty_str: guard_ty,
                    tag: Some(PrimitiveLocalTag::LockGuard {
                        kind: LockKind::StdMutex,
                        receiver: Some(pn_backend::ir::AliasKey::new(1, 1)),
                        field: None,
                    }),
                    anchor: SourceAnchorId::NONE,
                }],
                projected_guards: Vec::new(),
                coroutine_drops: Vec::new(),
                predicates: Vec::new(),
                blocks: vec![
                    CirBlock {
                        id: 0,
                        is_cleanup: false,
                        ops: Vec::new(),
                        term: CirTerminator::LockAcquire {
                            kind: LockKind::StdMutex,
                            guard_key: pn_backend::ir::AliasKey::new(1, 1),
                            receiver_key: pn_backend::ir::AliasKey::new(1, 1),
                            target: Some(1),
                            unwind: None,
                            anchor: SourceAnchorId::NONE,
                        },
                        anchor: SourceAnchorId::NONE,
                    },
                    CirBlock {
                        id: 1,
                        is_cleanup: false,
                        ops: Vec::new(),
                        term: CirTerminator::LockRelease {
                            guard_key: pn_backend::ir::AliasKey::new(1, 1),
                            kind: LockKind::StdMutex,
                            target: Some(2),
                            is_cleanup: false,
                            anchor: SourceAnchorId::NONE,
                        },
                        anchor: SourceAnchorId::NONE,
                    },
                    CirBlock {
                        id: 2,
                        is_cleanup: false,
                        ops: Vec::new(),
                        term: CirTerminator::Return {
                            is_poll_pending: false,
                            suspend_resume_bb: None,
                            anchor: SourceAnchorId::NONE,
                        },
                        anchor: SourceAnchorId::NONE,
                    },
                ],
            },
        ],
        pts,
        embedded_specs: Vec::new(),
    };

    let registry = ModelRegistry::with_builtins();
    let net = compile_cir_to_net(&cir, &mut db, &registry, &LowerOptions::default());
    let opts = UnipnExportOptions::data().with_cir_initial_predicates(&cir);
    assert_eq!(opts.initial_predicate_variants, BTreeMap::from([((0, 0), 1)]));

    let (res, converted) = verify_with_builtin_data(
        &net,
        Some(&db),
        &opts,
        &QuerySpec::DeadlockFreedom,
        AnalysisConfig::default(),
        HigherOrderConfig::default(),
    )
    .expect("CIR -> CompiledNet -> UniPN Data verify");
    assert_eq!(res.verdict, BackendVerdict::Satisfied);
    assert!(converted.model.validate().is_ok());
}

#[test]
fn typed_generic_labels_and_pluggable_unipn_traits_unified_pipeline() {
    use pn_backend::check::{AtomPred, EvalContext, PnCtlChecker, PnLtlChecker};
    use pn_backend::engine::{CompiledNetSystem, PnEngineExplorer, PropertyPreservingReducer};
    use pn_backend::unipn_bridge::verify_typed_with_builtin_lpn;
    use unipn::{
        CtlChecker, CtlFormula as UnipnCtl, LtlChecker, LtlFormula as UnipnLtl, NodeLabel,
        PreservedSet, StateExplorer, StateGraph,
    };

    let (net, db) = build_two_mutex_net(true);

    // 1. Direct verification on strongly-typed `UniversalModel<PlaceLabel, TransLabel>`
    // without erasing labels!
    let (res, typed) = verify_typed_with_builtin_lpn(
        &net,
        Some(&db),
        &UnipnExportOptions::lpn(),
        &QuerySpec::DeadlockFreedom,
        AnalysisConfig::default(),
    )
    .expect("typed LPN verify");
    assert_eq!(res.verdict, BackendVerdict::Violated);
    assert_eq!(
        typed.model.net.places[0].label.role,
        net.places()[0].label.role
    );
    assert_eq!(
        typed.model.net.transitions[0].label.display_label(),
        "lock:mtx_a"
    );
    assert!(!typed.model.net.transitions[0].label.is_silent());

    // 2. Reduce `UniversalModel<PlaceLabel, TransLabel>` via UniPN's `NetReducer` trait,
    // reconstruct `CompiledNet`, explore via `StateExplorer` -> `CsrStateGraph` (`StateGraph`
    // + `BidirStateGraph`), and check CTL + LTL via `PnCtlChecker` + `PnLtlChecker`!
    let reduced = typed
        .model
        .reduce_with(&PropertyPreservingReducer, &PreservedSet::new());
    let reduced_net = CompiledNet::from_typed_unipn_model(&reduced.model);
    let sys = CompiledNetSystem::new(&reduced_net);
    let explorer = PnEngineExplorer::new(ExploreConfig::default(), Vec::new());
    let graph = explorer.explore(&sys, sys.initial_state()).unwrap();
    assert!(StateGraph::state_count(&graph) > 0);

    let eval = EvalContext::new(&reduced_net, &db, &graph);
    let ag_no_dl = UnipnCtl::Ag {
        arg: Box::new(UnipnCtl::Not {
            arg: Box::new(UnipnCtl::Atom {
                atom: AtomPred::Deadlocked,
            }),
        }),
    };
    let ctl_res = PnCtlChecker
        .check_ctl(&graph, &ag_no_dl, &[], &eval)
        .expect("PnCtlChecker");
    assert!(!ctl_res.satisfied);
    assert!(ctl_res.trace.is_some());

    let g_no_dl = UnipnLtl::Always {
        arg: Box::new(UnipnLtl::Not {
            arg: Box::new(UnipnLtl::Atom {
                atom: AtomPred::Deadlocked,
            }),
        }),
    };
    let ltl_res = PnLtlChecker
        .check_ltl(&graph, &g_no_dl, &[], &eval)
        .expect("PnLtlChecker");
    assert!(!ltl_res.satisfied);
    assert!(ltl_res.trace.is_some());

    // 3. Erase generic labels -> external codec JSON round-trip preserves exact topology.
    let erased = reduced.model.erase_labels();
    let (artifact, _, _) = JsonCodec
        .export(&erased)
        .expect("export erased reduced model to JSON");
    assert!(artifact.contains(UNIPN_MODEL_SCHEMA));
}

#[test]
fn typed_json_export_labeled_codecs_verify_typed_data_and_execution_mode() {
    use pn_backend::ir::{PlaceLabel, TransLabel};
    use pn_backend::unipn_bridge::{
        compiled_net_to_typed_unipn, export_typed_json, export_typed_model_format,
        verify_typed_with_builtin_data,
    };
    use unipn::ExecutionMode;

    // 1. Typed JSON round-trip preserves full PlaceLabel and TransLabel metadata.
    let (dl_net, dl_db) = build_two_mutex_net(true);
    let typed_lpn = compiled_net_to_typed_unipn(&dl_net, Some(&dl_db), &UnipnExportOptions::lpn())
        .expect("compiled_net_to_typed_unipn");
    assert_eq!(
        typed_lpn.model.recommended_execution_mode(),
        ExecutionMode::DiscreteLpn
    );

    let json_art = export_typed_json(&typed_lpn.model).expect("export_typed_json");
    assert!(json_art.content.contains(UNIPN_MODEL_SCHEMA));
    let (decoded, _, deg) = JsonCodec
        .import_typed::<PlaceLabel, TransLabel, (), (), ()>(&json_art.content)
        .expect("import_typed");
    assert!(deg.is_empty());
    assert_eq!(decoded.net.places.len(), dl_net.num_places());
    assert_eq!(decoded.net.places[0].label.role, dl_net.places()[0].label.role);
    assert_eq!(
        decoded.net.transitions[0].label.action,
        dl_net.transitions()[0].label.action
    );
    assert_eq!(
        decoded.net.transitions[0].label.cir_trace_tags,
        dl_net.transitions()[0].label.cir_trace_tags
    );

    // 2. ExternalCodec::export_labeled works across all four formats.
    for fmt in [
        UnipnExportFormat::Json,
        UnipnExportFormat::Pnml,
        UnipnExportFormat::Tina,
        UnipnExportFormat::Lola,
    ] {
        let art = export_typed_model_format(&typed_lpn.model, fmt)
            .expect("export_typed_model_format");
        assert!(!art.content.is_empty(), "empty export for {fmt:?}");
    }

    // 3. `verify_typed_with_builtin_data` verifies a predicate-guarded Data net
    // directly on `TypedUnipnModel` without label erasure.
    let mut db = DiagnosticDb::new();
    let f = db.intern("typed_pred_fn");
    let u0 = db.add_exec_unit(ExecUnitKind::MainThread, "main".into(), f, SourceAnchorId::NONE);
    let mut b = NetBuilder::new();
    let p0 = b.add_place("bb0".into(), PlaceRoleKind::FuncStart(u0), 1, Some(1), SourceAnchorId::NONE);
    let p1 = b.add_place("bb1".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
    let p_dead = b.add_place("bb_dead".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
    let p_end = b.add_place("bb_end".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);
    let t_assign = b.add_transition("assign_1".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
    b.add_transition_tag(
        t_assign,
        CirTraceTag::PredAssign {
            func_id: 0,
            pred_id: 0,
            variant: Some(1),
        },
    );
    b.add_input(p0, t_assign, 1);
    b.add_output(t_assign, p1, 1);
    let t_bad = b.add_transition("arm_0".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
    b.add_transition_tag(
        t_bad,
        CirTraceTag::PredGuard {
            func_id: 0,
            pred_id: 0,
            variant: 0,
        },
    );
    b.add_input(p1, t_bad, 1);
    b.add_output(t_bad, p_dead, 1);
    let t_ok = b.add_transition("arm_1".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
    b.add_transition_tag(
        t_ok,
        CirTraceTag::PredGuard {
            func_id: 0,
            pred_id: 0,
            variant: 1,
        },
    );
    b.add_input(p1, t_ok, 1);
    b.add_output(t_ok, p_end, 1);
    let pred_net = b.build();

    let (data_res, typed_data) = verify_typed_with_builtin_data(
        &pred_net,
        Some(&db),
        &UnipnExportOptions::data(),
        &QuerySpec::DeadlockFreedom,
        AnalysisConfig::default(),
        HigherOrderConfig::default(),
    )
    .expect("verify_typed_with_builtin_data");
    assert_eq!(
        typed_data.model.recommended_execution_mode(),
        ExecutionMode::HigherOrder
    );
    assert_eq!(data_res.verdict, BackendVerdict::Satisfied);
    assert_eq!(
        typed_data.model.net.transitions[0]
            .label
            .cir_trace_tags
            .len(),
        1
    );
}

#[test]
fn v05_schema_generics_deadlock_outside_dyn_backend_and_direct_traits() {
    use pn_backend::check::SiphonTrapProver;
    use pn_backend::engine::PropertyPreservingReducer;
    use pn_backend::unipn_bridge::{compiled_net_to_unipn, deadlock_freedom_query};
    use unipn::{
        BuiltinLpnBackend, NetStructuralProver, PnBackend, PreservedSet, StructuralProperty,
        StructuralVerdict,
    };

    // 1. `QuerySpec::DeadlockFreedomOutside` through `&dyn PnBackend` distinguishes
    //    deadlock-free AB-AB (terminating in `FuncEnd`) from AB-BA deadlock.
    for deadlock in [true, false] {
        let (net, db) = build_two_mutex_net(deadlock);
        let converted = compiled_net_to_unipn(&net, Some(&db), &UnipnExportOptions::lpn())
            .expect("convert net");
        let query = deadlock_freedom_query(&net);
        let backend_impl = BuiltinLpnBackend::new(AnalysisConfig::default());
        let backend: &dyn PnBackend = &backend_impl;
        let res = backend.verify(&converted.model, &query);
        assert_eq!(
            res.verdict,
            if deadlock {
                BackendVerdict::Violated
            } else {
                BackendVerdict::Satisfied
            }
        );
    }

    // 2. Direct schema-generic `Net::reduce_with` on `ConcBugNet` without lifting.
    let mut b = NetBuilder::new();
    let u0 = ExecUnitId(0);
    let p0 = b.add_place("p0".into(), PlaceRoleKind::FuncStart(u0), 1, Some(1), SourceAnchorId::NONE);
    let p1 = b.add_place("p1".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
    let p2 = b.add_place("p2".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
    let p3 = b.add_place("p3".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);
    b.entry_start = Some(p0);
    b.entry_end = Some(p3);
    let t0 = b.add_transition("t0".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
    let t1 = b.add_transition("t1".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
    let t2 = b.add_transition("t2".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
    b.add_input(p0, t0, 1);
    b.add_output(t0, p1, 1);
    b.add_input(p1, t1, 1);
    b.add_output(t1, p2, 1);
    b.add_input(p2, t2, 1);
    b.add_output(t2, p3, 1);
    let chain = b.build();

    let red = chain
        .net
        .reduce_with(&chain.initial, &PropertyPreservingReducer, &PreservedSet::new());
    assert!(red.removed_places >= 1);

    // 3. Direct schema-generic `NetStructuralProver<ConcBugSchema>` via `SiphonTrapProver::prove_net`.
    let prover = SiphonTrapProver;
    assert!(matches!(
        prover.prove_net(&chain.net, &chain.initial, &StructuralProperty::DeadlockFreedom),
        StructuralVerdict::Proven { .. }
    ));
}
