//! Extensible concurrency-primitive modeling plugins and O(N) alias unification.

pub mod alias_unifier;
pub mod atomics;
pub mod channels;
pub mod condvar_sync;
pub mod plugin;
pub mod shared_mem;
pub mod summary;
pub mod sync_locks;
pub mod tasks;
pub mod tokio_async;

pub use plugin::{
    ChannelPlaces, DEFAULT_CHANNEL_CAPACITY, DEFAULT_RWLOCK_CAPACITY, LowerOptions, LoweringCtx,
    ModelRegistry, PrimitiveModel, ResourceTable, compile_cir_to_net,
};
pub use summary::{FuncSummary, FuncSummaryTable, InlineNode, InlineTerm, SummaryStep};

#[cfg(test)]
mod tests {
    use super::*;
use crate::ir::{
    AliasKey, CirBlock, CirFunc, CirLocal, CirProgram, CirSelectBranch, CirTerminator,
    DiagnosticDb, LockKind, NetArcKind, PointsToIndex, PrimitiveLocalTag, SourceAnchorId,
    SpawnKind,
};
    use roaring::RoaringBitmap;

    #[test]
    fn alias_unifier_groups_shared_allocs_in_linear_pass() {
        let mut pts = PointsToIndex::default();
        let mut bm = RoaringBitmap::new();
        bm.insert(7);
        let k0 = AliasKey::new(0, 1);
        let k1 = AliasKey::new(1, 2);
        let k2 = AliasKey::new(2, 3);
        pts.insert_points_to(k0, bm.clone());
        pts.insert_points_to(k1, bm);
        let mut bm2 = RoaringBitmap::new();
        bm2.insert(99);
        pts.insert_points_to(k2, bm2);

        let plan = alias_unifier::resolve_alloc_resources(&[k0, k1, k2], &pts, true);
        assert_eq!(plan.resources.len(), 2);
        assert_eq!(plan.resources[0].members, vec![0, 1]);
        assert_eq!(plan.resources[1].members, vec![2]);
        assert_eq!(plan.candidate_resources, vec![vec![0], vec![0], vec![1]]);
    }

    #[test]
    fn alias_unifier_honors_conservative_on_empty_with_field_guard() {
        let pts = PointsToIndex::default();
        let f0 = AliasKey::with_field(0, 1, Some(0));
        let f1_same_field = AliasKey::with_field(1, 2, Some(0));
        let f1_diff_field = AliasKey::with_field(1, 3, Some(1));

        let plan_cons = alias_unifier::resolve_alloc_resources(
            &[f0, f1_same_field, f1_diff_field],
            &pts,
            true,
        );
        assert_eq!(plan_cons.conservative_merges, 1);
        assert_eq!(plan_cons.resources.len(), 2);
        assert_eq!(plan_cons.resources[0].members, vec![0, 1]);
        assert_eq!(plan_cons.resources[1].members, vec![2]);

        let plan_strict = alias_unifier::resolve_alloc_resources(
            &[f0, f1_same_field, f1_diff_field],
            &pts,
            false,
        );
        assert_eq!(plan_strict.conservative_merges, 0);
        assert_eq!(plan_strict.resources.len(), 3);
    }

    #[test]
    fn alloc_resource_plan_never_collapses_bridge_chains_prunes_wrappers_and_keeps_per_alloc_summary()
    {
        // 1. Bridge chain across 300 keys (exceeding legacy 256-key cap in find_bridge_keys!)
        //    plus local-private wrapper Var allocs alongside shared Heap allocs.
        let mut pts = PointsToIndex::default();
        let mut keys = Vec::new();
        for i in 0u32..160 {
            let k_direct = AliasKey::new(0, i * 2);
            let mut bm = RoaringBitmap::new();
            bm.insert(1000 + i); // shared Heap_i
            bm.insert(5000 + i * 2); // private wrapper Var for direct key
            pts.insert_points_to(k_direct, bm);
            keys.push(k_direct);

            let k_bridge = AliasKey::new(1, i * 2 + 1);
            let mut bm_b = RoaringBitmap::new();
            bm_b.insert(1000 + i);
            bm_b.insert(1000 + ((i + 1) % 160));
            bm_b.insert(5000 + i * 2 + 1); // private wrapper Var for bridge key
            pts.insert_points_to(k_bridge, bm_b);
            keys.push(k_bridge);
        }
        // Mark ONLY allocation 1000 as summary; allocation 1001..1159 stay singleton.
        pts.mark_summary_alloc(1000);

        let plan = alias_unifier::resolve_alloc_resources(&keys, &pts, true);
        assert_eq!(
            plan.resources.len(),
            160,
            "320 keys over 160 bridged allocations must yield exactly 160 canonical resources"
        );
        let summary_count = plan.resources.iter().filter(|r| r.is_summary).count();
        assert_eq!(
            summary_count, 1,
            "summary flag must stay scoped to alloc 1000 without polluting bridged neighbors"
        );
        for i in 0..160 {
            assert_eq!(plan.candidate_resources[i * 2].len(), 1);
            assert_eq!(plan.candidate_resources[i * 2 + 1].len(), 2);
        }

        // 2. InvertedAliasLookup returns ALL mapped resources for a bridge key without
        //    polluting unrelated allocations.
        let mut lookup = alias_unifier::InvertedAliasLookup::default();
        for (ri, r) in plan.resources.iter().enumerate() {
            let member_keys: Vec<AliasKey> = r.members.iter().map(|&idx| keys[idx]).collect();
            lookup.insert_resource(&r.alloc_ids, &member_keys, ri, &pts);
        }
        assert_eq!(lookup.find_matches(&keys[0], &pts).len(), 1);
        assert_eq!(lookup.find_matches(&keys[1], &pts).len(), 2);

        // 3. Multi-deref function-local Arc wrapper Var (`owners = {a0, a1, a2}`)
        //    is strictly subsumed by shared cross-thread Heap (`owners = {main, a0, a1, a2, b0}`)
        //    and must collapse to a SINGLE canonical resource rather than spawning phantom clones.
        let mut pts_arc = PointsToIndex::default();
        let k_main = AliasKey::new(0, 1);
        let k_a0 = AliasKey::new(1, 1);
        let k_a1 = AliasKey::new(1, 2);
        let k_a2 = AliasKey::new(1, 3);
        let k_b0 = AliasKey::new(2, 1);
        let h_arc = 10u32;
        let v_a0 = 20u32;
        for &(k, allocs) in &[
            (k_main, &[11u32, h_arc][..]),
            (k_a0, &[v_a0, h_arc][..]),
            (k_a1, &[21u32, v_a0, h_arc][..]),
            (k_a2, &[22u32, v_a0, h_arc][..]),
            (k_b0, &[30u32, h_arc][..]),
        ] {
            let mut bm = RoaringBitmap::new();
            for &a in allocs {
                bm.insert(a);
            }
            pts_arc.insert_points_to(k, bm);
        }
        let plan_arc = alias_unifier::resolve_alloc_resources(
            &[k_main, k_a0, k_a1, k_a2, k_b0],
            &pts_arc,
            true,
        );
        assert_eq!(
            plan_arc.resources.len(),
            1,
            "function-local multi-deref Arc Var wrapper must be strictly subsumed by shared Heap"
        );
        assert_eq!(plan_arc.resources[0].alloc_ids, vec![h_arc]);
        assert_eq!(plan_arc.resources[0].members, vec![0, 1, 2, 3, 4]);
    }

    #[test]
    fn compiles_ab_ba_cir_to_compiled_net_with_two_mutexes() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let f_t1 = db.intern("task1");
        let ty_guard = db.intern("MutexGuard");
        let v_a = db.intern("mtx_a");
        let v_b = db.intern("mtx_b");

        let mut pts = PointsToIndex::default();
        let mut bm_a = RoaringBitmap::new();
        bm_a.insert(1);
        let mut bm_b = RoaringBitmap::new();
        bm_b.insert(2);

        let r_main_a = AliasKey::new(0, 1);
        let r_main_b = AliasKey::new(0, 2);
        let r_t1_a = AliasKey::new(1, 1);
        let r_t1_b = AliasKey::new(1, 2);
        pts.insert_points_to(r_main_a, bm_a.clone());
        pts.insert_points_to(r_t1_a, bm_a);
        pts.insert_points_to(r_main_b, bm_b.clone());
        pts.insert_points_to(r_t1_b, bm_b);

        let prog = CirProgram {
            crate_name: "demo".into(),
            entry_func: Some(0),
            pts,
            embedded_specs: Vec::new(),
            funcs: vec![
                CirFunc {
                    id: 0,
                    def_path: f_main,
                    is_coroutine: false,
                    is_entry: true,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: vec![
                        CirLocal {
                            idx: 3,
                            field: None,
                            var_name: Some(v_a),
                            ty_str: ty_guard,
                            tag: Some(PrimitiveLocalTag::LockGuard {
                                kind: LockKind::StdMutex,
                                receiver: Some(r_main_a),
                                field: None,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                        CirLocal {
                            idx: 4,
                            field: None,
                            var_name: Some(v_b),
                            ty_str: ty_guard,
                            tag: Some(PrimitiveLocalTag::LockGuard {
                                kind: LockKind::StdMutex,
                                receiver: Some(r_main_b),
                                field: None,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                    ],
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Spawn {
                                kind: SpawnKind::OsThread,
                                callee_func: Some(1),
                                handle_local: Some(AliasKey::new(0, 5)),
                                vec_root_local: None,
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::StdMutex,
                                guard_key: AliasKey::new(0, 3),
                                receiver_key: r_main_a,
                                target: Some(2),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::StdMutex,
                                guard_key: AliasKey::new(0, 4),
                                receiver_key: r_main_b,
                                target: Some(3),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 3,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 1,
                    def_path: f_t1,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: vec![
                        CirLocal {
                            idx: 3,
                            field: None,
                            var_name: Some(v_b),
                            ty_str: ty_guard,
                            tag: Some(PrimitiveLocalTag::LockGuard {
                                kind: LockKind::StdMutex,
                                receiver: Some(r_t1_b),
                                field: None,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                        CirLocal {
                            idx: 4,
                            field: None,
                            var_name: Some(v_a),
                            ty_str: ty_guard,
                            tag: Some(PrimitiveLocalTag::LockGuard {
                                kind: LockKind::StdMutex,
                                receiver: Some(r_t1_a),
                                field: None,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                    ],
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::StdMutex,
                                guard_key: AliasKey::new(1, 3),
                                receiver_key: r_t1_b,
                                target: Some(1),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::StdMutex,
                                guard_key: AliasKey::new(1, 4),
                                receiver_key: r_t1_a,
                                target: Some(2),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
            ],
        };

        let net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        assert_eq!(db.resources().len(), 2);
        assert!(net.num_places() >= 10);
        assert!(net.num_transitions() >= 10);
    }

    fn simulate_net_reachable(net: &crate::ir::CompiledNet, max_states: usize) -> (usize, bool) {
        let (states, found_deadlock, _) = simulate_net_reachable_full(net, max_states);
        (states, found_deadlock)
    }

    fn simulate_net_reachable_full(
        net: &crate::ir::CompiledNet,
        max_states: usize,
    ) -> (usize, bool, bool) {
        let issues = crate::ir::validate_net(net, None);
        assert!(
            issues.is_empty(),
            "CompiledNet failed structural validation: {issues:?}"
        );
        let cfg = crate::engine::ExploreConfig {
            state_limit: Some(max_states),
            ..Default::default()
        };
        let graph = crate::engine::explore(net, &cfg, &[]);
        let found_deadlock = !graph.deadlock_states.is_empty();
        let mut buf = vec![0u16; net.num_places()];
        let any_all_finished = graph.states.iter().any(|m| {
            m.unpack_into(&graph.layout, &mut buf);
            net.all_units_finished(&buf)
        });
        (graph.state_count(), found_deadlock, any_all_finished)
    }

    #[test]
    fn select_mid_suspend_cancellation_releases_held_mutex() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let f_b0 = db.intern("branch0");
        let f_b1 = db.intern("branch1");
        let ty_guard = db.intern("TokioLockGuard");
        let ty_notify = db.intern("TokioNotify");

        let mut pts = PointsToIndex::default();
        let mut bm_mtx = RoaringBitmap::new();
        bm_mtx.insert(10);
        let mut bm_notify = RoaringBitmap::new();
        bm_notify.insert(20);

        let r_main = AliasKey::new(0, 1);
        let r_b0 = AliasKey::new(1, 1);
        let n_main = AliasKey::new(0, 2);
        let n_b0 = AliasKey::new(1, 2);
        pts.insert_points_to(r_main, bm_mtx.clone());
        pts.insert_points_to(r_b0, bm_mtx);
        pts.insert_points_to(n_main, bm_notify.clone());
        pts.insert_points_to(n_b0, bm_notify);

        let prog = CirProgram {
            crate_name: "select_cancel_demo".into(),
            entry_func: Some(0),
            pts,
            embedded_specs: Vec::new(),
            funcs: vec![
                // 0: main runs select!(b0, b1), then acquires the same tokio Mutex afterwards.
                CirFunc {
                    id: 0,
                    def_path: f_main,
                    is_coroutine: true,
                    is_entry: true,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: vec![
                        CirLocal {
                            idx: 2,
                            field: None,
                            var_name: Some(db.intern("n")),
                            ty_str: ty_notify,
                            tag: Some(PrimitiveLocalTag::TokioNotify),
                            anchor: SourceAnchorId::NONE,
                        },
                        CirLocal {
                            idx: 3,
                            field: None,
                            var_name: Some(db.intern("g_after")),
                            ty_str: ty_guard,
                            tag: Some(PrimitiveLocalTag::LockGuard {
                                kind: LockKind::TokioMutex,
                                receiver: Some(r_main),
                                field: None,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                    ],
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::AsyncCombinator {
                                is_select: true,
                                branch_funcs: vec![1, 2],
                                branches: vec![
                                    CirSelectBranch::Coroutine(1),
                                    CirSelectBranch::Coroutine(2),
                                ],
                                degraded: false,
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::TokioMutex,
                                guard_key: AliasKey::new(0, 3),
                                receiver_key: r_main,
                                target: Some(2),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockRelease {
                                guard_key: AliasKey::new(0, 3),
                                kind: LockKind::TokioMutex,
                                target: Some(3),
                                is_cleanup: false,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 3,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                // 1: branch0 locks m, then parks forever on notify.notified().await!
                CirFunc {
                    id: 1,
                    def_path: f_b0,
                    is_coroutine: true,
                    is_entry: false,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: vec![
                        CirLocal {
                            idx: 2,
                            field: None,
                            var_name: Some(db.intern("n")),
                            ty_str: ty_notify,
                            tag: Some(PrimitiveLocalTag::TokioNotify),
                            anchor: SourceAnchorId::NONE,
                        },
                        CirLocal {
                            idx: 3,
                            field: None,
                            var_name: Some(db.intern("g_b0")),
                            ty_str: ty_guard,
                            tag: Some(PrimitiveLocalTag::LockGuard {
                                kind: LockKind::TokioMutex,
                                receiver: Some(r_b0),
                                field: None,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                    ],
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::TokioMutex,
                                guard_key: AliasKey::new(1, 3),
                                receiver_key: r_b0,
                                target: Some(1),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::TokioNotifyWait {
                                notify_key: n_b0,
                                target: Some(2),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockRelease {
                                guard_key: AliasKey::new(1, 3),
                                kind: LockKind::TokioMutex,
                                target: Some(3),
                                is_cleanup: false,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 3,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                // 2: branch1 completes immediately, winning select! and cancelling branch0.
                CirFunc {
                    id: 2,
                    def_path: f_b1,
                    is_coroutine: true,
                    is_entry: false,
                    is_concurrent_root: false,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: Vec::new(),
                    blocks: vec![CirBlock {
                        id: 0,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Return {
                            is_poll_pending: false,
                            suspend_resume_bb: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    }],
                },
            ],
        };

        let net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        let (_states, has_deadlock) = simulate_net_reachable(&net, 10_000);
        assert!(
            !has_deadlock,
            "mid-suspend select! cancellation must release held mutex and unpark waiter"
        );
    }

    #[test]
    fn select_concurrent_branches_ab_ba_detects_deadlock() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let f_b0 = db.intern("branch0");
        let f_b1 = db.intern("branch1");
        let ty_guard = db.intern("TokioLockGuard");

        let mut pts = PointsToIndex::default();
        let mut bm_a = RoaringBitmap::new();
        bm_a.insert(1);
        let mut bm_b = RoaringBitmap::new();
        bm_b.insert(2);

        let r0_a = AliasKey::new(1, 1);
        let r0_b = AliasKey::new(1, 2);
        let r1_a = AliasKey::new(2, 1);
        let r1_b = AliasKey::new(2, 2);
        pts.insert_points_to(r0_a, bm_a.clone());
        pts.insert_points_to(r1_a, bm_a);
        pts.insert_points_to(r0_b, bm_b.clone());
        pts.insert_points_to(r1_b, bm_b);

        let prog = CirProgram {
            crate_name: "select_ab_ba".into(),
            entry_func: Some(0),
            pts,
            embedded_specs: Vec::new(),
            funcs: vec![
                CirFunc {
                    id: 0,
                    def_path: f_main,
                    is_coroutine: true,
                    is_entry: true,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: Vec::new(),
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::AsyncCombinator {
                                is_select: true,
                                branch_funcs: vec![1, 2],
                                branches: vec![
                                    CirSelectBranch::Coroutine(1),
                                    CirSelectBranch::Coroutine(2),
                                ],
                                degraded: false,
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 1,
                    def_path: f_b0,
                    is_coroutine: true,
                    is_entry: false,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: vec![
                        CirLocal {
                            idx: 3,
                            field: None,
                            var_name: None,
                            ty_str: ty_guard,
                            tag: Some(PrimitiveLocalTag::LockGuard {
                                kind: LockKind::TokioMutex,
                                receiver: Some(r0_a),
                                field: None,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                        CirLocal {
                            idx: 4,
                            field: None,
                            var_name: None,
                            ty_str: ty_guard,
                            tag: Some(PrimitiveLocalTag::LockGuard {
                                kind: LockKind::TokioMutex,
                                receiver: Some(r0_b),
                                field: None,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                    ],
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::TokioMutex,
                                guard_key: AliasKey::new(1, 3),
                                receiver_key: r0_a,
                                target: Some(1),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::TokioMutex,
                                guard_key: AliasKey::new(1, 4),
                                receiver_key: r0_b,
                                target: Some(2),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 2,
                    def_path: f_b1,
                    is_coroutine: true,
                    is_entry: false,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: vec![
                        CirLocal {
                            idx: 3,
                            field: None,
                            var_name: None,
                            ty_str: ty_guard,
                            tag: Some(PrimitiveLocalTag::LockGuard {
                                kind: LockKind::TokioMutex,
                                receiver: Some(r1_b),
                                field: None,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                        CirLocal {
                            idx: 4,
                            field: None,
                            var_name: None,
                            ty_str: ty_guard,
                            tag: Some(PrimitiveLocalTag::LockGuard {
                                kind: LockKind::TokioMutex,
                                receiver: Some(r1_a),
                                field: None,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                    ],
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::TokioMutex,
                                guard_key: AliasKey::new(2, 3),
                                receiver_key: r1_b,
                                target: Some(1),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::TokioMutex,
                                guard_key: AliasKey::new(2, 4),
                                receiver_key: r1_a,
                                target: Some(2),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
            ],
        };

        let net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        let (_states, has_deadlock) = simulate_net_reachable(&net, 10_000);
        assert!(has_deadlock, "AB-BA select! branches must still detect deadlock");
    }

    #[test]
    fn timer_ordering_prevents_disjoint_sleep_ab_ba_deadlock() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let f_t1 = db.intern("fast_task");
        let f_t2 = db.intern("slow_task");
        let ty_guard = db.intern("TokioLockGuard");

        let mut pts = PointsToIndex::default();
        let mut bm1 = RoaringBitmap::new();
        bm1.insert(1);
        let mut bm2 = RoaringBitmap::new();
        bm2.insert(2);

        let r1_a = AliasKey::new(1, 1);
        let r2_a = AliasKey::new(1, 2);
        let r1_b = AliasKey::new(2, 1);
        let r2_b = AliasKey::new(2, 2);
        pts.insert_points_to(r1_a, bm1.clone());
        pts.insert_points_to(r1_b, bm1);
        pts.insert_points_to(r2_a, bm2.clone());
        pts.insert_points_to(r2_b, bm2);

        let prog = CirProgram {
            crate_name: "timer_ok_demo".into(),
            entry_func: Some(0),
            pts,
            embedded_specs: Vec::new(),
            funcs: vec![
                CirFunc {
                    id: 0,
                    def_path: f_main,
                    is_coroutine: true,
                    is_entry: true,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: Vec::new(),
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Spawn {
                                kind: SpawnKind::TokioTask,
                                callee_func: Some(1),
                                handle_local: Some(AliasKey::new(0, 1)),
                                vec_root_local: None,
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Spawn {
                                kind: SpawnKind::TokioTask,
                                callee_func: Some(2),
                                handle_local: Some(AliasKey::new(0, 2)),
                                vec_root_local: None,
                                target: Some(2),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Join {
                                kind: SpawnKind::TokioTask,
                                handle_key: Some(AliasKey::new(0, 1)),
                                matching_callees: vec![1],
                                ordered_fallback: false,
                                vec_root_local: None,
                                target: Some(3),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 3,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Join {
                                kind: SpawnKind::TokioTask,
                                handle_key: Some(AliasKey::new(0, 2)),
                                matching_callees: vec![2],
                                ordered_fallback: false,
                                vec_root_local: None,
                                target: Some(4),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 4,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                // Task 1: sleep(10ms) -> lock(m1) -> lock(m2) -> unlock(m2) -> unlock(m1)
                CirFunc {
                    id: 1,
                    def_path: f_t1,
                    is_coroutine: true,
                    is_entry: false,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: vec![
                        CirLocal {
                            idx: 3,
                            field: None,
                            var_name: None,
                            ty_str: ty_guard,
                            tag: Some(PrimitiveLocalTag::LockGuard {
                                kind: LockKind::TokioMutex,
                                receiver: Some(r1_a),
                                field: None,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                        CirLocal {
                            idx: 4,
                            field: None,
                            var_name: None,
                            ty_str: ty_guard,
                            tag: Some(PrimitiveLocalTag::LockGuard {
                                kind: LockKind::TokioMutex,
                                receiver: Some(r2_a),
                                field: None,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                    ],
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::AsyncTimerWait {
                                duration_ns: Some(10_000_000),
                                is_periodic: false,
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::TokioMutex,
                                guard_key: AliasKey::new(1, 3),
                                receiver_key: r1_a,
                                target: Some(2),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::TokioMutex,
                                guard_key: AliasKey::new(1, 4),
                                receiver_key: r2_a,
                                target: Some(3),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 3,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockRelease {
                                guard_key: AliasKey::new(1, 4),
                                kind: LockKind::TokioMutex,
                                target: Some(4),
                                is_cleanup: false,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 4,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockRelease {
                                guard_key: AliasKey::new(1, 3),
                                kind: LockKind::TokioMutex,
                                target: Some(5),
                                is_cleanup: false,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 5,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                // Task 2: sleep(100ms) -> lock(m2) -> lock(m1) -> unlock(m1) -> unlock(m2)
                CirFunc {
                    id: 2,
                    def_path: f_t2,
                    is_coroutine: true,
                    is_entry: false,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: vec![
                        CirLocal {
                            idx: 3,
                            field: None,
                            var_name: None,
                            ty_str: ty_guard,
                            tag: Some(PrimitiveLocalTag::LockGuard {
                                kind: LockKind::TokioMutex,
                                receiver: Some(r2_b),
                                field: None,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                        CirLocal {
                            idx: 4,
                            field: None,
                            var_name: None,
                            ty_str: ty_guard,
                            tag: Some(PrimitiveLocalTag::LockGuard {
                                kind: LockKind::TokioMutex,
                                receiver: Some(r1_b),
                                field: None,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                    ],
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::AsyncTimerWait {
                                duration_ns: Some(100_000_000),
                                is_periodic: false,
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::TokioMutex,
                                guard_key: AliasKey::new(2, 3),
                                receiver_key: r2_b,
                                target: Some(2),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::TokioMutex,
                                guard_key: AliasKey::new(2, 4),
                                receiver_key: r1_b,
                                target: Some(3),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 3,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockRelease {
                                guard_key: AliasKey::new(2, 4),
                                kind: LockKind::TokioMutex,
                                target: Some(4),
                                is_cleanup: false,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 4,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockRelease {
                                guard_key: AliasKey::new(2, 3),
                                kind: LockKind::TokioMutex,
                                target: Some(5),
                                is_cleanup: false,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 5,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
            ],
        };

        let mut db_ordered = DiagnosticDb::new();
        let _ = db_ordered.intern("main");
        let _ = db_ordered.intern("fast_task");
        let _ = db_ordered.intern("slow_task");
        let _ = db_ordered.intern("TokioLockGuard");

        let net_default = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        let (_s1, dl_default) = simulate_net_reachable(&net_default, 20_000);
        assert!(
            dl_default,
            "without --timer-order, disjoint sleeps can still interleave into AB-BA deadlock"
        );

        let opts_ordered = LowerOptions {
            timer_ordering: true,
            ..LowerOptions::default()
        };
        let net_ordered = compile_cir_to_net(
            &prog,
            &mut db_ordered,
            &ModelRegistry::with_builtins(),
            &opts_ordered,
        );
        let (_s2, dl_ordered) = simulate_net_reachable(&net_ordered, 20_000);
        assert!(
            !dl_ordered,
            "with --timer-order, 10ms task completes before 100ms task wakes (0 deadlocks)"
        );
    }

    #[test]
    fn timer_ordering_preserves_interval_overlap_deadlock() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let f_t1 = db.intern("interval_task");
        let f_t2 = db.intern("sleep_task");
        let ty_guard = db.intern("TokioLockGuard");

        let mut pts = PointsToIndex::default();
        let mut bm1 = RoaringBitmap::new();
        bm1.insert(1);
        let mut bm2 = RoaringBitmap::new();
        bm2.insert(2);

        let r1_a = AliasKey::new(1, 1);
        let r2_a = AliasKey::new(1, 2);
        let r1_b = AliasKey::new(2, 1);
        let r2_b = AliasKey::new(2, 2);
        pts.insert_points_to(r1_a, bm1.clone());
        pts.insert_points_to(r1_b, bm1);
        pts.insert_points_to(r2_a, bm2.clone());
        pts.insert_points_to(r2_b, bm2);

        let prog = CirProgram {
            crate_name: "timer_interval_dl".into(),
            entry_func: Some(0),
            pts,
            embedded_specs: Vec::new(),
            funcs: vec![
                CirFunc {
                    id: 0,
                    def_path: f_main,
                    is_coroutine: true,
                    is_entry: true,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: Vec::new(),
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Spawn {
                                kind: SpawnKind::TokioTask,
                                callee_func: Some(1),
                                handle_local: Some(AliasKey::new(0, 1)),
                                vec_root_local: None,
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Spawn {
                                kind: SpawnKind::TokioTask,
                                callee_func: Some(2),
                                handle_local: Some(AliasKey::new(0, 2)),
                                vec_root_local: None,
                                target: Some(2),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Join {
                                kind: SpawnKind::TokioTask,
                                handle_key: Some(AliasKey::new(0, 1)),
                                matching_callees: vec![1],
                                ordered_fallback: false,
                                vec_root_local: None,
                                target: Some(3),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 3,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Join {
                                kind: SpawnKind::TokioTask,
                                handle_key: Some(AliasKey::new(0, 2)),
                                matching_callees: vec![2],
                                ordered_fallback: false,
                                vec_root_local: None,
                                target: Some(4),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 4,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                // Task 1: tick(0ms) -> lock(m1) -> tick(50ms) -> lock(m2)
                CirFunc {
                    id: 1,
                    def_path: f_t1,
                    is_coroutine: true,
                    is_entry: false,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: vec![
                        CirLocal {
                            idx: 3,
                            field: None,
                            var_name: None,
                            ty_str: ty_guard,
                            tag: Some(PrimitiveLocalTag::LockGuard {
                                kind: LockKind::TokioMutex,
                                receiver: Some(r1_a),
                                field: None,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                        CirLocal {
                            idx: 4,
                            field: None,
                            var_name: None,
                            ty_str: ty_guard,
                            tag: Some(PrimitiveLocalTag::LockGuard {
                                kind: LockKind::TokioMutex,
                                receiver: Some(r2_a),
                                field: None,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                    ],
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::AsyncTimerWait {
                                duration_ns: Some(0),
                                is_periodic: true,
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::TokioMutex,
                                guard_key: AliasKey::new(1, 3),
                                receiver_key: r1_a,
                                target: Some(2),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::AsyncTimerWait {
                                duration_ns: Some(50_000_000),
                                is_periodic: true,
                                target: Some(3),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 3,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::TokioMutex,
                                guard_key: AliasKey::new(1, 4),
                                receiver_key: r2_a,
                                target: Some(4),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 4,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                // Task 2: sleep(20ms) -> lock(m2) -> lock(m1)
                CirFunc {
                    id: 2,
                    def_path: f_t2,
                    is_coroutine: true,
                    is_entry: false,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: vec![
                        CirLocal {
                            idx: 3,
                            field: None,
                            var_name: None,
                            ty_str: ty_guard,
                            tag: Some(PrimitiveLocalTag::LockGuard {
                                kind: LockKind::TokioMutex,
                                receiver: Some(r2_b),
                                field: None,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                        CirLocal {
                            idx: 4,
                            field: None,
                            var_name: None,
                            ty_str: ty_guard,
                            tag: Some(PrimitiveLocalTag::LockGuard {
                                kind: LockKind::TokioMutex,
                                receiver: Some(r1_b),
                                field: None,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                    ],
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::AsyncTimerWait {
                                duration_ns: Some(20_000_000),
                                is_periodic: false,
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::TokioMutex,
                                guard_key: AliasKey::new(2, 3),
                                receiver_key: r2_b,
                                target: Some(2),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::TokioMutex,
                                guard_key: AliasKey::new(2, 4),
                                receiver_key: r1_b,
                                target: Some(3),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 3,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
            ],
        };

        let opts_ordered = LowerOptions {
            timer_ordering: true,
            ..LowerOptions::default()
        };
        let net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &opts_ordered,
        );
        let (_states, has_deadlock) = simulate_net_reachable(&net, 20_000);
        assert!(
            has_deadlock,
            "overlapping interval(50ms) and sleep(20ms) AB-BA deadlock must remain reachable under --timer-order"
        );
    }

    #[test]
    fn discriminant_predicate_prunes_infeasible_branch_without_unsoundness() {
        use crate::ir::{CirPredicateDecl, CirStmtOp};

        let run_case = |assign_variant: Option<u8>, bad_false_deadlock: bool| -> bool {
            let mut db = DiagnosticDb::new();
            let f_main = db.intern("main");
            let ty_guard = db.intern("std::sync::MutexGuard<i32>");
            let v_m = db.intern("m");
            let r_m = AliasKey::new(0, 1);

            let bb1_term = if bad_false_deadlock {
                // Variant 0 acquires `m` a second time right away -> deadlock on variant 0.
                CirTerminator::LockAcquire {
                    kind: LockKind::StdMutex,
                    guard_key: AliasKey::new(0, 2),
                    receiver_key: r_m,
                    target: Some(4),
                    unwind: None,
                    anchor: SourceAnchorId::NONE,
                }
            } else {
                CirTerminator::Goto { target: 2 }
            };

            let prog = CirProgram {
                crate_name: "predicate_flag_test".to_string(),
                entry_func: Some(0),
                pts: PointsToIndex::default(),
                embedded_specs: Vec::new(),
                funcs: vec![CirFunc {
                    id: 0,
                    def_path: f_main,
                    is_coroutine: false,
                    is_entry: true,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: vec![CirPredicateDecl {
                        id: 0,
                        num_variants: 2,
                        initial_variant: None,
                        lazy: false,
                    }],
                    locals: vec![
                        CirLocal {
                            idx: 2,
                            field: None,
                            var_name: Some(v_m),
                            ty_str: ty_guard,
                            tag: Some(PrimitiveLocalTag::LockGuard {
                                kind: LockKind::StdMutex,
                                receiver: Some(r_m),
                                field: None,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                        CirLocal {
                            idx: 3,
                            field: None,
                            var_name: Some(v_m),
                            ty_str: ty_guard,
                            tag: Some(PrimitiveLocalTag::LockGuard {
                                kind: LockKind::StdMutex,
                                receiver: Some(r_m),
                                field: None,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                    ],
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: vec![CirStmtOp::PredicateAssign {
                                pred_id: 0,
                                variant: assign_variant,
                                anchor: SourceAnchorId::NONE,
                            }],
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Switch {
                                targets: vec![1, 5],
                                is_coroutine_entry_dispatch: false,
                                predicate_guard: Some((0, vec![Some(1), Some(0)])),
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::StdMutex,
                                guard_key: AliasKey::new(0, 2),
                                receiver_key: r_m,
                                target: Some(2),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Switch {
                                targets: vec![3, 4],
                                is_coroutine_entry_dispatch: false,
                                predicate_guard: Some((0, vec![Some(1), Some(0)])),
                            },
                        },
                        CirBlock {
                            id: 3,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockRelease {
                                guard_key: AliasKey::new(0, 2),
                                kind: LockKind::StdMutex,
                                target: Some(4),
                                is_cleanup: false,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 4,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::StdMutex,
                                guard_key: AliasKey::new(0, 3),
                                receiver_key: r_m,
                                target: Some(6),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 5,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: bb1_term,
                        },
                        CirBlock {
                            id: 6,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                }],
            };

            let net = compile_cir_to_net(
                &prog,
                &mut db,
                &ModelRegistry::with_builtins(),
                &LowerOptions::default(),
            );
            let (_states, has_deadlock) = simulate_net_reachable(&net, 10_000);
            has_deadlock
        };

        assert!(
            !run_case(Some(1), false),
            "correlated `PredicateFlag == 1` must prune contradictory `1 -> 0` path and avoid false deadlock"
        );
        assert!(
            !run_case(Some(1), true),
            "deterministic `PredicateFlag == 1` safely prunes unreachable `0` arm"
        );
        assert!(
            run_case(None, true),
            "unknown `PredicateFlag` (`variant: None`) must explore both variants and preserve soundness"
        );
    }

    #[test]
    fn orphan_sender_clone_causes_receiver_shutdown_hang() {
        use crate::ir::{ChannelEndpoint, ChannelKind};

        let run_case = |drop_extra_sender: bool| -> bool {
            let mut db = DiagnosticDb::new();
            let f_main = db.intern("main_receiver");
            let f_worker = db.intern("worker_sender");
            let ty_tx = db.intern("tokio::sync::mpsc::Sender<i32>");
            let ty_rx = db.intern("tokio::sync::mpsc::Receiver<i32>");
            let pair_key = db.intern("orphan_sender_pair");
            let tx_key = AliasKey::new(0, 1);
            let rx_key = AliasKey::new(0, 2);
            let tx_w_key = AliasKey::new(1, 1);

            let prog = CirProgram {
                crate_name: "orphan_sender_test".to_string(),
                entry_func: Some(0),
                pts: PointsToIndex::default(),
                embedded_specs: Vec::new(),
                funcs: vec![
                    CirFunc {
                        id: 0,
                        def_path: f_main,
                        is_coroutine: false,
                        is_entry: true,
                        is_concurrent_root: true,
                        projected_guards: Vec::new(),
                        coroutine_drops: Vec::new(),
                        predicates: Vec::new(),
                        locals: vec![
                            CirLocal {
                                idx: 1,
                                field: None,
                                var_name: Some(db.intern("tx")),
                                ty_str: ty_tx,
                                tag: Some(PrimitiveLocalTag::ChannelEndpoint {
                                    channel_kind: ChannelKind::TokioMpsc { bound: Some(4) },
                                    endpoint: ChannelEndpoint::Sender,
                                    pair_key,
                                }),
                                anchor: SourceAnchorId::NONE,
                            },
                            CirLocal {
                                idx: 2,
                                field: None,
                                var_name: Some(db.intern("rx")),
                                ty_str: ty_rx,
                                tag: Some(PrimitiveLocalTag::ChannelEndpoint {
                                    channel_kind: ChannelKind::TokioMpsc { bound: Some(4) },
                                    endpoint: ChannelEndpoint::Receiver,
                                    pair_key,
                                }),
                                anchor: SourceAnchorId::NONE,
                            },
                        ],
                        blocks: vec![
                            CirBlock {
                                id: 0,
                                is_cleanup: false,
                                ops: Vec::new(),
                                anchor: SourceAnchorId::NONE,
                                term: CirTerminator::ChannelClone {
                                    chan_key: tx_key,
                                    pair_key: Some(pair_key),
                                    target: Some(1),
                                    anchor: SourceAnchorId::NONE,
                                },
                            },
                            CirBlock {
                                id: 1,
                                is_cleanup: false,
                                ops: Vec::new(),
                                anchor: SourceAnchorId::NONE,
                                term: CirTerminator::Spawn {
                                    kind: SpawnKind::TokioTask,
                                    callee_func: Some(1),
                                    handle_local: None,
                                    vec_root_local: None,
                                    target: Some(if drop_extra_sender { 2 } else { 3 }),
                                    anchor: SourceAnchorId::NONE,
                                },
                            },
                            CirBlock {
                                id: 2,
                                is_cleanup: false,
                                ops: Vec::new(),
                                anchor: SourceAnchorId::NONE,
                                term: CirTerminator::ChannelClose {
                                    chan_key: tx_key,
                                    pair_key: Some(pair_key),
                                    is_receiver: false,
                                    target: Some(3),
                                    anchor: SourceAnchorId::NONE,
                                },
                            },
                            CirBlock {
                                id: 3,
                                is_cleanup: false,
                                ops: Vec::new(),
                                anchor: SourceAnchorId::NONE,
                                term: CirTerminator::ChannelRecv {
                                    chan_key: rx_key,
                                    pair_key: Some(pair_key),
                                    target: Some(3),
                                    eof_target: Some(4),
                                    anchor: SourceAnchorId::NONE,
                                },
                            },
                            CirBlock {
                                id: 4,
                                is_cleanup: false,
                                ops: Vec::new(),
                                anchor: SourceAnchorId::NONE,
                                term: CirTerminator::Return {
                                    is_poll_pending: false,
                                    suspend_resume_bb: None,
                                    anchor: SourceAnchorId::NONE,
                                },
                            },
                        ],
                    },
                    CirFunc {
                        id: 1,
                        def_path: f_worker,
                        is_coroutine: true,
                        is_entry: false,
                        is_concurrent_root: true,
                        projected_guards: Vec::new(),
                        coroutine_drops: Vec::new(),
                        predicates: Vec::new(),
                        locals: vec![CirLocal {
                            idx: 1,
                            field: None,
                            var_name: Some(db.intern("tx_w")),
                            ty_str: ty_tx,
                            tag: Some(PrimitiveLocalTag::ChannelEndpoint {
                                channel_kind: ChannelKind::TokioMpsc { bound: Some(4) },
                                endpoint: ChannelEndpoint::Sender,
                                pair_key,
                            }),
                            anchor: SourceAnchorId::NONE,
                        }],
                        blocks: vec![
                            CirBlock {
                                id: 0,
                                is_cleanup: false,
                                ops: Vec::new(),
                                anchor: SourceAnchorId::NONE,
                                term: CirTerminator::ChannelSend {
                                    chan_key: tx_w_key,
                                    pair_key: Some(pair_key),
                                    target: Some(1),
                                    anchor: SourceAnchorId::NONE,
                                },
                            },
                            CirBlock {
                                id: 1,
                                is_cleanup: false,
                                ops: Vec::new(),
                                anchor: SourceAnchorId::NONE,
                                term: CirTerminator::ChannelClose {
                                    chan_key: tx_w_key,
                                    pair_key: Some(pair_key),
                                    is_receiver: false,
                                    target: Some(2),
                                    anchor: SourceAnchorId::NONE,
                                },
                            },
                            CirBlock {
                                id: 2,
                                is_cleanup: false,
                                ops: Vec::new(),
                                anchor: SourceAnchorId::NONE,
                                term: CirTerminator::Return {
                                    is_poll_pending: false,
                                    suspend_resume_bb: None,
                                    anchor: SourceAnchorId::NONE,
                                },
                            },
                        ],
                    },
                ],
            };

            let net = compile_cir_to_net(
                &prog,
                &mut db,
                &ModelRegistry::with_builtins(),
                &LowerOptions::default(),
            );
            let (_states, has_deadlock) = simulate_net_reachable(&net, 10_000);
            has_deadlock
        };

        assert!(
            run_case(false),
            "leaked live Sender clone must keep ChannelLiveSenders > 0 and hang receiver EOF"
        );
        assert!(
            !run_case(true),
            "dropping all Sender clones must drain ChannelLiveSenders to 0 and let receiver exit via EOF"
        );
    }

    #[test]
    fn rwlock_writer_preference_sandwich_deadlock() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let f_t1 = db.intern("reader_parent");
        let f_t2 = db.intern("writer_task");
        let f_t3 = db.intern("reader_child");
        let ty_guard = db.intern("RwLockGuard");

        let mut pts = PointsToIndex::default();
        let mut bm = RoaringBitmap::new();
        bm.insert(7);
        let r1 = AliasKey::new(1, 1);
        let r2 = AliasKey::new(2, 1);
        let r3 = AliasKey::new(3, 1);
        pts.insert_points_to(r1, bm.clone());
        pts.insert_points_to(r2, bm.clone());
        pts.insert_points_to(r3, bm);

        let prog = CirProgram {
            crate_name: "rwlock_sandwich".into(),
            entry_func: Some(0),
            pts,
            embedded_specs: Vec::new(),
            funcs: vec![
                CirFunc {
                    id: 0,
                    def_path: f_main,
                    is_coroutine: true,
                    is_entry: true,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: Vec::new(),
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Spawn {
                                kind: SpawnKind::TokioTask,
                                callee_func: Some(1),
                                handle_local: Some(AliasKey::new(0, 1)),
                                vec_root_local: None,
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Spawn {
                                kind: SpawnKind::TokioTask,
                                callee_func: Some(2),
                                handle_local: Some(AliasKey::new(0, 2)),
                                vec_root_local: None,
                                target: Some(2),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Join {
                                kind: SpawnKind::TokioTask,
                                handle_key: Some(AliasKey::new(0, 1)),
                                matching_callees: vec![1],
                                ordered_fallback: false,
                                vec_root_local: None,
                                target: Some(3),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 3,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Join {
                                kind: SpawnKind::TokioTask,
                                handle_key: Some(AliasKey::new(0, 2)),
                                matching_callees: vec![2],
                                ordered_fallback: false,
                                vec_root_local: None,
                                target: Some(4),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 4,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                // T1: holds RwLockRead, spawns & joins T3, then drops RwLockRead
                CirFunc {
                    id: 1,
                    def_path: f_t1,
                    is_coroutine: true,
                    is_entry: false,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: vec![CirLocal {
                        idx: 3,
                        field: None,
                        var_name: None,
                        ty_str: ty_guard,
                        tag: Some(PrimitiveLocalTag::LockGuard {
                            kind: LockKind::TokioRwLockRead,
                            receiver: Some(r1),
                            field: None,
                        }),
                        anchor: SourceAnchorId::NONE,
                    }],
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::TokioRwLockRead,
                                guard_key: AliasKey::new(1, 3),
                                receiver_key: r1,
                                target: Some(1),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Spawn {
                                kind: SpawnKind::TokioTask,
                                callee_func: Some(3),
                                handle_local: Some(AliasKey::new(1, 4)),
                                vec_root_local: None,
                                target: Some(2),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Join {
                                kind: SpawnKind::TokioTask,
                                handle_key: Some(AliasKey::new(1, 4)),
                                matching_callees: vec![3],
                                ordered_fallback: false,
                                vec_root_local: None,
                                target: Some(3),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 3,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockRelease {
                                guard_key: AliasKey::new(1, 3),
                                kind: LockKind::TokioRwLockRead,
                                target: Some(4),
                                is_cleanup: false,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 4,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                // T2: contends for RwLockWrite
                CirFunc {
                    id: 2,
                    def_path: f_t2,
                    is_coroutine: true,
                    is_entry: false,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: vec![CirLocal {
                        idx: 3,
                        field: None,
                        var_name: None,
                        ty_str: ty_guard,
                        tag: Some(PrimitiveLocalTag::LockGuard {
                            kind: LockKind::TokioRwLockWrite,
                            receiver: Some(r2),
                            field: None,
                        }),
                        anchor: SourceAnchorId::NONE,
                    }],
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::TokioRwLockWrite,
                                guard_key: AliasKey::new(2, 3),
                                receiver_key: r2,
                                target: Some(1),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockRelease {
                                guard_key: AliasKey::new(2, 3),
                                kind: LockKind::TokioRwLockWrite,
                                target: Some(2),
                                is_cleanup: false,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                // T3: child reader blocked behind waiting writer T2
                CirFunc {
                    id: 3,
                    def_path: f_t3,
                    is_coroutine: true,
                    is_entry: false,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: vec![CirLocal {
                        idx: 3,
                        field: None,
                        var_name: None,
                        ty_str: ty_guard,
                        tag: Some(PrimitiveLocalTag::LockGuard {
                            kind: LockKind::TokioRwLockRead,
                            receiver: Some(r3),
                            field: None,
                        }),
                        anchor: SourceAnchorId::NONE,
                    }],
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::TokioRwLockRead,
                                guard_key: AliasKey::new(3, 3),
                                receiver_key: r3,
                                target: Some(1),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockRelease {
                                guard_key: AliasKey::new(3, 3),
                                kind: LockKind::TokioRwLockRead,
                                target: Some(2),
                                is_cleanup: false,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
            ],
        };

        let net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        let (_states, has_deadlock) = simulate_net_reachable(&net, 20_000);
        assert!(
            has_deadlock,
            "write-preferring RwLock must detect Read -> WriterWaiting -> child Read sandwich deadlock"
        );
    }

    #[test]
    fn custom_drop_glue_lock_deadlock() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let f_drop = db.intern("DropLocker::drop");
        let ty_guard = db.intern("StdMutexGuard");

        let mut pts = PointsToIndex::default();
        let mut bm = RoaringBitmap::new();
        bm.insert(99);
        let r_main = AliasKey::new(0, 1);
        let r_drop = AliasKey::new(1, 1);
        pts.insert_points_to(r_main, bm.clone());
        pts.insert_points_to(r_drop, bm);

        let prog = CirProgram {
            crate_name: "custom_drop_glue".into(),
            entry_func: Some(0),
            pts,
            embedded_specs: Vec::new(),
            funcs: vec![
                CirFunc {
                    id: 0,
                    def_path: f_main,
                    is_coroutine: false,
                    is_entry: true,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: vec![CirLocal {
                        idx: 2,
                        field: None,
                        var_name: None,
                        ty_str: ty_guard,
                        tag: Some(PrimitiveLocalTag::LockGuard {
                            kind: LockKind::StdMutex,
                            receiver: Some(r_main),
                            field: None,
                        }),
                        anchor: SourceAnchorId::NONE,
                    }],
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::StdMutex,
                                guard_key: AliasKey::new(0, 2),
                                receiver_key: r_main,
                                target: Some(1),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::DropGlueCall {
                                callee_funcs: vec![1],
                                local: 3,
                                is_cleanup: false,
                                target: Some(2),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockRelease {
                                guard_key: AliasKey::new(0, 2),
                                kind: LockKind::StdMutex,
                                target: Some(3),
                                is_cleanup: false,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 3,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 1,
                    def_path: f_drop,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: vec![CirLocal {
                        idx: 2,
                        field: None,
                        var_name: None,
                        ty_str: ty_guard,
                        tag: Some(PrimitiveLocalTag::LockGuard {
                            kind: LockKind::StdMutex,
                            receiver: Some(r_drop),
                            field: None,
                        }),
                        anchor: SourceAnchorId::NONE,
                    }],
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::StdMutex,
                                guard_key: AliasKey::new(1, 2),
                                receiver_key: r_drop,
                                target: Some(1),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockRelease {
                                guard_key: AliasKey::new(1, 2),
                                kind: LockKind::StdMutex,
                                target: Some(2),
                                is_cleanup: false,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
            ],
        };

        let net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        let (_states, has_deadlock) = simulate_net_reachable(&net, 10_000);
        assert!(
            has_deadlock,
            "custom Drop::drop re-acquiring outer held lock must detect deadlock"
        );
    }

    #[test]
    fn composite_multi_field_drop_glue_lock_deadlock() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let f_drop_benign = db.intern("BenignField::drop");
        let f_drop_lock = db.intern("LockField::drop");
        let ty_guard = db.intern("StdMutexGuard");

        let mut pts = PointsToIndex::default();
        let mut bm = RoaringBitmap::new();
        bm.insert(101);
        let r_main = AliasKey::new(0, 1);
        let r_drop = AliasKey::new(2, 1);
        pts.insert_points_to(r_main, bm.clone());
        pts.insert_points_to(r_drop, bm);

        let prog = CirProgram {
            crate_name: "composite_drop_glue".into(),
            entry_func: Some(0),
            pts,
            embedded_specs: Vec::new(),
            funcs: vec![
                CirFunc {
                    id: 0,
                    def_path: f_main,
                    is_coroutine: false,
                    is_entry: true,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: vec![CirLocal {
                        idx: 2,
                        field: None,
                        var_name: None,
                        ty_str: ty_guard,
                        tag: Some(PrimitiveLocalTag::LockGuard {
                            kind: LockKind::StdMutex,
                            receiver: Some(r_main),
                            field: None,
                        }),
                        anchor: SourceAnchorId::NONE,
                    }],
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::StdMutex,
                                guard_key: AliasKey::new(0, 2),
                                receiver_key: r_main,
                                target: Some(1),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::DropGlueCall {
                                callee_funcs: vec![1, 2],
                                local: 3,
                                is_cleanup: false,
                                target: Some(2),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockRelease {
                                guard_key: AliasKey::new(0, 2),
                                kind: LockKind::StdMutex,
                                target: Some(3),
                                is_cleanup: false,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 3,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 1,
                    def_path: f_drop_benign,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: false,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: Vec::new(),
                    blocks: vec![CirBlock {
                        id: 0,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Return {
                            is_poll_pending: false,
                            suspend_resume_bb: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    }],
                },
                CirFunc {
                    id: 2,
                    def_path: f_drop_lock,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: vec![CirLocal {
                        idx: 2,
                        field: None,
                        var_name: None,
                        ty_str: ty_guard,
                        tag: Some(PrimitiveLocalTag::LockGuard {
                            kind: LockKind::StdMutex,
                            receiver: Some(r_drop),
                            field: None,
                        }),
                        anchor: SourceAnchorId::NONE,
                    }],
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::StdMutex,
                                guard_key: AliasKey::new(2, 2),
                                receiver_key: r_drop,
                                target: Some(1),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockRelease {
                                guard_key: AliasKey::new(2, 2),
                                kind: LockKind::StdMutex,
                                target: Some(2),
                                is_cleanup: false,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
            ],
        };

        let net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        let (_states, has_deadlock) = simulate_net_reachable(&net, 10_000);
        assert!(
            has_deadlock,
            "2nd field custom Drop::drop re-acquiring outer held lock must detect deadlock"
        );
    }

    #[test]
    fn indirect_call_fanout_preserves_deadlock() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let f_noop = db.intern("noop_fn");
        let f_relock = db.intern("relock_fn");
        let ty_guard = db.intern("StdMutexGuard");
        let s_indirect = db.intern("<fn_ptr>");

        let mut pts = PointsToIndex::default();
        let mut bm = RoaringBitmap::new();
        bm.insert(50);
        let r_main = AliasKey::new(0, 1);
        let r_relock = AliasKey::new(2, 1);
        pts.insert_points_to(r_main, bm.clone());
        pts.insert_points_to(r_relock, bm);

        let prog = CirProgram {
            crate_name: "indirect_fanout".into(),
            entry_func: Some(0),
            pts,
            embedded_specs: Vec::new(),
            funcs: vec![
                CirFunc {
                    id: 0,
                    def_path: f_main,
                    is_coroutine: false,
                    is_entry: true,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: vec![CirLocal {
                        idx: 2,
                        field: None,
                        var_name: None,
                        ty_str: ty_guard,
                        tag: Some(PrimitiveLocalTag::LockGuard {
                            kind: LockKind::StdMutex,
                            receiver: Some(r_main),
                            field: None,
                        }),
                        anchor: SourceAnchorId::NONE,
                    }],
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::StdMutex,
                                guard_key: AliasKey::new(0, 2),
                                receiver_key: r_main,
                                target: Some(1),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Call {
                                callee_funcs: vec![1, 2],
                                callee_name: s_indirect,
                                target: Some(2),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockRelease {
                                guard_key: AliasKey::new(0, 2),
                                kind: LockKind::StdMutex,
                                target: Some(3),
                                is_cleanup: false,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 3,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 1,
                    def_path: f_noop,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: false,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: Vec::new(),
                    blocks: vec![CirBlock {
                        id: 0,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Return {
                            is_poll_pending: false,
                            suspend_resume_bb: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    }],
                },
                CirFunc {
                    id: 2,
                    def_path: f_relock,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: vec![CirLocal {
                        idx: 2,
                        field: None,
                        var_name: None,
                        ty_str: ty_guard,
                        tag: Some(PrimitiveLocalTag::LockGuard {
                            kind: LockKind::StdMutex,
                            receiver: Some(r_relock),
                            field: None,
                        }),
                        anchor: SourceAnchorId::NONE,
                    }],
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::StdMutex,
                                guard_key: AliasKey::new(2, 2),
                                receiver_key: r_relock,
                                target: Some(1),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockRelease {
                                guard_key: AliasKey::new(2, 2),
                                kind: LockKind::StdMutex,
                                target: Some(2),
                                is_cleanup: false,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
            ],
        };

        let net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        let (_states, has_deadlock) = simulate_net_reachable(&net, 10_000);
        assert!(
            has_deadlock,
            "multi-callee indirect Call fan-out must preserve deadlock on second callee"
        );
    }

    #[test]
    fn loop_backedge_detects_second_iteration_channel_deadlock() {
        use crate::ir::{ChannelEndpoint, ChannelKind};

        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let ty_sender = db.intern("tokio::sync::mpsc::Sender<i32>");
        let ty_receiver = db.intern("tokio::sync::mpsc::Receiver<i32>");
        let pair_key = db.intern("loop_mpsc_pair");
        let var_tx = db.intern("tx");
        let var_rx = db.intern("_rx");
        let tx_key = AliasKey::new(0, 1);
        let rx_key = AliasKey::new(0, 2);

        let build_prog = |retain_backedge: bool| CirProgram {
            crate_name: "loop_mpsc_test".to_string(),
            entry_func: Some(0),
            pts: PointsToIndex::default(),
            embedded_specs: Vec::new(),
            funcs: vec![CirFunc {
                id: 0,
                def_path: f_main,
                is_coroutine: false,
                is_entry: true,
                is_concurrent_root: true,
                projected_guards: Vec::new(),
                coroutine_drops: Vec::new(),
                predicates: Vec::new(),
                locals: vec![
                    CirLocal {
                        idx: 1,
                        field: None,
                        var_name: Some(var_tx),
                        ty_str: ty_sender,
                        tag: Some(PrimitiveLocalTag::ChannelEndpoint {
                            channel_kind: ChannelKind::TokioMpsc { bound: Some(1) },
                            endpoint: ChannelEndpoint::Sender,
                            pair_key,
                        }),
                        anchor: SourceAnchorId::NONE,
                    },
                    CirLocal {
                        idx: 2,
                        field: None,
                        var_name: Some(var_rx),
                        ty_str: ty_receiver,
                        tag: Some(PrimitiveLocalTag::ChannelEndpoint {
                            channel_kind: ChannelKind::TokioMpsc { bound: Some(1) },
                            endpoint: ChannelEndpoint::Receiver,
                            pair_key,
                        }),
                        anchor: SourceAnchorId::NONE,
                    },
                ],
                blocks: vec![
                    CirBlock {
                        id: 0,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Switch {
                            targets: vec![1, 2],
                            is_coroutine_entry_dispatch: false,
                            predicate_guard: None,
                        },
                    },
                    CirBlock {
                        id: 1,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::ChannelSend {
                            chan_key: tx_key,
                            pair_key: Some(pair_key),
                            target: Some(if retain_backedge { 0 } else { 2 }),
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 2,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Return {
                            is_poll_pending: false,
                            suspend_resume_bb: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                ],
            }],
        };

        // Keep unused variable clean while reflecting both endpoints registered in CIR.
        let _ = rx_key;

        let net_with_cycle = compile_cir_to_net(
            &build_prog(true),
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        let (_states, has_deadlock) = simulate_net_reachable(&net_with_cycle, 10_000);
        assert!(
            has_deadlock,
            "retaining resource-touching loop back-edge must detect capacity-1 channel deadlock on second send"
        );

        let net_cut_cycle = compile_cir_to_net(
            &build_prog(false),
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        let (_states_cut, has_deadlock_cut) = simulate_net_reachable(&net_cut_cycle, 10_000);
        assert!(
            !has_deadlock_cut,
            "cutting loop back-edge would miss the second-iteration capacity-1 channel deadlock"
        );
    }

    #[test]
    fn multi_return_function_does_not_false_deadlock() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("early_return_fn");
        let prog = CirProgram {
            crate_name: "multi_ret_test".to_string(),
            entry_func: Some(0),
            pts: PointsToIndex::default(),
            embedded_specs: Vec::new(),
            funcs: vec![CirFunc {
                id: 0,
                def_path: f_main,
                is_coroutine: false,
                is_entry: true,
                is_concurrent_root: false,
                projected_guards: Vec::new(),
                coroutine_drops: Vec::new(),
                predicates: Vec::new(),
                locals: Vec::new(),
                blocks: vec![
                    CirBlock {
                        id: 0,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Switch {
                            targets: vec![1, 2],
                            is_coroutine_entry_dispatch: false,
                            predicate_guard: None,
                        },
                    },
                    CirBlock {
                        id: 1,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Return {
                            is_poll_pending: false,
                            suspend_resume_bb: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 2,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Return {
                            is_poll_pending: false,
                            suspend_resume_bb: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                ],
            }],
        };

        let net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        let (_states, has_deadlock) = simulate_net_reachable(&net, 10_000);
        assert!(
            !has_deadlock,
            "function with multiple Return blocks must not deadlock waiting for all arms"
        );
    }

    #[test]
    fn atomic_release_acquire_in_branch_and_loop_does_not_false_deadlock() {
        use crate::ir::{AtomicOpKind, AtomicOrd};

        let mut db = DiagnosticDb::new();
        let f_main = db.intern("atomic_loop_fn");
        let ty_atomic = db.intern("std::sync::atomic::AtomicBool");
        let var_flag = db.intern("flag");
        let flag_key = AliasKey::new(0, 1);

        let prog = CirProgram {
            crate_name: "atomic_loop_test".to_string(),
            entry_func: Some(0),
            pts: PointsToIndex::default(),
            embedded_specs: Vec::new(),
            funcs: vec![CirFunc {
                id: 0,
                def_path: f_main,
                is_coroutine: false,
                is_entry: true,
                is_concurrent_root: true,
                projected_guards: Vec::new(),
                coroutine_drops: Vec::new(),
                predicates: Vec::new(),
                locals: vec![CirLocal {
                    idx: 1,
                    field: None,
                    var_name: Some(var_flag),
                    ty_str: ty_atomic,
                    tag: Some(PrimitiveLocalTag::Atomic),
                    anchor: SourceAnchorId::NONE,
                }],
                blocks: vec![
                    CirBlock {
                        id: 0,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Switch {
                            targets: vec![1, 2],
                            is_coroutine_entry_dispatch: false,
                            predicate_guard: None,
                        },
                    },
                    CirBlock {
                        id: 1,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::AtomicAccess {
                            atomic_key: flag_key,
                            op: AtomicOpKind::Store,
                            ord: AtomicOrd::Release,
                            target: Some(0),
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 2,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::AtomicAccess {
                            atomic_key: flag_key,
                            op: AtomicOpKind::Load,
                            ord: AtomicOrd::Acquire,
                            target: Some(3),
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 3,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Return {
                            is_poll_pending: false,
                            suspend_resume_bb: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                ],
            }],
        };

        let net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        let (_states, has_deadlock) = simulate_net_reachable(&net, 10_000);
        assert!(
            !has_deadlock,
            "Release/Acquire inside branches and loops must not deadlock"
        );
    }

    #[test]
    fn semaphore_with_two_permits_allows_two_concurrent_acquires() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("sem_main");
        let ty_sem = db.intern("tokio::sync::Semaphore");
        let ty_permit = db.intern("tokio::sync::SemaphorePermit");
        let sem_key = AliasKey::new(0, 1);
        let p1_key = AliasKey::new(0, 2);
        let p2_key = AliasKey::new(0, 3);

        let prog = CirProgram {
            crate_name: "sem_two_permits".to_string(),
            entry_func: Some(0),
            pts: PointsToIndex::default(),
            embedded_specs: Vec::new(),
            funcs: vec![CirFunc {
                id: 0,
                def_path: f_main,
                is_coroutine: true,
                is_entry: true,
                is_concurrent_root: true,
                projected_guards: Vec::new(),
                coroutine_drops: Vec::new(),
                predicates: Vec::new(),
                locals: vec![
                    CirLocal {
                        idx: 1,
                        field: None,
                        var_name: Some(db.intern("sem")),
                        ty_str: ty_sem,
                        tag: Some(PrimitiveLocalTag::Semaphore {
                            initial_permits: Some(2),
                        }),
                        anchor: SourceAnchorId::NONE,
                    },
                    CirLocal {
                        idx: 2,
                        field: None,
                        var_name: Some(db.intern("g1")),
                        ty_str: ty_permit,
                        tag: Some(PrimitiveLocalTag::SemaphorePermit {
                            permits: 1,
                            receiver: Some(sem_key),
                            field: None,
                        }),
                        anchor: SourceAnchorId::NONE,
                    },
                    CirLocal {
                        idx: 3,
                        field: None,
                        var_name: Some(db.intern("g2")),
                        ty_str: ty_permit,
                        tag: Some(PrimitiveLocalTag::SemaphorePermit {
                            permits: 1,
                            receiver: Some(sem_key),
                            field: None,
                        }),
                        anchor: SourceAnchorId::NONE,
                    },
                ],
                blocks: vec![
                    CirBlock {
                        id: 0,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::SemaphoreAcquire {
                            sem_key,
                            permit_key: p1_key,
                            permits: 1,
                            target: Some(1),
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 1,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::SemaphoreAcquire {
                            sem_key,
                            permit_key: p2_key,
                            permits: 1,
                            target: Some(2),
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 2,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::SemaphoreRelease {
                            permit_key: p2_key,
                            permits: 1,
                            target: Some(3),
                            is_cleanup: false,
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 3,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::SemaphoreRelease {
                            permit_key: p1_key,
                            permits: 1,
                            target: Some(4),
                            is_cleanup: false,
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 4,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Return {
                            is_poll_pending: false,
                            suspend_resume_bb: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                ],
            }],
        };

        let net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        let (_states, has_deadlock) = simulate_net_reachable(&net, 10_000);
        assert!(
            !has_deadlock,
            "Semaphore::new(2) must allow two concurrent permit acquisitions without deadlocking"
        );
    }

    #[test]
    fn tokio_notify_waiters_wakes_multiple_waiters_without_deadlock() {
        use crate::ir::SpawnKind;

        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let f_w1 = db.intern("waiter1");
        let f_w2 = db.intern("waiter2");
        let ty_notify = db.intern("tokio::sync::Notify");

        let mut pts = PointsToIndex::default();
        let mut bm = RoaringBitmap::new();
        bm.insert(77);
        let n0 = AliasKey::new(0, 1);
        let n1 = AliasKey::new(1, 1);
        let n2 = AliasKey::new(2, 1);
        pts.insert_points_to(n0, bm.clone());
        pts.insert_points_to(n1, bm.clone());
        pts.insert_points_to(n2, bm);

        let mk_waiter = |fid: u32, def_path: crate::ir::Spur, nkey: AliasKey| CirFunc {
            id: fid,
            def_path,
            is_coroutine: true,
            is_entry: false,
            is_concurrent_root: true,
            projected_guards: Vec::new(),
            coroutine_drops: Vec::new(),
            predicates: Vec::new(),
            locals: vec![CirLocal {
                idx: 1,
                field: None,
                var_name: Some(db.intern("n")),
                ty_str: ty_notify,
                tag: Some(PrimitiveLocalTag::TokioNotify),
                anchor: SourceAnchorId::NONE,
            }],
            blocks: vec![
                CirBlock {
                    id: 0,
                    is_cleanup: false,
                    ops: Vec::new(),
                    anchor: SourceAnchorId::NONE,
                    term: CirTerminator::TokioNotifyWait {
                        notify_key: nkey,
                        target: Some(1),
                        anchor: SourceAnchorId::NONE,
                    },
                },
                CirBlock {
                    id: 1,
                    is_cleanup: false,
                    ops: Vec::new(),
                    anchor: SourceAnchorId::NONE,
                    term: CirTerminator::Return {
                        is_poll_pending: false,
                        suspend_resume_bb: None,
                        anchor: SourceAnchorId::NONE,
                    },
                },
            ],
        };

        let prog = CirProgram {
            crate_name: "notify_bcast_test".to_string(),
            entry_func: Some(0),
            pts,
            embedded_specs: Vec::new(),
            funcs: vec![
                CirFunc {
                    id: 0,
                    def_path: f_main,
                    is_coroutine: true,
                    is_entry: true,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: vec![CirLocal {
                        idx: 1,
                        field: None,
                        var_name: Some(db.intern("n")),
                        ty_str: ty_notify,
                        tag: Some(PrimitiveLocalTag::TokioNotify),
                        anchor: SourceAnchorId::NONE,
                    }],
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Spawn {
                                kind: SpawnKind::TokioTask,
                                callee_func: Some(1),
                                handle_local: None,
                                vec_root_local: None,
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Spawn {
                                kind: SpawnKind::TokioTask,
                                callee_func: Some(2),
                                handle_local: None,
                                vec_root_local: None,
                                target: Some(2),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::TokioNotifySignal {
                                notify_key: n0,
                                notify_all: true,
                                target: Some(3),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 3,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Join {
                                kind: SpawnKind::TokioTask,
                                handle_key: None,
                                matching_callees: vec![1],
                                ordered_fallback: true,
                                vec_root_local: None,
                                target: Some(4),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 4,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Join {
                                kind: SpawnKind::TokioTask,
                                handle_key: None,
                                matching_callees: vec![2],
                                ordered_fallback: true,
                                vec_root_local: None,
                                target: Some(5),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 5,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                mk_waiter(1, f_w1, n1),
                mk_waiter(2, f_w2, n2),
            ],
        };

        let net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        let (_states, _has_dl, can_all_finish) = simulate_net_reachable_full(&net, 10_000);
        assert!(
            can_all_finish,
            "notify_waiters() BroadcastTo must allow both parked waiters to wake and finish"
        );
    }

    #[test]
    fn condvar_unnotified_wait_deadlocks_and_notify_all_wakes_two_waiters() {
        use crate::ir::SpawnKind;

        let build_condvar_prog = |with_notify_all: bool| {
            let mut db = DiagnosticDb::new();
            let f_main = db.intern("main");
            let f_w1 = db.intern("w1");
            let f_w2 = db.intern("w2");
            let ty_cv = db.intern("std::sync::Condvar");
            let ty_g = db.intern("std::sync::MutexGuard");

            let mut pts = PointsToIndex::default();
            let mut bm_cv = RoaringBitmap::new();
            bm_cv.insert(50);
            let mut bm_mtx = RoaringBitmap::new();
            bm_mtx.insert(60);

            for fid in [0u32, 1, 2] {
                pts.insert_points_to(AliasKey::new(fid, 1), bm_cv.clone());
                pts.insert_points_to(AliasKey::new(fid, 2), bm_mtx.clone());
            }

            let mk_waiter = |fid: u32, def_path: crate::ir::Spur| CirFunc {
                id: fid,
                def_path,
                is_coroutine: false,
                is_entry: false,
                is_concurrent_root: true,
                projected_guards: Vec::new(),
                coroutine_drops: Vec::new(),
                predicates: Vec::new(),
                locals: vec![
                    CirLocal {
                        idx: 1,
                        field: None,
                        var_name: Some(db.intern("cv")),
                        ty_str: ty_cv,
                        tag: Some(PrimitiveLocalTag::Condvar),
                        anchor: SourceAnchorId::NONE,
                    },
                    CirLocal {
                        idx: 3,
                        field: None,
                        var_name: Some(db.intern("g")),
                        ty_str: ty_g,
                        tag: Some(PrimitiveLocalTag::LockGuard {
                            kind: LockKind::StdMutex,
                            receiver: Some(AliasKey::new(fid, 2)),
                            field: None,
                        }),
                        anchor: SourceAnchorId::NONE,
                    },
                ],
                blocks: vec![
                    CirBlock {
                        id: 0,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::LockAcquire {
                            kind: LockKind::StdMutex,
                            guard_key: AliasKey::new(fid, 3),
                            receiver_key: AliasKey::new(fid, 2),
                            target: Some(1),
                            unwind: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 1,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::CondvarWait {
                            condvar_key: AliasKey::new(fid, 1),
                            guard_key: AliasKey::new(fid, 3),
                            target: Some(2),
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 2,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::LockRelease {
                            guard_key: AliasKey::new(fid, 3),
                            kind: LockKind::StdMutex,
                            target: Some(3),
                            is_cleanup: false,
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 3,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Return {
                            is_poll_pending: false,
                            suspend_resume_bb: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                ],
            };

            let main_blocks = if with_notify_all {
                vec![
                    CirBlock {
                        id: 0,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Spawn {
                            kind: SpawnKind::OsThread,
                            callee_func: Some(1),
                            handle_local: None,
                            vec_root_local: None,
                            target: Some(1),
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 1,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Spawn {
                            kind: SpawnKind::OsThread,
                            callee_func: Some(2),
                            handle_local: None,
                            vec_root_local: None,
                            target: Some(2),
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 2,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::CondvarNotify {
                            condvar_key: AliasKey::new(0, 1),
                            notify_all: true,
                            target: Some(3),
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 3,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Join {
                            kind: SpawnKind::OsThread,
                            handle_key: None,
                            matching_callees: vec![1],
                            ordered_fallback: true,
                            vec_root_local: None,
                            target: Some(4),
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 4,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Join {
                            kind: SpawnKind::OsThread,
                            handle_key: None,
                            matching_callees: vec![2],
                            ordered_fallback: true,
                            vec_root_local: None,
                            target: Some(5),
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 5,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Return {
                            is_poll_pending: false,
                            suspend_resume_bb: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                ]
            } else {
                vec![
                    CirBlock {
                        id: 0,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Spawn {
                            kind: SpawnKind::OsThread,
                            callee_func: Some(1),
                            handle_local: None,
                            vec_root_local: None,
                            target: Some(1),
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 1,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Join {
                            kind: SpawnKind::OsThread,
                            handle_key: None,
                            matching_callees: vec![1],
                            ordered_fallback: true,
                            vec_root_local: None,
                            target: Some(2),
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 2,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Return {
                            is_poll_pending: false,
                            suspend_resume_bb: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                ]
            };

            let prog = CirProgram {
                crate_name: "condvar_bcast_test".to_string(),
                entry_func: Some(0),
                pts,
                embedded_specs: Vec::new(),
                funcs: vec![
                    CirFunc {
                        id: 0,
                        def_path: f_main,
                        is_coroutine: false,
                        is_entry: true,
                        is_concurrent_root: true,
                        projected_guards: Vec::new(),
                        coroutine_drops: Vec::new(),
                        predicates: Vec::new(),
                        locals: vec![CirLocal {
                            idx: 1,
                            field: None,
                            var_name: Some(db.intern("cv")),
                            ty_str: ty_cv,
                            tag: Some(PrimitiveLocalTag::Condvar),
                            anchor: SourceAnchorId::NONE,
                        }],
                        blocks: main_blocks,
                    },
                    mk_waiter(1, f_w1),
                    mk_waiter(2, f_w2),
                ],
            };
            let net = compile_cir_to_net(
                &prog,
                &mut db,
                &ModelRegistry::with_builtins(),
                &LowerOptions::default(),
            );
            (net, db)
        };

        let (net_unnotified, _) = build_condvar_prog(false);
        let (_s1, has_dl_unnotified) = simulate_net_reachable(&net_unnotified, 10_000);
        assert!(
            has_dl_unnotified,
            "Condvar wait with initial=0 and no notify must deadlock"
        );

        let (net_bcast, _) = build_condvar_prog(true);
        let (_s2, _has_dl_bcast, can_all_finish) =
            simulate_net_reachable_full(&net_bcast, 10_000);
        assert!(
            can_all_finish,
            "Condvar::notify_all must broadcast to wake both parked waiters"
        );
    }

    #[test]
    fn receiver_channel_close_sets_closed_flag_idempotently() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let ty_rx = db.intern("tokio::sync::mpsc::Receiver<i32>");
        let pair_key = db.intern("mpsc_pair_rx_close");

        let rx_key = AliasKey::new(0, 1);
        let prog = CirProgram {
            crate_name: "rx_close_test".to_string(),
            entry_func: Some(0),
            pts: PointsToIndex::default(),
            embedded_specs: Vec::new(),
            funcs: vec![CirFunc {
                id: 0,
                def_path: f_main,
                is_coroutine: false,
                is_entry: true,
                is_concurrent_root: true,
                projected_guards: Vec::new(),
                coroutine_drops: Vec::new(),
                predicates: Vec::new(),
                locals: vec![CirLocal {
                    idx: 1,
                    field: None,
                    var_name: Some(db.intern("rx")),
                    ty_str: ty_rx,
                    tag: Some(PrimitiveLocalTag::ChannelEndpoint {
                        channel_kind: crate::ir::ChannelKind::TokioMpsc { bound: Some(4) },
                        endpoint: crate::ir::ChannelEndpoint::Receiver,
                        pair_key,
                    }),
                    anchor: SourceAnchorId::NONE,
                }],
                blocks: vec![
                    CirBlock {
                        id: 0,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::ChannelClose {
                            chan_key: rx_key,
                            pair_key: Some(pair_key),
                            is_receiver: true,
                            target: Some(1),
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 1,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::ChannelClose {
                            chan_key: rx_key,
                            pair_key: Some(pair_key),
                            is_receiver: true,
                            target: Some(2),
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 2,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Return {
                            is_poll_pending: false,
                            suspend_resume_bb: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                ],
            }],
        };

        let net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        let closed_place = net
            .places()
            .iter()
            .find(|p| matches!(p.label.role, crate::ir::PlaceRoleKind::ChannelClosed(_)))
            .expect("ChannelClosed place must exist");
        let closed_pid = crate::ir::PlaceId(closed_place.id.index() as u32);
        let has_set_arc = net.transitions().iter().any(|t| {
            matches!(t.label.action, crate::ir::SemanticAction::ChannelClose { .. })
                && net
                    .arcs_of_trans(crate::ir::TransId(t.id.index() as u32))
                    .any(|a| a.place == closed_pid && matches!(a.kind, NetArcKind::Output(1)))
        });
        assert!(has_set_arc, "receiver ChannelClose must set ChannelClosed(res)");
        let (state_count, has_dl, can_finish) = simulate_net_reachable_full(&net, 1000);
        assert!(!has_dl && can_finish && state_count >= 3, "double receiver close/drop must reach ChannelClosed=1 and terminate cleanly");
    }

    #[test]
    fn approximation_warnings_recorded_for_join_opaque_cleanup_and_unknown_alias() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let f_other = db.intern("helper");
        let opaque_sym = db.intern("external_ffi::do_work");
        let ty_mtx = db.intern("std::sync::Mutex<i32>");
        let ty_guard = db.intern("MutexGuard");

        let prog = CirProgram {
            crate_name: "warn_test".to_string(),
            entry_func: Some(0),
            pts: PointsToIndex::default(),
            embedded_specs: Vec::new(),
            funcs: vec![
                CirFunc {
                    id: 0,
                    def_path: f_main,
                    is_coroutine: false,
                    is_entry: true,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: vec![CirLocal {
                        idx: 1,
                        field: None,
                        var_name: Some(db.intern("g0")),
                        ty_str: ty_guard,
                        tag: Some(PrimitiveLocalTag::LockGuard {
                            kind: LockKind::StdMutex,
                            receiver: Some(AliasKey::new(0, 2)),
                            field: None,
                        }),
                        anchor: SourceAnchorId::NONE,
                    }],
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Call {
                                callee_funcs: Vec::new(),
                                callee_name: opaque_sym,
                                target: Some(1),
                                unwind: Some(3),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Join {
                                kind: SpawnKind::OsThread,
                                handle_key: Some(AliasKey::new(0, 99)),
                                matching_callees: Vec::new(),
                                ordered_fallback: false,
                                vec_root_local: None,
                                target: Some(2),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 3,
                            is_cleanup: true,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 1,
                    def_path: f_other,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: vec![CirLocal {
                        idx: 1,
                        field: None,
                        var_name: Some(db.intern("g1")),
                        ty_str: ty_mtx,
                        tag: Some(PrimitiveLocalTag::LockGuard {
                            kind: LockKind::StdMutex,
                            receiver: Some(AliasKey::new(1, 2)),
                            field: None,
                        }),
                        anchor: SourceAnchorId::NONE,
                    }],
                    blocks: vec![CirBlock {
                        id: 0,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Return {
                            is_poll_pending: false,
                            suspend_resume_bb: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    }],
                },
            ],
        };

        let _net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );

        let ws = db.warnings();
        assert!(
            ws.iter()
                .any(|w| matches!(w, crate::ir::ApproximationWarning::UnresolvedJoinTarget { .. })),
            "expected UnresolvedJoinTarget warning, got {ws:?}"
        );
        assert!(
            ws.iter()
                .any(|w| matches!(w, crate::ir::ApproximationWarning::OpaqueCalleeSkipped { .. })),
            "expected OpaqueCalleeSkipped warning, got {ws:?}"
        );
        assert!(
            !ws.iter()
                .any(|w| matches!(w, crate::ir::ApproximationWarning::CleanupPathSimplified { .. })),
            "cleanup blocks are filtered without emitting CleanupPathSimplified, got {ws:?}"
        );
        assert!(
            ws.iter()
                .any(|w| matches!(w, crate::ir::ApproximationWarning::UnknownAliasConservative { .. })),
            "expected UnknownAliasConservative warning, got {ws:?}"
        );
    }

    #[test]
    fn modular_pure_helper_summary_avoids_concurrent_call_saturation_deadlock() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let f_t1 = db.intern("worker");
        let f_pure = db.intern("pure_compute");

        let prog = CirProgram {
            crate_name: "pure_summary_test".into(),
            entry_func: Some(0),
            pts: PointsToIndex::default(),
            embedded_specs: Vec::new(),
            funcs: vec![
                CirFunc {
                    id: 0,
                    def_path: f_main,
                    is_coroutine: false,
                    is_entry: true,
                    is_concurrent_root: true,
                    locals: Vec::new(),
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Spawn {
                                kind: SpawnKind::OsThread,
                                callee_func: Some(1),
                                handle_local: None,
                                vec_root_local: None,
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Call {
                                callee_funcs: vec![2],
                                callee_name: f_pure,
                                target: Some(2),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Join {
                                kind: SpawnKind::OsThread,
                                handle_key: None,
                                matching_callees: vec![1],
                                ordered_fallback: true,
                                vec_root_local: None,
                                target: Some(3),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 3,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 1,
                    def_path: f_t1,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: true,
                    locals: Vec::new(),
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Call {
                                callee_funcs: vec![2],
                                callee_name: f_pure,
                                target: Some(1),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 2,
                    def_path: f_pure,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: false,
                    locals: Vec::new(),
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    blocks: vec![CirBlock {
                        id: 0,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Return {
                            is_poll_pending: false,
                            suspend_resume_bb: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    }],
                },
            ],
        };

        let net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        assert!(
            !net.places().iter().any(|p| p.name.contains("pure_compute_start")),
            "summarized Pure helper must not allocate standalone FuncStart(1)"
        );
        let (_states, has_dl, can_finish) = simulate_net_reachable_full(&net, 1000);
        assert!(!has_dl && can_finish);
    }

    #[test]
    fn modular_inline_leaf_helper_preserves_ab_ba_deadlock_and_avoids_func_start_contention() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let f_helper = db.intern("lock_pair");
        let f_helper_rev = db.intern("lock_pair_rev");
        let ty_guard = db.intern("MutexGuard");

        let mut pts = PointsToIndex::default();
        let mut bm_a = RoaringBitmap::new();
        bm_a.insert(1);
        let mut bm_b = RoaringBitmap::new();
        bm_b.insert(2);

        let r_h_a = AliasKey::new(1, 1);
        let r_h_b = AliasKey::new(1, 2);
        let r_rev_b = AliasKey::new(2, 1);
        let r_rev_a = AliasKey::new(2, 2);
        pts.insert_points_to(r_h_a, bm_a.clone());
        pts.insert_points_to(r_rev_a, bm_a);
        pts.insert_points_to(r_h_b, bm_b.clone());
        pts.insert_points_to(r_rev_b, bm_b);

        let prog = CirProgram {
            crate_name: "inline_leaf_test".into(),
            entry_func: Some(0),
            pts,
            embedded_specs: Vec::new(),
            funcs: vec![
                CirFunc {
                    id: 0,
                    def_path: f_main,
                    is_coroutine: false,
                    is_entry: true,
                    is_concurrent_root: true,
                    locals: Vec::new(),
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Spawn {
                                kind: SpawnKind::OsThread,
                                callee_func: Some(3),
                                handle_local: None,
                                vec_root_local: None,
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Call {
                                callee_funcs: vec![1],
                                callee_name: f_helper,
                                target: Some(2),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 1,
                    def_path: f_helper,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: true,
                    locals: vec![
                        CirLocal {
                            idx: 3,
                            field: None,
                            var_name: None,
                            ty_str: ty_guard,
                            tag: Some(PrimitiveLocalTag::LockGuard {
                                kind: LockKind::StdMutex,
                                receiver: Some(r_h_a),
                                field: None,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                        CirLocal {
                            idx: 4,
                            field: None,
                            var_name: None,
                            ty_str: ty_guard,
                            tag: Some(PrimitiveLocalTag::LockGuard {
                                kind: LockKind::StdMutex,
                                receiver: Some(r_h_b),
                                field: None,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                    ],
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::StdMutex,
                                guard_key: AliasKey::new(1, 3),
                                receiver_key: r_h_a,
                                target: Some(1),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::StdMutex,
                                guard_key: AliasKey::new(1, 4),
                                receiver_key: r_h_b,
                                target: Some(2),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockRelease {
                                guard_key: AliasKey::new(1, 4),
                                kind: LockKind::StdMutex,
                                target: Some(3),
                                is_cleanup: false,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 3,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockRelease {
                                guard_key: AliasKey::new(1, 3),
                                kind: LockKind::StdMutex,
                                target: Some(4),
                                is_cleanup: false,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 4,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 2,
                    def_path: f_helper_rev,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: true,
                    locals: vec![
                        CirLocal {
                            idx: 3,
                            field: None,
                            var_name: None,
                            ty_str: ty_guard,
                            tag: Some(PrimitiveLocalTag::LockGuard {
                                kind: LockKind::StdMutex,
                                receiver: Some(r_rev_b),
                                field: None,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                        CirLocal {
                            idx: 4,
                            field: None,
                            var_name: None,
                            ty_str: ty_guard,
                            tag: Some(PrimitiveLocalTag::LockGuard {
                                kind: LockKind::StdMutex,
                                receiver: Some(r_rev_a),
                                field: None,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                    ],
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::StdMutex,
                                guard_key: AliasKey::new(2, 3),
                                receiver_key: r_rev_b,
                                target: Some(1),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::StdMutex,
                                guard_key: AliasKey::new(2, 4),
                                receiver_key: r_rev_a,
                                target: Some(2),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockRelease {
                                guard_key: AliasKey::new(2, 4),
                                kind: LockKind::StdMutex,
                                target: Some(3),
                                is_cleanup: false,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 3,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockRelease {
                                guard_key: AliasKey::new(2, 3),
                                kind: LockKind::StdMutex,
                                target: Some(4),
                                is_cleanup: false,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 4,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 3,
                    def_path: db.intern("worker"),
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: true,
                    locals: Vec::new(),
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Call {
                                callee_funcs: vec![2],
                                callee_name: f_helper_rev,
                                target: Some(1),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
            ],
        };

        let net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        assert!(!net.places().iter().any(|p| p.name.contains("lock_pair_start")));
        let (_states, has_dl) = simulate_net_reachable(&net, 5000);
        assert!(has_dl, "InlineLeaf summary must still preserve AB-BA deadlock");
    }

    #[test]
    fn modular_inline_graph_preserves_branching_atomic_av1() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let f_init = db.intern("MetricsLogger::init");
        let f_w1 = db.intern("w1");
        let f_w2 = db.intern("w2");
        let atom_sym = db.intern("is_initialized");

        let a_init = AliasKey::new(1, 1);
        let a_shared = AliasKey::new(0, 1);
        let mut pts = PointsToIndex::default();
        let mut bm = RoaringBitmap::new();
        bm.insert(55);
        pts.insert_points_to(a_init, bm.clone());
        pts.insert_points_to(a_shared, bm);

        let prog = CirProgram {
            crate_name: "inline_graph_av1_test".into(),
            entry_func: Some(0),
            pts,
            embedded_specs: Vec::new(),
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
                        var_name: Some(atom_sym),
                        ty_str: db.intern("AtomicBool"),
                        tag: Some(PrimitiveLocalTag::Atomic),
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
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Spawn {
                                kind: SpawnKind::OsThread,
                                callee_func: Some(2),
                                handle_local: Some(AliasKey::new(0, 2)),
                                vec_root_local: None,
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Spawn {
                                kind: SpawnKind::OsThread,
                                callee_func: Some(3),
                                handle_local: Some(AliasKey::new(0, 3)),
                                vec_root_local: None,
                                target: Some(2),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Join {
                                kind: SpawnKind::OsThread,
                                handle_key: Some(AliasKey::new(0, 2)),
                                matching_callees: vec![2],
                                ordered_fallback: true,
                                vec_root_local: None,
                                target: Some(3),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 3,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Join {
                                kind: SpawnKind::OsThread,
                                handle_key: Some(AliasKey::new(0, 3)),
                                matching_callees: vec![3],
                                ordered_fallback: true,
                                vec_root_local: None,
                                target: Some(4),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 4,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 1,
                    def_path: f_init,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: false,
                    locals: vec![CirLocal {
                        idx: 1,
                        field: None,
                        var_name: Some(atom_sym),
                        ty_str: db.intern("AtomicBool"),
                        tag: Some(PrimitiveLocalTag::Atomic),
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
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::AtomicAccess {
                                atomic_key: a_init,
                                op: crate::ir::AtomicOpKind::Load,
                                ord: crate::ir::AtomicOrd::Relaxed,
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Switch {
                                targets: vec![2, 3],
                                is_coroutine_entry_dispatch: false,
                                predicate_guard: None,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 3,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::AtomicAccess {
                                atomic_key: a_init,
                                op: crate::ir::AtomicOpKind::Store,
                                ord: crate::ir::AtomicOrd::Relaxed,
                                target: Some(4),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 4,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 2,
                    def_path: f_w1,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: true,
                    locals: Vec::new(),
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Call {
                                callee_funcs: vec![1],
                                callee_name: f_init,
                                target: Some(1),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 3,
                    def_path: f_w2,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: true,
                    locals: Vec::new(),
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Call {
                                callee_funcs: vec![1],
                                callee_name: f_init,
                                target: Some(1),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
            ],
        };

        let net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        assert!(
            !net.places().iter().any(|p| p.name.contains("MetricsLogger::init_start")),
            "branching atomic helper must be summarized as InlineGraph without FuncStart(1)"
        );
        let load_units: rustc_hash::FxHashSet<_> = net
            .transitions()
            .iter()
            .filter_map(|t| match t.label.action {
                crate::ir::SemanticAction::AtomicLoad { unit, .. } => Some(unit),
                _ => None,
            })
            .collect();
        let store_units: rustc_hash::FxHashSet<_> = net
            .transitions()
            .iter()
            .filter_map(|t| match t.label.action {
                crate::ir::SemanticAction::AtomicStore { unit, .. } => Some(unit),
                _ => None,
            })
            .collect();
        assert_eq!(load_units.len(), 2, "both worker units should execute inlined AtomicLoad");
        assert_eq!(store_units.len(), 2, "both worker units should execute inlined AtomicStore");
        let (_states, has_dl) = simulate_net_reachable(&net, 5000);
        assert!(!has_dl, "InlineGraph summary must not introduce deadlock");
    }

    #[test]
    fn modular_opaque_wrapper_avoids_concurrent_func_start_deadlock_and_preserves_warning() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let f_pool_alloc = db.intern("MyPool::alloc");
        let f_ext_alloc = db.intern("heapless::pool::BoxPool::alloc");
        let f_w1 = db.intern("w1");
        let f_w2 = db.intern("w2");

        let prog = CirProgram {
            crate_name: "opaque_wrapper_test".into(),
            entry_func: Some(0),
            pts: PointsToIndex::default(),
            embedded_specs: Vec::new(),
            funcs: vec![
                CirFunc {
                    id: 0,
                    def_path: f_main,
                    is_coroutine: false,
                    is_entry: true,
                    is_concurrent_root: true,
                    locals: Vec::new(),
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Spawn {
                                kind: SpawnKind::OsThread,
                                callee_func: Some(2),
                                handle_local: Some(AliasKey::new(0, 1)),
                                vec_root_local: None,
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Spawn {
                                kind: SpawnKind::OsThread,
                                callee_func: Some(3),
                                handle_local: Some(AliasKey::new(0, 2)),
                                vec_root_local: None,
                                target: Some(2),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Join {
                                kind: SpawnKind::OsThread,
                                handle_key: Some(AliasKey::new(0, 1)),
                                matching_callees: vec![2],
                                ordered_fallback: true,
                                vec_root_local: None,
                                target: Some(3),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 3,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Join {
                                kind: SpawnKind::OsThread,
                                handle_key: Some(AliasKey::new(0, 2)),
                                matching_callees: vec![3],
                                ordered_fallback: true,
                                vec_root_local: None,
                                target: Some(4),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 4,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 1,
                    def_path: f_pool_alloc,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: false,
                    locals: Vec::new(),
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Call {
                                callee_funcs: Vec::new(),
                                callee_name: f_ext_alloc,
                                target: Some(1),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 2,
                    def_path: f_w1,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: true,
                    locals: Vec::new(),
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Call {
                                callee_funcs: vec![1],
                                callee_name: f_pool_alloc,
                                target: Some(1),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 3,
                    def_path: f_w2,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: true,
                    locals: Vec::new(),
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Call {
                                callee_funcs: vec![1],
                                callee_name: f_pool_alloc,
                                target: Some(1),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
            ],
        };

        let net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        assert!(
            !net.places().iter().any(|p| p.name.contains("MyPool::alloc_start")),
            "opaque wrapper helper must not create shared FuncStart(1)"
        );
        assert!(
            db.warnings().iter().any(|w| matches!(
                w,
                crate::ir::ApproximationWarning::OpaqueCalleeSkipped { callee }
                    if callee == "heapless::pool::BoxPool::alloc"
            )),
            "OpaqueCalleeSkipped warning must be preserved across OpaqueWrapper inline"
        );
        let (_states, has_dl) = simulate_net_reachable(&net, 5000);
        assert!(
            !has_dl,
            "concurrent calls to OpaqueWrapper must not deadlock"
        );
    }

    #[test]
    fn panic_unwind_cleanup_drop_deadlock() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let f_drop = db.intern("<UnwindFlusher as Drop>::drop");
        let ty_guard = db.intern("StdMutexGuard");
        let lock_key = AliasKey::new(0, 1);
        let guard_main = AliasKey::new(0, 2);
        let guard_drop = AliasKey::new(1, 2);
        let drop_recv = AliasKey::new(1, 1);
        let mut pts = PointsToIndex::default();
        let mut bm = RoaringBitmap::new();
        bm.insert(0);
        pts.insert_points_to(lock_key, bm.clone());
        pts.insert_points_to(drop_recv, bm);

        let prog = CirProgram {
            crate_name: "panic_unwind_dl".to_string(),
            entry_func: Some(0),
            pts,
            embedded_specs: Vec::new(),
            funcs: vec![
                CirFunc {
                    id: 0,
                    def_path: f_main,
                    is_coroutine: false,
                    is_entry: true,
                    is_concurrent_root: true,
                    locals: vec![CirLocal {
                        idx: 2,
                        field: None,
                        var_name: None,
                        ty_str: ty_guard,
                        tag: Some(PrimitiveLocalTag::LockGuard {
                            kind: LockKind::StdMutex,
                            receiver: Some(lock_key),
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
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::StdMutex,
                                guard_key: guard_main,
                                receiver_key: lock_key,
                                target: Some(1),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Switch {
                                targets: vec![2, 3],
                                is_coroutine_entry_dispatch: false,
                                predicate_guard: None,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Panic {
                                unwind: Some(4),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 3,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockRelease {
                                guard_key: guard_main,
                                kind: LockKind::StdMutex,
                                target: Some(5),
                                is_cleanup: false,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 4,
                            is_cleanup: true,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::DropGlueCall {
                                callee_funcs: vec![1],
                                local: 10,
                                is_cleanup: true,
                                target: Some(6),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 5,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 6,
                            is_cleanup: true,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Unwind {
                                cleanup_target: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 1,
                    def_path: f_drop,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: false,
                    locals: vec![CirLocal {
                        idx: 2,
                        field: None,
                        var_name: None,
                        ty_str: ty_guard,
                        tag: Some(PrimitiveLocalTag::LockGuard {
                            kind: LockKind::StdMutex,
                            receiver: Some(drop_recv),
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
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::StdMutex,
                                guard_key: guard_drop,
                                receiver_key: drop_recv,
                                target: Some(1),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockRelease {
                                guard_key: guard_drop,
                                kind: LockKind::StdMutex,
                                target: Some(2),
                                is_cleanup: false,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
            ],
        };

        let net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        let (_states, has_dl) = simulate_net_reachable(&net, 5000);
        assert!(
            !has_dl,
            "panic/unwind/cleanup blocks are filtered during lowering so the normal lock-release path completes without deadlock"
        );
    }

    #[test]
    fn panic_unwind_cleanup_releases_lock_no_deadlock() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let f_worker = db.intern("worker");
        let ty_guard = db.intern("StdMutexGuard");
        let lock_key = AliasKey::new(1, 1);
        let guard_worker = AliasKey::new(1, 2);

        let prog = CirProgram {
            crate_name: "panic_unwind_ok".to_string(),
            entry_func: Some(0),
            pts: PointsToIndex::default(),
            embedded_specs: Vec::new(),
            funcs: vec![
                CirFunc {
                    id: 0,
                    def_path: f_main,
                    is_coroutine: false,
                    is_entry: true,
                    is_concurrent_root: true,
                    locals: Vec::new(),
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Spawn {
                                kind: SpawnKind::OsThread,
                                callee_func: Some(1),
                                handle_local: Some(AliasKey::new(0, 1)),
                                vec_root_local: None,
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Join {
                                kind: SpawnKind::OsThread,
                                handle_key: Some(AliasKey::new(0, 1)),
                                matching_callees: vec![1],
                                ordered_fallback: false,
                                vec_root_local: None,
                                target: Some(2),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 1,
                    def_path: f_worker,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: false,
                    locals: vec![CirLocal {
                        idx: 2,
                        field: None,
                        var_name: None,
                        ty_str: ty_guard,
                        tag: Some(PrimitiveLocalTag::LockGuard {
                            kind: LockKind::StdMutex,
                            receiver: Some(lock_key),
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
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::StdMutex,
                                guard_key: guard_worker,
                                receiver_key: lock_key,
                                target: Some(1),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Switch {
                                targets: vec![2, 4],
                                is_coroutine_entry_dispatch: false,
                                predicate_guard: None,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Panic {
                                unwind: Some(3),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 3,
                            is_cleanup: true,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Unwind {
                                cleanup_target: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 4,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockRelease {
                                guard_key: guard_worker,
                                kind: LockKind::StdMutex,
                                target: Some(5),
                                is_cleanup: false,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 5,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
            ],
        };

        let net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        let (_states, has_dl) = simulate_net_reachable(&net, 5000);
        assert!(
            !has_dl,
            "filtered panic/unwind branch must leave normal release path deadlock-free"
        );
    }

    #[test]
    fn multi_target_may_alias_lock_nondeterministic_deadlock() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let f_t1 = db.intern("t1");
        let f_t2 = db.intern("t2");
        let ty_guard = db.intern("StdMutexGuard");

        // Three distinct mutex allocations: seg_a = 1, seg_b = 2, holder = 3.
        // t1's dynamic receiver aliases {1, 2} (without its guard being pre-mapped
        // in `lock_guard_to_resource` to test multi-target lookup fallback).
        let r_a = AliasKey::new(0, 1);
        let r_b = AliasKey::new(0, 2);
        let r_h = AliasKey::new(0, 3);
        let r_t1_dyn = AliasKey::new(1, 10);
        let r_t1_h = AliasKey::new(1, 11);
        let r_t2_h = AliasKey::new(2, 11);
        let r_t2_b = AliasKey::new(2, 12);

        let mut pts = PointsToIndex::default();
        let mut bm_a = RoaringBitmap::new();
        bm_a.insert(1);
        let mut bm_b = RoaringBitmap::new();
        bm_b.insert(2);
        let mut bm_h = RoaringBitmap::new();
        bm_h.insert(3);
        let mut bm_ab = RoaringBitmap::new();
        bm_ab.insert(1);
        bm_ab.insert(2);
        pts.insert_points_to(r_a, bm_a);
        pts.insert_points_to(r_b, bm_b.clone());
        pts.insert_points_to(r_h, bm_h.clone());
        pts.insert_points_to(r_t1_dyn, bm_ab);
        pts.insert_points_to(r_t1_h, bm_h.clone());
        pts.insert_points_to(r_t2_h, bm_h);
        pts.insert_points_to(r_t2_b, bm_b);

        let prog = CirProgram {
            crate_name: "multi_target_alias_dl".to_string(),
            entry_func: Some(0),
            pts,
            embedded_specs: Vec::new(),
            funcs: vec![
                CirFunc {
                    id: 0,
                    def_path: f_main,
                    is_coroutine: false,
                    is_entry: true,
                    is_concurrent_root: true,
                    locals: vec![
                        CirLocal {
                            idx: 1,
                            field: None,
                            var_name: None,
                            ty_str: ty_guard,
                            tag: Some(PrimitiveLocalTag::LockGuard {
                                kind: LockKind::StdMutex,
                                receiver: Some(r_a),
                                field: None,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                        CirLocal {
                            idx: 2,
                            field: None,
                            var_name: None,
                            ty_str: ty_guard,
                            tag: Some(PrimitiveLocalTag::LockGuard {
                                kind: LockKind::StdMutex,
                                receiver: Some(r_b),
                                field: None,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                        CirLocal {
                            idx: 3,
                            field: None,
                            var_name: None,
                            ty_str: ty_guard,
                            tag: Some(PrimitiveLocalTag::LockGuard {
                                kind: LockKind::StdMutex,
                                receiver: Some(r_h),
                                field: None,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                    ],
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Spawn {
                                kind: SpawnKind::OsThread,
                                callee_func: Some(1),
                                handle_local: None,
                                vec_root_local: None,
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Spawn {
                                kind: SpawnKind::OsThread,
                                callee_func: Some(2),
                                handle_local: None,
                                vec_root_local: None,
                                target: Some(2),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 1,
                    def_path: f_t1,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: false,
                    // Intentionally omit guard 20 from `locals` so `LockAcquire` uses
                    // multi-target `lock_receiver_lookup.find_matches` fallback across {1, 2}.
                    locals: Vec::new(),
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::StdMutex,
                                guard_key: AliasKey::new(1, 20),
                                receiver_key: r_t1_dyn,
                                target: Some(1),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::StdMutex,
                                guard_key: AliasKey::new(1, 21),
                                receiver_key: r_t1_h,
                                target: Some(2),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 2,
                    def_path: f_t2,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: false,
                    locals: Vec::new(),
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::StdMutex,
                                guard_key: AliasKey::new(2, 21),
                                receiver_key: r_t2_h,
                                target: Some(1),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::StdMutex,
                                guard_key: AliasKey::new(2, 22),
                                receiver_key: r_t2_b,
                                target: Some(2),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
            ],
        };

        let net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        let (_states, has_dl) = simulate_net_reachable(&net, 5000);
        assert!(
            has_dl,
            "multi-target may-alias receiver lookup must branch over all candidate locks including seg_b"
        );
    }

    fn build_rendezvous_program(both_send_first: bool) -> (CirProgram, DiagnosticDb) {
        use crate::ir::{ChannelEndpoint, ChannelKind};
        let db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let f_t1 = db.intern("commit_tx");
        let f_t2 = db.intern("flush_worker");
        let ty_tx = db.intern("SyncSender<u32>");
        let ty_rx = db.intern("Receiver<u32>");
        let pk_req = db.intern("std_mpsc:req");
        let pk_ack = db.intern("std_mpsc:ack");

        let t1_blocks = vec![
            CirBlock {
                id: 0,
                is_cleanup: false,
                ops: Vec::new(),
                anchor: SourceAnchorId::NONE,
                term: CirTerminator::ChannelSend {
                    chan_key: AliasKey::new(1, 1),
                    pair_key: Some(pk_req),
                    target: Some(1),
                    anchor: SourceAnchorId::NONE,
                },
            },
            CirBlock {
                id: 1,
                is_cleanup: false,
                ops: Vec::new(),
                anchor: SourceAnchorId::NONE,
                term: CirTerminator::ChannelRecv {
                    chan_key: AliasKey::new(1, 2),
                    pair_key: Some(pk_ack),
                    target: Some(2),
                    eof_target: None,
                    anchor: SourceAnchorId::NONE,
                },
            },
            CirBlock {
                id: 2,
                is_cleanup: false,
                ops: Vec::new(),
                anchor: SourceAnchorId::NONE,
                term: CirTerminator::Return {
                    is_poll_pending: false,
                    suspend_resume_bb: None,
                    anchor: SourceAnchorId::NONE,
                },
            },
        ];

        let t2_blocks = if both_send_first {
            vec![
                CirBlock {
                    id: 0,
                    is_cleanup: false,
                    ops: Vec::new(),
                    anchor: SourceAnchorId::NONE,
                    term: CirTerminator::ChannelSend {
                        chan_key: AliasKey::new(2, 1),
                        pair_key: Some(pk_ack),
                        target: Some(1),
                        anchor: SourceAnchorId::NONE,
                    },
                },
                CirBlock {
                    id: 1,
                    is_cleanup: false,
                    ops: Vec::new(),
                    anchor: SourceAnchorId::NONE,
                    term: CirTerminator::ChannelRecv {
                        chan_key: AliasKey::new(2, 2),
                        pair_key: Some(pk_req),
                        target: Some(2),
                        eof_target: None,
                        anchor: SourceAnchorId::NONE,
                    },
                },
                CirBlock {
                    id: 2,
                    is_cleanup: false,
                    ops: Vec::new(),
                    anchor: SourceAnchorId::NONE,
                    term: CirTerminator::Return {
                        is_poll_pending: false,
                        suspend_resume_bb: None,
                        anchor: SourceAnchorId::NONE,
                    },
                },
            ]
        } else {
            vec![
                CirBlock {
                    id: 0,
                    is_cleanup: false,
                    ops: Vec::new(),
                    anchor: SourceAnchorId::NONE,
                    term: CirTerminator::ChannelRecv {
                        chan_key: AliasKey::new(2, 2),
                        pair_key: Some(pk_req),
                        target: Some(1),
                        eof_target: None,
                        anchor: SourceAnchorId::NONE,
                    },
                },
                CirBlock {
                    id: 1,
                    is_cleanup: false,
                    ops: Vec::new(),
                    anchor: SourceAnchorId::NONE,
                    term: CirTerminator::ChannelSend {
                        chan_key: AliasKey::new(2, 1),
                        pair_key: Some(pk_ack),
                        target: Some(2),
                        anchor: SourceAnchorId::NONE,
                    },
                },
                CirBlock {
                    id: 2,
                    is_cleanup: false,
                    ops: Vec::new(),
                    anchor: SourceAnchorId::NONE,
                    term: CirTerminator::Return {
                        is_poll_pending: false,
                        suspend_resume_bb: None,
                        anchor: SourceAnchorId::NONE,
                    },
                },
            ]
        };

        let prog = CirProgram {
            crate_name: "rendezvous_test".to_string(),
            entry_func: Some(0),
            pts: PointsToIndex::default(),
            embedded_specs: Vec::new(),
            funcs: vec![
                CirFunc {
                    id: 0,
                    def_path: f_main,
                    is_coroutine: false,
                    is_entry: true,
                    is_concurrent_root: true,
                    locals: vec![
                        CirLocal {
                            idx: 1,
                            field: None,
                            var_name: None,
                            ty_str: ty_tx,
                            tag: Some(PrimitiveLocalTag::ChannelEndpoint {
                                channel_kind: ChannelKind::StdSyncChannel { bound: 0 },
                                endpoint: ChannelEndpoint::Sender,
                                pair_key: pk_req,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                        CirLocal {
                            idx: 2,
                            field: None,
                            var_name: None,
                            ty_str: ty_rx,
                            tag: Some(PrimitiveLocalTag::ChannelEndpoint {
                                channel_kind: ChannelKind::StdSyncChannel { bound: 0 },
                                endpoint: ChannelEndpoint::Receiver,
                                pair_key: pk_req,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                        CirLocal {
                            idx: 3,
                            field: None,
                            var_name: None,
                            ty_str: ty_tx,
                            tag: Some(PrimitiveLocalTag::ChannelEndpoint {
                                channel_kind: ChannelKind::StdSyncChannel { bound: 0 },
                                endpoint: ChannelEndpoint::Sender,
                                pair_key: pk_ack,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                        CirLocal {
                            idx: 4,
                            field: None,
                            var_name: None,
                            ty_str: ty_rx,
                            tag: Some(PrimitiveLocalTag::ChannelEndpoint {
                                channel_kind: ChannelKind::StdSyncChannel { bound: 0 },
                                endpoint: ChannelEndpoint::Receiver,
                                pair_key: pk_ack,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                    ],
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Spawn {
                                kind: SpawnKind::OsThread,
                                callee_func: Some(1),
                                handle_local: None,
                                vec_root_local: None,
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Spawn {
                                kind: SpawnKind::OsThread,
                                callee_func: Some(2),
                                handle_local: None,
                                vec_root_local: None,
                                target: Some(2),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 1,
                    def_path: f_t1,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: false,
                    locals: Vec::new(),
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    blocks: t1_blocks,
                },
                CirFunc {
                    id: 2,
                    def_path: f_t2,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: false,
                    locals: Vec::new(),
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    blocks: t2_blocks,
                },
            ],
        };
        (prog, db)
    }

    #[test]
    fn rendezvous_zero_cap_channel_both_send_deadlocks() {
        let (prog, mut db) = build_rendezvous_program(true);
        let net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        let (_states, has_dl) = simulate_net_reachable(&net, 5000);
        assert!(
            has_dl,
            "two threads blocking in send() before recv() on sync_channel(0) must deadlock"
        );
    }

    #[test]
    fn rendezvous_zero_cap_channel_send_recv_ok() {
        let (prog, mut db) = build_rendezvous_program(false);
        let net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        let (_states, has_dl) = simulate_net_reachable(&net, 5000);
        assert!(
            !has_dl,
            "paired send/recv handshake on sync_channel(0) must complete without deadlock"
        );
    }

    #[test]
    fn once_call_reentrant_closure_deadlocks() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let f_get = db.intern("get_config");
        let f_init = db.intern("init_config");
        let ty_once = db.intern("std::sync::Once");
        let once_key = AliasKey::new(1, 1);

        let prog = CirProgram {
            crate_name: "once_reentrant_dl".to_string(),
            entry_func: Some(0),
            pts: PointsToIndex::default(),
            embedded_specs: Vec::new(),
            funcs: vec![
                CirFunc {
                    id: 0,
                    def_path: f_main,
                    is_coroutine: false,
                    is_entry: true,
                    is_concurrent_root: true,
                    locals: Vec::new(),
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Call {
                                callee_funcs: vec![1],
                                callee_name: f_get,
                                target: Some(1),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 1,
                    def_path: f_get,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: false,
                    locals: vec![CirLocal {
                        idx: 1,
                        field: None,
                        var_name: None,
                        ty_str: ty_once,
                        tag: Some(PrimitiveLocalTag::OnceCell),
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
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::OnceCall {
                                once_key,
                                init_func: Some(2),
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 2,
                    def_path: f_init,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: false,
                    locals: Vec::new(),
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::OnceCall {
                                once_key,
                                init_func: None,
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
            ],
        };

        let net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        let (_states, has_dl) = simulate_net_reachable(&net, 5000);
        assert!(
            has_dl,
            "re-entrant Once::call_once inside its own init closure must deadlock"
        );
    }

    #[test]
    fn once_call_non_reentrant_closure_ok() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let f_get1 = db.intern("get_a");
        let f_get2 = db.intern("get_b");
        let f_init = db.intern("init_config");
        let ty_once = db.intern("std::sync::Once");
        let ok1 = AliasKey::new(1, 1);
        let ok2 = AliasKey::new(2, 1);
        let mut pts = PointsToIndex::default();
        let mut bm = RoaringBitmap::new();
        bm.insert(7);
        pts.insert_points_to(ok1, bm.clone());
        pts.insert_points_to(ok2, bm);

        let prog = CirProgram {
            crate_name: "once_ok".to_string(),
            entry_func: Some(0),
            pts,
            embedded_specs: Vec::new(),
            funcs: vec![
                CirFunc {
                    id: 0,
                    def_path: f_main,
                    is_coroutine: false,
                    is_entry: true,
                    is_concurrent_root: true,
                    locals: Vec::new(),
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Spawn {
                                kind: SpawnKind::OsThread,
                                callee_func: Some(1),
                                handle_local: None,
                                vec_root_local: None,
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Spawn {
                                kind: SpawnKind::OsThread,
                                callee_func: Some(2),
                                handle_local: None,
                                vec_root_local: None,
                                target: Some(2),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 1,
                    def_path: f_get1,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: false,
                    locals: vec![CirLocal {
                        idx: 1,
                        field: None,
                        var_name: None,
                        ty_str: ty_once,
                        tag: Some(PrimitiveLocalTag::OnceCell),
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
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::OnceCall {
                                once_key: ok1,
                                init_func: Some(3),
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 2,
                    def_path: f_get2,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: false,
                    locals: vec![CirLocal {
                        idx: 1,
                        field: None,
                        var_name: None,
                        ty_str: ty_once,
                        tag: Some(PrimitiveLocalTag::OnceCell),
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
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::OnceCall {
                                once_key: ok2,
                                init_func: Some(3),
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 3,
                    def_path: f_init,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: false,
                    locals: Vec::new(),
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    blocks: vec![CirBlock {
                        id: 0,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Return {
                            is_poll_pending: false,
                            suspend_resume_bb: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    }],
                },
            ],
        };

        let net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        let (_states, has_dl) = simulate_net_reachable(&net, 5000);
        assert!(
            !has_dl,
            "non-reentrant concurrent Once::call_once must complete without deadlock"
        );
    }

    fn build_barrier_program(worker_b_may_exit_early: bool) -> (CirProgram, DiagnosticDb) {
        let db_init = || {
            let db = DiagnosticDb::new();
            let f_main = db.intern("main");
            let f_a = db.intern("phase_worker_a");
            let f_b = db.intern("phase_worker_b");
            let ty_bar = db.intern("std::sync::Barrier");
            (db, f_main, f_a, f_b, ty_bar)
        };
        let (db, f_main, f_a, f_b, ty_bar) = db_init();
        let bar_main = AliasKey::new(0, 1);
        let bar_a = AliasKey::new(1, 1);
        let bar_b = AliasKey::new(2, 1);
        let mut pts = PointsToIndex::default();
        let mut bm = RoaringBitmap::new();
        bm.insert(42);
        pts.insert_points_to(bar_main, bm.clone());
        pts.insert_points_to(bar_a, bm.clone());
        pts.insert_points_to(bar_b, bm);

        let b_blocks = if worker_b_may_exit_early {
            vec![
                CirBlock {
                    id: 0,
                    is_cleanup: false,
                    ops: Vec::new(),
                    anchor: SourceAnchorId::NONE,
                    term: CirTerminator::BarrierWait {
                        barrier_key: bar_b,
                        parties: 2,
                        target: Some(1),
                        anchor: SourceAnchorId::NONE,
                    },
                },
                CirBlock {
                    id: 1,
                    is_cleanup: false,
                    ops: Vec::new(),
                    anchor: SourceAnchorId::NONE,
                    term: CirTerminator::Switch {
                        targets: vec![2, 3],
                        is_coroutine_entry_dispatch: false,
                        predicate_guard: None,
                    },
                },
                CirBlock {
                    id: 2,
                    is_cleanup: false,
                    ops: Vec::new(),
                    anchor: SourceAnchorId::NONE,
                    term: CirTerminator::Return {
                        is_poll_pending: false,
                        suspend_resume_bb: None,
                        anchor: SourceAnchorId::NONE,
                    },
                },
                CirBlock {
                    id: 3,
                    is_cleanup: false,
                    ops: Vec::new(),
                    anchor: SourceAnchorId::NONE,
                    term: CirTerminator::BarrierWait {
                        barrier_key: bar_b,
                        parties: 2,
                        target: Some(4),
                        anchor: SourceAnchorId::NONE,
                    },
                },
                CirBlock {
                    id: 4,
                    is_cleanup: false,
                    ops: Vec::new(),
                    anchor: SourceAnchorId::NONE,
                    term: CirTerminator::Return {
                        is_poll_pending: false,
                        suspend_resume_bb: None,
                        anchor: SourceAnchorId::NONE,
                    },
                },
            ]
        } else {
            vec![
                CirBlock {
                    id: 0,
                    is_cleanup: false,
                    ops: Vec::new(),
                    anchor: SourceAnchorId::NONE,
                    term: CirTerminator::BarrierWait {
                        barrier_key: bar_b,
                        parties: 2,
                        target: Some(1),
                        anchor: SourceAnchorId::NONE,
                    },
                },
                CirBlock {
                    id: 1,
                    is_cleanup: false,
                    ops: Vec::new(),
                    anchor: SourceAnchorId::NONE,
                    term: CirTerminator::BarrierWait {
                        barrier_key: bar_b,
                        parties: 2,
                        target: Some(2),
                        anchor: SourceAnchorId::NONE,
                    },
                },
                CirBlock {
                    id: 2,
                    is_cleanup: false,
                    ops: Vec::new(),
                    anchor: SourceAnchorId::NONE,
                    term: CirTerminator::Return {
                        is_poll_pending: false,
                        suspend_resume_bb: None,
                        anchor: SourceAnchorId::NONE,
                    },
                },
            ]
        };

        let prog = CirProgram {
            crate_name: "barrier_multiphase".to_string(),
            entry_func: Some(0),
            pts,
            embedded_specs: Vec::new(),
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
                        var_name: None,
                        ty_str: ty_bar,
                        tag: Some(PrimitiveLocalTag::Barrier { parties: Some(2) }),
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
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Spawn {
                                kind: SpawnKind::OsThread,
                                callee_func: Some(1),
                                handle_local: None,
                                vec_root_local: None,
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Spawn {
                                kind: SpawnKind::OsThread,
                                callee_func: Some(2),
                                handle_local: None,
                                vec_root_local: None,
                                target: Some(2),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 1,
                    def_path: f_a,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: false,
                    locals: vec![CirLocal {
                        idx: 1,
                        field: None,
                        var_name: None,
                        ty_str: ty_bar,
                        tag: Some(PrimitiveLocalTag::Barrier { parties: Some(2) }),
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
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::BarrierWait {
                                barrier_key: bar_a,
                                parties: 2,
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::BarrierWait {
                                barrier_key: bar_a,
                                parties: 2,
                                target: Some(2),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 2,
                    def_path: f_b,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: false,
                    locals: vec![CirLocal {
                        idx: 1,
                        field: None,
                        var_name: None,
                        ty_str: ty_bar,
                        tag: Some(PrimitiveLocalTag::Barrier { parties: Some(2) }),
                        anchor: SourceAnchorId::NONE,
                    }],
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    blocks: b_blocks,
                },
            ],
        };
        (prog, db)
    }

    #[test]
    fn barrier_multi_phase_early_exit_deadlocks() {
        let (prog, mut db) = build_barrier_program(true);
        let net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        let (_states, has_dl) = simulate_net_reachable(&net, 5000);
        assert!(
            has_dl,
            "lone thread waiting at phase 2 after peer early exit must deadlock"
        );
    }

    #[test]
    fn barrier_multi_phase_both_complete_ok() {
        let (prog, mut db) = build_barrier_program(false);
        let net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        let (_states, has_dl) = simulate_net_reachable(&net, 5000);
        assert!(
            !has_dl,
            "two threads both completing two barrier phases must not deadlock"
        );
    }

    #[test]
    fn async_timeout_cancels_inner_with_uncommitted_effect_and_releases_lock() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("handle_session");
        let f_inner = db.intern("read_framed_message");
        let ty_guard = db.intern("tokio::sync::MutexGuard<u32>");
        let ty_atomic = db.intern("AtomicUsize");
        let lock_key = AliasKey::new(1, 1);
        let guard_key = AliasKey::new(1, 2);
        let atomic_key = AliasKey::new(1, 3);

        let prog = CirProgram {
            crate_name: "timeout_cancel_safety".to_string(),
            entry_func: Some(0),
            pts: PointsToIndex::default(),
            embedded_specs: Vec::new(),
            funcs: vec![
                CirFunc {
                    id: 0,
                    def_path: f_main,
                    is_coroutine: true,
                    is_entry: true,
                    is_concurrent_root: true,
                    locals: Vec::new(),
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::AsyncTimeout {
                                inner_func: Some(1),
                                duration_ns: Some(10_000_000),
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 1,
                    def_path: f_inner,
                    is_coroutine: true,
                    is_entry: false,
                    is_concurrent_root: false,
                    locals: vec![
                        CirLocal {
                            idx: 2,
                            field: None,
                            var_name: None,
                            ty_str: ty_guard,
                            tag: Some(PrimitiveLocalTag::LockGuard {
                                kind: LockKind::TokioMutex,
                                receiver: Some(lock_key),
                                field: None,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                        CirLocal {
                            idx: 3,
                            field: None,
                            var_name: None,
                            ty_str: ty_atomic,
                            tag: Some(PrimitiveLocalTag::Atomic),
                            anchor: SourceAnchorId::NONE,
                        },
                    ],
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::TokioMutex,
                                guard_key,
                                receiver_key: lock_key,
                                target: Some(1),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::AtomicAccess {
                                atomic_key,
                                op: crate::ir::AtomicOpKind::Rmw,
                                ord: crate::ir::AtomicOrd::SeqCst,
                                target: Some(2),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::AsyncTimerWait {
                                duration_ns: Some(5_000_000),
                                is_periodic: false,
                                target: Some(3),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 3,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockRelease {
                                guard_key,
                                kind: LockKind::TokioMutex,
                                target: Some(4),
                                is_cleanup: false,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 4,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
            ],
        };

        let net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        let eff_place = net
            .places()
            .iter()
            .find_map(|p| match p.label.role {
                crate::ir::PlaceRoleKind::UncommittedEffect { unit, .. } => {
                    Some((crate::ir::PlaceId(p.id.index() as u32), unit))
                }
                _ => None,
            })
            .expect("AsyncTimeout inner coroutine must receive an UncommittedEffect place");
        let cancel_t = net
            .transitions()
            .iter()
            .find(|t| match &t.label.action {
                crate::ir::SemanticAction::SelectWinCancel {
                    cancelled_units, ..
                } => cancelled_units.contains(&eff_place.1),
                _ => false,
            })
            .expect("AsyncTimeout must emit a SelectWinCancel transition cancelling inner_func");
        assert!(
            net.arcs_of_trans(crate::ir::TransId(cancel_t.id.index() as u32))
                .any(|a| a.place == eff_place.0 && matches!(a.kind, crate::ir::NetArcKind::Reset)),
            "SelectWinCancel transition must reset the inner UncommittedEffect place"
        );
        let (_states, has_dl) = simulate_net_reachable(&net, 5000);
        assert!(
            !has_dl,
            "mid-flight AsyncTimeout cancellation must deterministically release held mutex"
        );
    }

    #[test]
    fn multi_target_may_alias_lock_acquire_and_release_no_leak() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let f_t1 = db.intern("t1");
        let f_t2 = db.intern("t2");
        let ty_guard = db.intern("std::sync::MutexGuard<u32>");
        let r_a = AliasKey::new(0, 1);
        let r_b = AliasKey::new(0, 2);
        let r_t1_dyn = AliasKey::new(1, 10);
        let r_t2_a = AliasKey::new(2, 10);
        let r_t2_b = AliasKey::new(2, 11);

        let mut pts = PointsToIndex::default();
        let mut bm_a = RoaringBitmap::new();
        bm_a.insert(1);
        let mut bm_b = RoaringBitmap::new();
        bm_b.insert(2);
        let mut bm_ab = RoaringBitmap::new();
        bm_ab.insert(1);
        bm_ab.insert(2);
        pts.insert_points_to(r_a, bm_a.clone());
        pts.insert_points_to(r_b, bm_b.clone());
        pts.insert_points_to(r_t1_dyn, bm_ab);
        pts.insert_points_to(r_t2_a, bm_a);
        pts.insert_points_to(r_t2_b, bm_b);

        let prog = CirProgram {
            crate_name: "multi_target_release_ok".to_string(),
            entry_func: Some(0),
            pts,
            embedded_specs: Vec::new(),
            funcs: vec![
                CirFunc {
                    id: 0,
                    def_path: f_main,
                    is_coroutine: false,
                    is_entry: true,
                    is_concurrent_root: true,
                    locals: vec![
                        CirLocal {
                            idx: 1,
                            field: None,
                            var_name: None,
                            ty_str: ty_guard,
                            tag: Some(PrimitiveLocalTag::LockGuard {
                                kind: LockKind::StdMutex,
                                receiver: Some(r_a),
                                field: None,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                        CirLocal {
                            idx: 2,
                            field: None,
                            var_name: None,
                            ty_str: ty_guard,
                            tag: Some(PrimitiveLocalTag::LockGuard {
                                kind: LockKind::StdMutex,
                                receiver: Some(r_b),
                                field: None,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                    ],
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Spawn {
                                kind: SpawnKind::OsThread,
                                callee_func: Some(1),
                                handle_local: None,
                                vec_root_local: None,
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Spawn {
                                kind: SpawnKind::OsThread,
                                callee_func: Some(2),
                                handle_local: None,
                                vec_root_local: None,
                                target: Some(2),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 1,
                    def_path: f_t1,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: false,
                    locals: Vec::new(),
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::StdMutex,
                                guard_key: AliasKey::new(1, 20),
                                receiver_key: r_t1_dyn,
                                target: Some(1),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockRelease {
                                guard_key: AliasKey::new(1, 20),
                                kind: LockKind::StdMutex,
                                target: Some(2),
                                is_cleanup: false,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 2,
                    def_path: f_t2,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: false,
                    locals: Vec::new(),
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::StdMutex,
                                guard_key: AliasKey::new(2, 20),
                                receiver_key: r_t2_a,
                                target: Some(1),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockRelease {
                                guard_key: AliasKey::new(2, 20),
                                kind: LockKind::StdMutex,
                                target: Some(2),
                                is_cleanup: false,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::StdMutex,
                                guard_key: AliasKey::new(2, 21),
                                receiver_key: r_t2_b,
                                target: Some(3),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 3,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockRelease {
                                guard_key: AliasKey::new(2, 21),
                                kind: LockKind::StdMutex,
                                target: Some(4),
                                is_cleanup: false,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 4,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
            ],
        };
        let net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        let (_states, has_dl) = simulate_net_reachable(&net, 5000);
        assert!(
            !has_dl,
            "multi-target may-alias lock acquire + release must return the exact acquired token without leaking"
        );
    }

    #[test]
    fn bounded_channel_closed_receiver_unblocks_waiting_sender() {
        use crate::ir::{ChannelEndpoint, ChannelKind};
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let f_send = db.intern("producer");
        let ty_tx = db.intern("Sender<u32>");
        let ty_rx = db.intern("Receiver<u32>");
        let pk = db.intern("tokio_mpsc:u32");
        let prog = CirProgram {
            crate_name: "closed_chan_unblocks".to_string(),
            entry_func: Some(0),
            pts: PointsToIndex::default(),
            embedded_specs: Vec::new(),
            funcs: vec![
                CirFunc {
                    id: 0,
                    def_path: f_main,
                    is_coroutine: false,
                    is_entry: true,
                    is_concurrent_root: true,
                    locals: vec![
                        CirLocal {
                            idx: 1,
                            field: None,
                            var_name: None,
                            ty_str: ty_tx,
                            tag: Some(PrimitiveLocalTag::ChannelEndpoint {
                                channel_kind: ChannelKind::TokioMpsc { bound: Some(1) },
                                endpoint: ChannelEndpoint::Sender,
                                pair_key: pk,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                        CirLocal {
                            idx: 2,
                            field: None,
                            var_name: None,
                            ty_str: ty_rx,
                            tag: Some(PrimitiveLocalTag::ChannelEndpoint {
                                channel_kind: ChannelKind::TokioMpsc { bound: Some(1) },
                                endpoint: ChannelEndpoint::Receiver,
                                pair_key: pk,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                    ],
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Spawn {
                                kind: SpawnKind::OsThread,
                                callee_func: Some(1),
                                handle_local: None,
                                vec_root_local: None,
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::ChannelClose {
                                chan_key: AliasKey::new(0, 2),
                                pair_key: Some(pk),
                                is_receiver: true,
                                target: Some(2),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 1,
                    def_path: f_send,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: false,
                    locals: Vec::new(),
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::ChannelSend {
                                chan_key: AliasKey::new(1, 1),
                                pair_key: Some(pk),
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::ChannelSend {
                                chan_key: AliasKey::new(1, 1),
                                pair_key: Some(pk),
                                target: Some(2),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
            ],
        };
        let net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        let (_states, has_dl) = simulate_net_reachable(&net, 5000);
        assert!(
            !has_dl,
            "closing receiver on full bounded channel must unblock waiting sender (Err(SendError))"
        );
    }

    #[test]
    fn rayon_join_callee_panic_unwind_does_not_deadlock() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("entry");
        let f_a = db.intern("may_panic");
        let f_b = db.intern("ok_fn");
        let prog = CirProgram {
            crate_name: "rayon_unwind_ok".to_string(),
            entry_func: Some(0),
            pts: PointsToIndex::default(),
            embedded_specs: Vec::new(),
            funcs: vec![
                CirFunc {
                    id: 0,
                    def_path: f_main,
                    is_coroutine: false,
                    is_entry: true,
                    is_concurrent_root: true,
                    locals: Vec::new(),
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::RayonJoin {
                                callees: vec![1, 2],
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 1,
                    def_path: f_a,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: false,
                    locals: Vec::new(),
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    blocks: vec![CirBlock {
                        id: 0,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Panic {
                            unwind: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    }],
                },
                CirFunc {
                    id: 2,
                    def_path: f_b,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: false,
                    locals: Vec::new(),
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    blocks: vec![CirBlock {
                        id: 0,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Return {
                            is_poll_pending: false,
                            suspend_resume_bb: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    }],
                },
            ],
        };
        let net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        let (_states, has_dl) = simulate_net_reachable(&net, 5000);
        assert!(
            !has_dl,
            "RayonJoin must accept callee clean panic unwind_end without deadlocking"
        );
    }

    #[test]
    fn select_post_final_await_atomic_store_is_cancel_safe() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let f_branch = db.intern("branch_post_await");
        let ty_atomic = db.intern("AtomicUsize");
        let atomic_key = AliasKey::new(1, 1);
        let prog = CirProgram {
            crate_name: "post_await_safe".to_string(),
            entry_func: Some(0),
            pts: PointsToIndex::default(),
            embedded_specs: Vec::new(),
            funcs: vec![
                CirFunc {
                    id: 0,
                    def_path: f_main,
                    is_coroutine: true,
                    is_entry: true,
                    is_concurrent_root: true,
                    locals: Vec::new(),
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::AsyncCombinator {
                                is_select: true,
                                branch_funcs: vec![1],
                                branches: vec![
                                    crate::ir::CirSelectBranch::Coroutine(1),
                                    crate::ir::CirSelectBranch::ExternalReady,
                                ],
                                degraded: false,
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 1,
                    def_path: f_branch,
                    is_coroutine: true,
                    is_entry: false,
                    is_concurrent_root: false,
                    locals: vec![CirLocal {
                        idx: 1,
                        field: None,
                        var_name: None,
                        ty_str: ty_atomic,
                        tag: Some(PrimitiveLocalTag::Atomic),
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
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::AsyncTimerWait {
                                duration_ns: Some(1_000_000),
                                is_periodic: false,
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::AtomicAccess {
                                atomic_key,
                                op: crate::ir::AtomicOpKind::Store,
                                ord: crate::ir::AtomicOrd::SeqCst,
                                target: Some(2),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
            ],
        };
        let net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        assert!(
            !net.places()
                .iter()
                .any(|p| matches!(p.label.role, crate::ir::PlaceRoleKind::UncommittedEffect { .. })),
            "atomic store after the final .await must NOT emit UncommittedEffect"
        );
    }

    #[test]
    fn branch_may_alias_bridge_lock_does_not_collapse_disjoint_locks() {
        use crate::ir::ResourceKind;
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let ty_guard = db.intern("std::sync::MutexGuard<'_, i32>");

        let r_a = AliasKey::new(0, 1);
        let g_a = AliasKey::new(0, 2);
        let r_b = AliasKey::new(0, 3);
        let g_b = AliasKey::new(0, 4);
        let r_bridge = AliasKey::new(0, 5);
        let g_bridge = AliasKey::new(0, 6);

        let mut pts = PointsToIndex::default();
        let mut bm_a = RoaringBitmap::new();
        bm_a.insert(1);
        let mut bm_b = RoaringBitmap::new();
        bm_b.insert(2);
        let mut bm_bridge = RoaringBitmap::new();
        bm_bridge.insert(1);
        bm_bridge.insert(2);
        pts.insert_points_to(r_a, bm_a);
        pts.insert_points_to(r_b, bm_b);
        pts.insert_points_to(r_bridge, bm_bridge);

        let prog = CirProgram {
            crate_name: "bridge_lock_test".to_string(),
            entry_func: Some(0),
            pts,
            embedded_specs: Vec::new(),
            funcs: vec![CirFunc {
                id: 0,
                def_path: f_main,
                is_coroutine: false,
                is_entry: true,
                is_concurrent_root: false,
                locals: vec![
                    CirLocal {
                        idx: 2,
                        field: None,
                        var_name: None,
                        ty_str: ty_guard,
                        tag: Some(PrimitiveLocalTag::LockGuard {
                            kind: LockKind::StdMutex,
                            receiver: Some(r_a),
                            field: None,
                        }),
                        anchor: SourceAnchorId::NONE,
                    },
                    CirLocal {
                        idx: 4,
                        field: None,
                        var_name: None,
                        ty_str: ty_guard,
                        tag: Some(PrimitiveLocalTag::LockGuard {
                            kind: LockKind::StdMutex,
                            receiver: Some(r_b),
                            field: None,
                        }),
                        anchor: SourceAnchorId::NONE,
                    },
                    CirLocal {
                        idx: 6,
                        field: None,
                        var_name: None,
                        ty_str: ty_guard,
                        tag: Some(PrimitiveLocalTag::LockGuard {
                            kind: LockKind::StdMutex,
                            receiver: Some(r_bridge),
                            field: None,
                        }),
                        anchor: SourceAnchorId::NONE,
                    },
                ],
                projected_guards: Vec::new(),
                coroutine_drops: Vec::new(),
                predicates: Vec::new(),
                blocks: vec![
                    CirBlock {
                        id: 0,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::LockAcquire {
                            kind: LockKind::StdMutex,
                            guard_key: g_a,
                            receiver_key: r_a,
                            target: Some(1),
                            unwind: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 1,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::LockRelease {
                            kind: LockKind::StdMutex,
                            guard_key: g_a,
                            target: Some(2),
                            is_cleanup: false,
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 2,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::LockAcquire {
                            kind: LockKind::StdMutex,
                            guard_key: g_b,
                            receiver_key: r_b,
                            target: Some(3),
                            unwind: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 3,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::LockRelease {
                            kind: LockKind::StdMutex,
                            guard_key: g_b,
                            target: Some(4),
                            is_cleanup: false,
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 4,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::LockAcquire {
                            kind: LockKind::StdMutex,
                            guard_key: g_bridge,
                            receiver_key: r_bridge,
                            target: Some(5),
                            unwind: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 5,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::LockRelease {
                            kind: LockKind::StdMutex,
                            guard_key: g_bridge,
                            target: Some(6),
                            is_cleanup: false,
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 6,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Return {
                            is_poll_pending: false,
                            suspend_resume_bb: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                ],
            }],
        };

        let net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        let mutex_resources: Vec<_> = db
            .resources()
            .iter()
            .filter(|r| matches!(r.kind, ResourceKind::SyncMutex))
            .collect();
        assert_eq!(
            mutex_resources.len(),
            2,
            "bridge receiver with pts={{1,2}} must not collapse disjoint mutexes into 1 resource"
        );
        let bridge_enters: Vec<_> = net
            .transitions()
            .iter()
            .filter(|t| t.name.contains("bb4_lock_c"))
            .collect();
        assert_eq!(
            bridge_enters.len(),
            4,
            "expected two-step AcquireTry/AcquireEnter pairs for both candidate mutexes at bb4"
        );
        let bridge_releases: Vec<_> = net
            .transitions()
            .iter()
            .filter(|t| t.name.contains("bb5_unlock_c"))
            .collect();
        assert_eq!(
            bridge_releases.len(),
            2,
            "expected release transitions for both candidate mutexes at bb5"
        );
        let (states, has_dl) = simulate_net_reachable(&net, 5000);
        assert!(states > 0);
        assert!(
            !has_dl,
            "sequential acquire/release of disjoint locks and bridge lock must not deadlock"
        );
    }

    #[test]
    fn select_barrier_wait_cancellation_emits_uncommitted_effect_and_deadlocks_peer() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let f_peer = db.intern("peer_worker");
        let f_sel = db.intern("select_with_barrier");
        let ty_bar = db.intern("tokio::sync::Barrier");

        let bk_main = AliasKey::new(0, 1);
        let bk_peer = AliasKey::new(1, 1);
        let bk_sel = AliasKey::new(2, 1);

        let mut pts = PointsToIndex::default();
        let mut bm = roaring::RoaringBitmap::new();
        bm.insert(1);
        pts.insert_points_to(bk_main, bm.clone());
        pts.insert_points_to(bk_peer, bm.clone());
        pts.insert_points_to(bk_sel, bm);

        let prog = CirProgram {
            crate_name: "barrier_select_test".into(),
            entry_func: Some(0),
            pts,
            embedded_specs: Vec::new(),
            funcs: vec![
                CirFunc {
                    id: 0,
                    def_path: f_main,
                    is_coroutine: true,
                    is_entry: true,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: vec![CirLocal {
                        idx: 1,
                        field: None,
                        var_name: Some(db.intern("barrier")),
                        ty_str: ty_bar,
                        tag: Some(PrimitiveLocalTag::Barrier { parties: Some(2) }),
                        anchor: SourceAnchorId::NONE,
                    }],
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Spawn {
                                kind: SpawnKind::TokioTask,
                                callee_func: Some(1),
                                handle_local: None,
                                vec_root_local: None,
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Spawn {
                                kind: SpawnKind::TokioTask,
                                callee_func: Some(2),
                                handle_local: None,
                                vec_root_local: None,
                                target: Some(2),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Join {
                                kind: SpawnKind::TokioTask,
                                handle_key: None,
                                matching_callees: vec![1],
                                ordered_fallback: true,
                                vec_root_local: None,
                                target: Some(3),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 3,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Join {
                                kind: SpawnKind::TokioTask,
                                handle_key: None,
                                matching_callees: vec![2],
                                ordered_fallback: true,
                                vec_root_local: None,
                                target: Some(4),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 4,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 1,
                    def_path: f_peer,
                    is_coroutine: true,
                    is_entry: false,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: vec![CirLocal {
                        idx: 1,
                        field: None,
                        var_name: Some(db.intern("barrier")),
                        ty_str: ty_bar,
                        tag: Some(PrimitiveLocalTag::Barrier { parties: None }),
                        anchor: SourceAnchorId::NONE,
                    }],
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::BarrierWait {
                                barrier_key: bk_peer,
                                parties: 2,
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 2,
                    def_path: f_sel,
                    is_coroutine: true,
                    is_entry: false,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: vec![CirLocal {
                        idx: 1,
                        field: None,
                        var_name: Some(db.intern("barrier")),
                        ty_str: ty_bar,
                        tag: Some(PrimitiveLocalTag::Barrier { parties: None }),
                        anchor: SourceAnchorId::NONE,
                    }],
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::AsyncCombinator {
                                is_select: true,
                                branch_funcs: Vec::new(),
                                branches: vec![
                                    CirSelectBranch::BarrierWait {
                                        barrier_key: bk_sel,
                                        parties: 2,
                                    },
                                    CirSelectBranch::Timer {
                                        duration_ns: Some(1_000_000),
                                    },
                                ],
                                degraded: false,
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
            ],
        };

        let net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        assert!(
            net.places()
                .iter()
                .any(|p| matches!(p.label.role, crate::ir::PlaceRoleKind::UncommittedEffect { .. })),
            "BarrierWait arm inside select! must allocate an UncommittedEffect place for PN042"
        );
        assert!(
            net.transitions().iter().any(|t| matches!(
                &t.label.action,
                crate::ir::SemanticAction::SelectWinCancel { cancelled_units, .. } if !cancelled_units.is_empty()
            )),
            "Winning timer arm must cancel the BarrierWait branch unit via SelectWinCancel"
        );
        let (states, has_dl) = simulate_net_reachable(&net, 10_000);
        assert!(states > 0);
        assert!(
            has_dl,
            "Timer winning select! before Barrier trips must leave peer_worker stranded in deadlock"
        );
    }

    #[test]
    fn condvar_notify_one_is_ephemeral_and_double_notify_wakes_two_waiters() {
        use crate::ir::SpawnKind;

        let build_prog = |two_waiters: bool| {
            let db = DiagnosticDb::new();
            let f_main = db.intern("main");
            let f_w1 = db.intern("w1");
            let f_w2 = db.intern("w2");
            let ty_cv = db.intern("std::sync::Condvar");
            let ty_g = db.intern("std::sync::MutexGuard");

            let mut pts = PointsToIndex::default();
            let mut bm_cv = RoaringBitmap::new();
            bm_cv.insert(50);
            let mut bm_mtx = RoaringBitmap::new();
            bm_mtx.insert(60);

            for fid in [0u32, 1, 2] {
                pts.insert_points_to(AliasKey::new(fid, 1), bm_cv.clone());
                pts.insert_points_to(AliasKey::new(fid, 2), bm_mtx.clone());
            }

            let mk_waiter = |fid: u32, def_path: crate::ir::Spur| CirFunc {
                id: fid,
                def_path,
                is_coroutine: false,
                is_entry: false,
                is_concurrent_root: true,
                projected_guards: Vec::new(),
                coroutine_drops: Vec::new(),
                predicates: Vec::new(),
                locals: vec![
                    CirLocal {
                        idx: 1,
                        field: None,
                        var_name: Some(db.intern("cv")),
                        ty_str: ty_cv,
                        tag: Some(PrimitiveLocalTag::Condvar),
                        anchor: SourceAnchorId::NONE,
                    },
                    CirLocal {
                        idx: 3,
                        field: None,
                        var_name: Some(db.intern("g")),
                        ty_str: ty_g,
                        tag: Some(PrimitiveLocalTag::LockGuard {
                            kind: LockKind::StdMutex,
                            receiver: Some(AliasKey::new(fid, 2)),
                            field: None,
                        }),
                        anchor: SourceAnchorId::NONE,
                    },
                ],
                blocks: vec![
                    CirBlock {
                        id: 0,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::LockAcquire {
                            kind: LockKind::StdMutex,
                            guard_key: AliasKey::new(fid, 3),
                            receiver_key: AliasKey::new(fid, 2),
                            target: Some(1),
                            unwind: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 1,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::CondvarWait {
                            condvar_key: AliasKey::new(fid, 1),
                            guard_key: AliasKey::new(fid, 3),
                            target: Some(2),
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 2,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::LockRelease {
                            guard_key: AliasKey::new(fid, 3),
                            kind: LockKind::StdMutex,
                            target: Some(3),
                            is_cleanup: false,
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 3,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Return {
                            is_poll_pending: false,
                            suspend_resume_bb: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                ],
            };

            let main_blocks = if two_waiters {
                vec![
                    CirBlock {
                        id: 0,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Spawn {
                            kind: SpawnKind::OsThread,
                            callee_func: Some(1),
                            handle_local: None,
                            vec_root_local: None,
                            target: Some(1),
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 1,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Spawn {
                            kind: SpawnKind::OsThread,
                            callee_func: Some(2),
                            handle_local: None,
                            vec_root_local: None,
                            target: Some(2),
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 2,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::CondvarNotify {
                            condvar_key: AliasKey::new(0, 1),
                            notify_all: false,
                            target: Some(3),
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 3,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::CondvarNotify {
                            condvar_key: AliasKey::new(0, 1),
                            notify_all: false,
                            target: Some(4),
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 4,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Join {
                            kind: SpawnKind::OsThread,
                            handle_key: None,
                            matching_callees: vec![1],
                            ordered_fallback: true,
                            vec_root_local: None,
                            target: Some(5),
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 5,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Join {
                            kind: SpawnKind::OsThread,
                            handle_key: None,
                            matching_callees: vec![2],
                            ordered_fallback: true,
                            vec_root_local: None,
                            target: Some(6),
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 6,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Return {
                            is_poll_pending: false,
                            suspend_resume_bb: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                ]
            } else {
                vec![
                    CirBlock {
                        id: 0,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Spawn {
                            kind: SpawnKind::OsThread,
                            callee_func: Some(1),
                            handle_local: None,
                            vec_root_local: None,
                            target: Some(1),
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 1,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::CondvarNotify {
                            condvar_key: AliasKey::new(0, 1),
                            notify_all: false,
                            target: Some(2),
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 2,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Join {
                            kind: SpawnKind::OsThread,
                            handle_key: None,
                            matching_callees: vec![1],
                            ordered_fallback: true,
                            vec_root_local: None,
                            target: Some(3),
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 3,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Return {
                            is_poll_pending: false,
                            suspend_resume_bb: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                ]
            };

            let mut funcs = vec![
                CirFunc {
                    id: 0,
                    def_path: f_main,
                    is_coroutine: false,
                    is_entry: true,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: vec![CirLocal {
                        idx: 1,
                        field: None,
                        var_name: Some(db.intern("cv")),
                        ty_str: ty_cv,
                        tag: Some(PrimitiveLocalTag::Condvar),
                        anchor: SourceAnchorId::NONE,
                    }],
                    blocks: main_blocks,
                },
                mk_waiter(1, f_w1),
            ];
            if two_waiters {
                funcs.push(mk_waiter(2, f_w2));
            }
            let prog = CirProgram {
                crate_name: "condvar_notify_one_ephemeral".into(),
                entry_func: Some(0),
                pts,
                embedded_specs: Vec::new(),
                funcs,
            };
            (prog, db)
        };

        // 1. Single waiter racing against notify_one: must admit BOTH lost-wakeup
        // deadlock (notify fires before wait parks) AND clean completion (wait parks first).
        let (prog1, mut db1) = build_prog(false);
        let net1 = compile_cir_to_net(
            &prog1,
            &mut db1,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        let (_states1, has_dl1, can_finish1) = simulate_net_reachable_full(&net1, 10_000);
        assert!(
            has_dl1,
            "ephemeral Condvar::notify_one firing before wait must expose lost-wakeup deadlock"
        );
        assert!(
            can_finish1,
            "Condvar::notify_one firing after wait parks must still wake the waiter"
        );

        // 2. Two waiters + two notify_one calls: signal_p capacity >= 2 allows both
        // parked waiters to be woken by back-to-back notify_one calls and finish.
        let (prog2, mut db2) = build_prog(true);
        let net2 = compile_cir_to_net(
            &prog2,
            &mut db2,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        let (_states2, _has_dl2, can_finish2) = simulate_net_reachable_full(&net2, 20_000);
        assert!(
            can_finish2,
            "two notify_one calls after two waiters park must wake both waiters"
        );
    }

    #[test]
    fn summary_inline_leaf_and_graph_bridge_key_lock_releases_without_leak() {
        let run_case = |branching_helper: bool| {
            let mut db = DiagnosticDb::new();
            let f_main = db.intern("main");
            let f_helper = db.intern("lock_bridge_helper");
            let ty_g = db.intern("std::sync::MutexGuard<i32>");

            let r_a = AliasKey::new(0, 1);
            let g_a = AliasKey::new(0, 2);
            let r_b = AliasKey::new(0, 3);
            let g_b = AliasKey::new(0, 4);
            let r_bridge = AliasKey::new(1, 1);
            let g_bridge = AliasKey::new(1, 2);

            let mut pts = PointsToIndex::default();
            let mut bm_a = RoaringBitmap::new();
            bm_a.insert(1);
            let mut bm_b = RoaringBitmap::new();
            bm_b.insert(2);
            let mut bm_bridge = RoaringBitmap::new();
            bm_bridge.insert(1);
            bm_bridge.insert(2);
            pts.insert_points_to(r_a, bm_a);
            pts.insert_points_to(r_b, bm_b);
            pts.insert_points_to(r_bridge, bm_bridge);

            let helper_blocks = if branching_helper {
                vec![
                    CirBlock {
                        id: 0,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Switch {
                            targets: vec![1, 3],
                            is_coroutine_entry_dispatch: false,
                            predicate_guard: None,
                        },
                    },
                    CirBlock {
                        id: 1,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::LockAcquire {
                            kind: LockKind::StdMutex,
                            guard_key: g_bridge,
                            receiver_key: r_bridge,
                            target: Some(2),
                            unwind: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 2,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::LockRelease {
                            guard_key: g_bridge,
                            kind: LockKind::StdMutex,
                            target: Some(3),
                            is_cleanup: false,
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 3,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Return {
                            is_poll_pending: false,
                            suspend_resume_bb: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                ]
            } else {
                vec![
                    CirBlock {
                        id: 0,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::LockAcquire {
                            kind: LockKind::StdMutex,
                            guard_key: g_bridge,
                            receiver_key: r_bridge,
                            target: Some(1),
                            unwind: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 1,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::LockRelease {
                            guard_key: g_bridge,
                            kind: LockKind::StdMutex,
                            target: Some(2),
                            is_cleanup: false,
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 2,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Return {
                            is_poll_pending: false,
                            suspend_resume_bb: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                ]
            };

            let prog = CirProgram {
                crate_name: "summary_bridge_lock_test".into(),
                entry_func: Some(0),
                pts,
                embedded_specs: Vec::new(),
                funcs: vec![
                    CirFunc {
                        id: 0,
                        def_path: f_main,
                        is_coroutine: false,
                        is_entry: true,
                        is_concurrent_root: true,
                        projected_guards: Vec::new(),
                        coroutine_drops: Vec::new(),
                        predicates: Vec::new(),
                        locals: vec![
                            CirLocal {
                                idx: 2,
                                field: None,
                                var_name: Some(db.intern("ga")),
                                ty_str: ty_g,
                                tag: Some(PrimitiveLocalTag::LockGuard {
                                    kind: LockKind::StdMutex,
                                    receiver: Some(r_a),
                                    field: None,
                                }),
                                anchor: SourceAnchorId::NONE,
                            },
                            CirLocal {
                                idx: 4,
                                field: None,
                                var_name: Some(db.intern("gb")),
                                ty_str: ty_g,
                                tag: Some(PrimitiveLocalTag::LockGuard {
                                    kind: LockKind::StdMutex,
                                    receiver: Some(r_b),
                                    field: None,
                                }),
                                anchor: SourceAnchorId::NONE,
                            },
                        ],
                        blocks: vec![
                            // Call summarized helper twice, then acquire both locks A and B.
                            // If the inlined bridge release leaked a lock, acquiring A/B deadlocks!
                            CirBlock {
                                id: 0,
                                is_cleanup: false,
                                ops: Vec::new(),
                                anchor: SourceAnchorId::NONE,
                                term: CirTerminator::Call {
                                    callee_funcs: vec![1],
                                    callee_name: f_helper,
                                    target: Some(1),
                                    unwind: None,
                                    anchor: SourceAnchorId::NONE,
                                },
                            },
                            CirBlock {
                                id: 1,
                                is_cleanup: false,
                                ops: Vec::new(),
                                anchor: SourceAnchorId::NONE,
                                term: CirTerminator::LockAcquire {
                                    kind: LockKind::StdMutex,
                                    guard_key: g_a,
                                    receiver_key: r_a,
                                    target: Some(2),
                                    unwind: None,
                                    anchor: SourceAnchorId::NONE,
                                },
                            },
                            CirBlock {
                                id: 2,
                                is_cleanup: false,
                                ops: Vec::new(),
                                anchor: SourceAnchorId::NONE,
                                term: CirTerminator::LockRelease {
                                    guard_key: g_a,
                                    kind: LockKind::StdMutex,
                                    target: Some(3),
                                    is_cleanup: false,
                                    anchor: SourceAnchorId::NONE,
                                },
                            },
                            CirBlock {
                                id: 3,
                                is_cleanup: false,
                                ops: Vec::new(),
                                anchor: SourceAnchorId::NONE,
                                term: CirTerminator::LockAcquire {
                                    kind: LockKind::StdMutex,
                                    guard_key: g_b,
                                    receiver_key: r_b,
                                    target: Some(4),
                                    unwind: None,
                                    anchor: SourceAnchorId::NONE,
                                },
                            },
                            CirBlock {
                                id: 4,
                                is_cleanup: false,
                                ops: Vec::new(),
                                anchor: SourceAnchorId::NONE,
                                term: CirTerminator::LockRelease {
                                    guard_key: g_b,
                                    kind: LockKind::StdMutex,
                                    target: Some(5),
                                    is_cleanup: false,
                                    anchor: SourceAnchorId::NONE,
                                },
                            },
                            CirBlock {
                                id: 5,
                                is_cleanup: false,
                                ops: Vec::new(),
                                anchor: SourceAnchorId::NONE,
                                term: CirTerminator::Return {
                                    is_poll_pending: false,
                                    suspend_resume_bb: None,
                                    anchor: SourceAnchorId::NONE,
                                },
                            },
                        ],
                    },
                    CirFunc {
                        id: 1,
                        def_path: f_helper,
                        is_coroutine: false,
                        is_entry: false,
                        is_concurrent_root: true,
                        projected_guards: Vec::new(),
                        coroutine_drops: Vec::new(),
                        predicates: Vec::new(),
                        locals: vec![CirLocal {
                            idx: 2,
                            field: None,
                            var_name: Some(db.intern("g_bridge")),
                            ty_str: ty_g,
                            tag: Some(PrimitiveLocalTag::LockGuard {
                                kind: LockKind::StdMutex,
                                receiver: Some(r_bridge),
                                field: None,
                            }),
                            anchor: SourceAnchorId::NONE,
                        }],
                        blocks: helper_blocks,
                    },
                ],
            };

            let net = compile_cir_to_net(
                &prog,
                &mut db,
                &ModelRegistry::with_builtins(),
                &LowerOptions {
                    enable_modular_summaries: true,
                    ..LowerOptions::default()
                },
            );
            assert!(
                !net.transitions()
                    .iter()
                    .any(|t| t.name.contains("inline_noop") || t.name.contains("ig_noop")),
                "inlined bridge-key lock release must not fall back to noop (branching={branching_helper})"
            );
            let (_states, has_dl, can_finish) = simulate_net_reachable_full(&net, 10_000);
            assert!(
                !has_dl && can_finish,
                "inlined bridge-key lock must release cleanly without leaking (branching={branching_helper})"
            );
        };

        run_case(false); // InlineLeaf
        run_case(true); // InlineGraph
    }

    #[test]
    fn shared_mem_model_lowers_and_validates_cir_and_net() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let f_t1 = db.intern("worker");
        let ty_ptr = db.intern("*mut i32");
        let mut pts = PointsToIndex::default();
        let mut bm = RoaringBitmap::new();
        bm.insert(77);
        let k_main = AliasKey::new(0, 1);
        let k_t1 = AliasKey::new(1, 1);
        pts.insert_points_to(k_main, bm.clone());
        pts.insert_points_to(k_t1, bm);

        let prog = CirProgram {
            crate_name: "shared_mem_test".into(),
            entry_func: Some(0),
            pts,
            embedded_specs: Vec::new(),
            funcs: vec![
                CirFunc {
                    id: 0,
                    def_path: f_main,
                    is_coroutine: false,
                    is_entry: true,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: vec![CirLocal {
                        idx: 1,
                        field: None,
                        var_name: Some(db.intern("ptr")),
                        ty_str: ty_ptr,
                        tag: Some(PrimitiveLocalTag::RawPtrOrShared {
                            is_static_mut: false,
                        }),
                        anchor: SourceAnchorId::NONE,
                    }],
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Spawn {
                                kind: SpawnKind::OsThread,
                                callee_func: Some(1),
                                handle_local: None,
                                vec_root_local: None,
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: vec![crate::ir::CirStmtOp::SharedMemAccess {
                                alias: k_main,
                                is_write: true,
                                ty_name: ty_ptr,
                                bb: 1,
                                anchor: SourceAnchorId::NONE,
                            }],
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Join {
                                kind: SpawnKind::OsThread,
                                handle_key: None,
                                matching_callees: vec![1],
                                ordered_fallback: false,
                                vec_root_local: None,
                                target: Some(2),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 1,
                    def_path: f_t1,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: vec![CirLocal {
                        idx: 1,
                        field: None,
                        var_name: Some(db.intern("ptr")),
                        ty_str: ty_ptr,
                        tag: Some(PrimitiveLocalTag::RawPtrOrShared {
                            is_static_mut: false,
                        }),
                        anchor: SourceAnchorId::NONE,
                    }],
                    blocks: vec![CirBlock {
                        id: 0,
                        is_cleanup: false,
                        ops: vec![crate::ir::CirStmtOp::SharedMemAccess {
                            alias: k_t1,
                            is_write: false,
                            ty_name: ty_ptr,
                            bb: 0,
                            anchor: SourceAnchorId::NONE,
                        }],
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Return {
                            is_poll_pending: false,
                            suspend_resume_bb: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    }],
                },
            ],
        };

        assert!(crate::ir::validate_cir(&prog).is_empty());
        let net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        assert!(crate::ir::validate_net(&net, Some(&db)).is_empty());
        let shared_transitions: Vec<_> = net
            .transitions()
            .iter()
            .filter(|t| matches!(t.label.action, crate::ir::SemanticAction::SharedMem(_)))
            .collect();
        assert_eq!(shared_transitions.len(), 2);
        let (_states, has_dl, can_finish) = simulate_net_reachable_full(&net, 2_000);
        assert!(!has_dl && can_finish);
    }

    #[test]
    fn unresolved_primitive_emits_explicit_fallback_warning() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let prog = CirProgram {
            crate_name: "fallback_warn_test".into(),
            entry_func: Some(0),
            pts: PointsToIndex::default(),
            embedded_specs: Vec::new(),
            funcs: vec![CirFunc {
                id: 0,
                def_path: f_main,
                is_coroutine: false,
                is_entry: true,
                is_concurrent_root: true,
                locals: Vec::new(),
                projected_guards: Vec::new(),
                coroutine_drops: Vec::new(),
                predicates: Vec::new(),
                blocks: vec![
                    CirBlock {
                        id: 0,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::LockAcquire {
                            kind: LockKind::StdMutex,
                            receiver_key: AliasKey::new(0, 99),
                            guard_key: AliasKey::new(0, 100),
                            target: Some(1),
                            unwind: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 1,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Return {
                            is_poll_pending: false,
                            suspend_resume_bb: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                ],
            }],
        };

        assert!(crate::ir::validate_cir(&prog).is_empty());
        let net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        assert!(crate::ir::validate_net(&net, Some(&db)).is_empty());
        assert!(
            db.warnings().iter().any(|w| matches!(
                w,
                crate::ir::ApproximationWarning::UnresolvedPrimitiveFallback { terminator, .. }
                    if terminator == "LockAcquire"
            )),
            "expected UnresolvedPrimitiveFallback warning for unresolved LockAcquire, got {:?}",
            db.warnings()
        );
    }

    #[test]
    fn alias_unifier_separates_ssa_sites_and_nested_proj_paths() {
        let mut pts = PointsToIndex::default();
        let mut bm1 = RoaringBitmap::new();
        bm1.insert(1);
        let mut bm2 = RoaringBitmap::new();
        bm2.insert(2);

        // Two distinct SSA call sites of the same local `(0, 5)` with disjoint PTA allocs.
        let s1 = AliasKey::new(0, 5).with_site(1);
        let s2 = AliasKey::new(0, 5).with_site(4);
        pts.insert_points_to(s1, bm1);
        pts.insert_points_to(s2, bm2);

        let plan = alias_unifier::resolve_alloc_resources(&[s1, s2], &pts, true);
        assert_eq!(plan.resources.len(), 2);
        assert_eq!(plan.candidate_resources, vec![vec![0], vec![1]]);

        let mut lookup = alias_unifier::InvertedAliasLookup::default();
        lookup.insert_resource(&plan.resources[0].alloc_ids, &[s1], 100u32, &pts);
        lookup.insert_resource(&plan.resources[1].alloc_ids, &[s2], 200u32, &pts);
        assert_eq!(lookup.find_matches(&s1, &pts), vec![100u32]);
        assert_eq!(lookup.find_matches(&s2, &pts), vec![200u32]);
        // Querying a fresh third SSA site sharing alloc 2 must NOT match site 1 via `by_local`.
        let s3 = AliasKey::new(0, 5).with_site(9);
        let mut bm3 = RoaringBitmap::new();
        bm3.insert(2);
        pts.insert_points_to(s3, bm3);
        assert_eq!(lookup.find_matches(&s3, &pts), vec![200u32]);

        // Multi-level unknown-provenance fields `self.0.0` vs `self.1.0` stay disjoint,
        // and `ConstIndex(0)` vs `ConstIndex(1)` stay disjoint while `Index` overlaps both.
        let empty_pts = PointsToIndex::default();
        let left = AliasKey::with_proj(
            0,
            1,
            crate::ir::AliasPath::from_slice(&[crate::ir::AliasProj::Field(0), crate::ir::AliasProj::Field(0)]),
        );
        let right = AliasKey::with_proj(
            0,
            1,
            crate::ir::AliasPath::from_slice(&[crate::ir::AliasProj::Field(1), crate::ir::AliasProj::Field(0)]),
        );
        let nested_plan = alias_unifier::resolve_alloc_resources(&[left, right], &empty_pts, true);
        assert_eq!(nested_plan.resources.len(), 2);

        let arr0 = AliasKey::with_proj(0, 2, crate::ir::AliasPath::single(crate::ir::AliasProj::ConstIndex(0)));
        let arr1 = AliasKey::with_proj(0, 2, crate::ir::AliasPath::single(crate::ir::AliasProj::ConstIndex(1)));
        let arr_dyn = AliasKey::with_proj(0, 2, crate::ir::AliasPath::single(crate::ir::AliasProj::Index));
        let arr_plan = alias_unifier::resolve_alloc_resources(&[arr0, arr1, arr_dyn], &empty_pts, true);
        assert_eq!(arr_plan.resources.len(), 2);
        assert_eq!(arr_plan.candidate_resources[0], vec![0]);
        assert_eq!(arr_plan.candidate_resources[1], vec![1]);
        assert_eq!(arr_plan.candidate_resources[2], vec![0, 1]);

        // Whole-object `EMPTY` overlaps sibling fields `[Field(0)]` and `[Field(1)]`
        // non-transitively in BOTH unknown-provenance fallback and `type_param_groups`.
        let whole = AliasKey::new(0, 9);
        let f0 = AliasKey::with_field(0, 9, Some(0));
        let f1 = AliasKey::with_field(0, 9, Some(1));
        let unk_plan = alias_unifier::resolve_alloc_resources(&[whole, f0, f1], &empty_pts, false);
        assert_eq!(unk_plan.resources.len(), 2);
        assert_eq!(unk_plan.candidate_resources[0], vec![0, 1]);
        assert_eq!(unk_plan.candidate_resources[1], vec![0]);
        assert_eq!(unk_plan.candidate_resources[2], vec![1]);

        let mut tp_pts = PointsToIndex::default();
        let tp_whole = AliasKey::new(1, 1);
        let tp_f0 = AliasKey::with_field(2, 1, Some(0));
        let tp_f1 = AliasKey::with_field(3, 1, Some(1));
        tp_pts.insert_type_param_group(tp_whole, 42);
        tp_pts.insert_type_param_group(tp_f0, 42);
        tp_pts.insert_type_param_group(tp_f1, 42);
        let tp_plan =
            alias_unifier::resolve_alloc_resources(&[tp_whole, tp_f0, tp_f1], &tp_pts, false);
        assert_eq!(tp_plan.resources.len(), 2);
        assert_eq!(tp_plan.candidate_resources[0], vec![0, 1]);
        assert_eq!(tp_plan.candidate_resources[1], vec![0]);
        assert_eq!(tp_plan.candidate_resources[2], vec![1]);
    }

    #[test]
    fn select_timer_order_resets_contend_yield_wait_and_unparks_rwlock_writer() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let f_b0 = db.intern("writer_branch");
        let f_b1 = db.intern("fast_branch");
        let ty_rw_guard = db.intern("TokioRwLockWriteGuard");
        let ty_rd_guard = db.intern("TokioRwLockReadGuard");

        let mut pts = PointsToIndex::default();
        let mut bm_rw = RoaringBitmap::new();
        bm_rw.insert(1);
        let r_main = AliasKey::new(0, 1);
        let r_b0 = AliasKey::new(1, 1);
        pts.insert_points_to(r_main, bm_rw.clone());
        pts.insert_points_to(r_b0, bm_rw);

        let prog = CirProgram {
            crate_name: "select_timer_yield_reset".into(),
            entry_func: Some(0),
            pts,
            embedded_specs: Vec::new(),
            funcs: vec![
                // main holds read guard while running select!(writer_branch, fast_branch),
                // then releases read guard and acquires a fresh read guard (would deadlock
                // if WriterWaiting or _contend_yield_wait leaked!).
                CirFunc {
                    id: 0,
                    def_path: f_main,
                    is_coroutine: true,
                    is_entry: true,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: vec![
                        CirLocal {
                            idx: 2,
                            field: None,
                            var_name: None,
                            ty_str: ty_rd_guard,
                            tag: Some(PrimitiveLocalTag::LockGuard {
                                kind: LockKind::TokioRwLockRead,
                                receiver: Some(r_main),
                                field: None,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                        CirLocal {
                            idx: 3,
                            field: None,
                            var_name: None,
                            ty_str: ty_rd_guard,
                            tag: Some(PrimitiveLocalTag::LockGuard {
                                kind: LockKind::TokioRwLockRead,
                                receiver: Some(r_main),
                                field: None,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                    ],
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::TokioRwLockRead,
                                guard_key: AliasKey::new(0, 2),
                                receiver_key: r_main,
                                target: Some(1),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::AsyncCombinator {
                                is_select: true,
                                branch_funcs: vec![1, 2],
                                branches: vec![
                                    CirSelectBranch::Coroutine(1),
                                    CirSelectBranch::Coroutine(2),
                                ],
                                degraded: false,
                                target: Some(2),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockRelease {
                                guard_key: AliasKey::new(0, 2),
                                kind: LockKind::TokioRwLockRead,
                                target: Some(3),
                                is_cleanup: false,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 3,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::TokioRwLockRead,
                                guard_key: AliasKey::new(0, 3),
                                receiver_key: r_main,
                                target: Some(4),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 4,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockRelease {
                                guard_key: AliasKey::new(0, 3),
                                kind: LockKind::TokioRwLockRead,
                                target: Some(5),
                                is_cleanup: false,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 5,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                // writer_branch: sleep(10ms) -> write lock (contended! yields to _contend_yield_wait) -> unlock
                CirFunc {
                    id: 1,
                    def_path: f_b0,
                    is_coroutine: true,
                    is_entry: false,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: vec![CirLocal {
                        idx: 2,
                        field: None,
                        var_name: None,
                        ty_str: ty_rw_guard,
                        tag: Some(PrimitiveLocalTag::LockGuard {
                            kind: LockKind::TokioRwLockWrite,
                            receiver: Some(r_b0),
                            field: None,
                        }),
                        anchor: SourceAnchorId::NONE,
                    }],
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::AsyncTimerWait {
                                duration_ns: Some(10_000_000),
                                is_periodic: false,
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::TokioRwLockWrite,
                                guard_key: AliasKey::new(1, 2),
                                receiver_key: r_b0,
                                target: Some(2),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockRelease {
                                guard_key: AliasKey::new(1, 2),
                                kind: LockKind::TokioRwLockWrite,
                                target: Some(3),
                                is_cleanup: false,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 3,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                // fast_branch: returns immediately, cancelling writer_branch
                CirFunc {
                    id: 2,
                    def_path: f_b1,
                    is_coroutine: true,
                    is_entry: false,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: Vec::new(),
                    blocks: vec![CirBlock {
                        id: 0,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Return {
                            is_poll_pending: false,
                            suspend_resume_bb: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    }],
                },
            ],
        };

        assert!(crate::ir::validate_cir(&prog).is_empty());
        let opts = LowerOptions {
            timer_ordering: true,
            ..LowerOptions::default()
        };
        let net = compile_cir_to_net(&prog, &mut db, &ModelRegistry::with_builtins(), &opts);
        assert!(crate::ir::validate_net(&net, Some(&db)).is_empty());

        let yield_wait_p = crate::ir::PlaceId(
            net.places()
                .iter()
                .find(|p| p.name.contains("_contend_yield_wait"))
                .expect("expected _contend_yield_wait place under --timer-order")
                .id
                .index() as u32,
        );
        let b1_win_t = crate::ir::TransId(
            net.transitions()
                .iter()
                .find(|t| {
                    t.name.contains("select_win1")
                        && matches!(t.label.action, crate::ir::SemanticAction::SelectWinCancel { .. })
                })
                .expect("expected select_win1 SelectWinCancel transition")
                .id
                .index() as u32,
        );
        assert!(
            net.arcs_of_trans(b1_win_t)
                .any(|a| a.place == yield_wait_p && a.kind == NetArcKind::Reset),
            "SelectWinCancel must attach Reset to _contend_yield_wait created by finalize_timer_ordering"
        );

        let (_states, has_dl, all_done) = simulate_net_reachable_full(&net, 10_000);
        assert!(
            !has_dl && all_done,
            "cancelling contended writer under --timer-order must reset _contend_yield_wait and unpark WriterWaiting"
        );
    }

    #[test]
    fn select_and_timeout_propagate_transitive_cancelled_units_to_nested_async_callee() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let f_b0 = db.intern("outer_branch");
        let f_nested = db.intern("nested_async_callee");
        let f_b1 = db.intern("fast_branch");
        let io_lbl = db.intern("read_exact");

        let prog = CirProgram {
            crate_name: "transitive_cancel_units".into(),
            entry_func: Some(0),
            pts: PointsToIndex::default(),
            embedded_specs: Vec::new(),
            funcs: vec![
                CirFunc {
                    id: 0,
                    def_path: f_main,
                    is_coroutine: true,
                    is_entry: true,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: Vec::new(),
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::AsyncCombinator {
                                is_select: true,
                                branch_funcs: vec![1, 3],
                                branches: vec![
                                    CirSelectBranch::Coroutine(1),
                                    CirSelectBranch::Coroutine(3),
                                ],
                                degraded: false,
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 1,
                    def_path: f_b0,
                    is_coroutine: true,
                    is_entry: false,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: Vec::new(),
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Call {
                                callee_funcs: vec![2],
                                callee_name: f_nested,
                                target: Some(1),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 2,
                    def_path: f_nested,
                    is_coroutine: true,
                    is_entry: false,
                    is_concurrent_root: false,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: Vec::new(),
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::CancelUnsafeOp {
                                label: io_lbl,
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 3,
                    def_path: f_b1,
                    is_coroutine: true,
                    is_entry: false,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: Vec::new(),
                    blocks: vec![CirBlock {
                        id: 0,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Return {
                            is_poll_pending: false,
                            suspend_resume_bb: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    }],
                },
            ],
        };

        assert!(crate::ir::validate_cir(&prog).is_empty());
        let net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        assert!(crate::ir::validate_net(&net, Some(&db)).is_empty());

        let nested_unit = db
            .exec_units()
            .iter()
            .find(|u| u.name == "nested_async_callee")
            .expect("nested_async_callee unit")
            .id;
        let b0_unit = db
            .exec_units()
            .iter()
            .find(|u| u.name == "outer_branch")
            .expect("outer_branch unit")
            .id;

        let win1 = net
            .transitions()
            .iter()
            .find(|t| t.name.contains("select_win1"))
            .expect("select_win1 transition");
        match &win1.label.action {
            crate::ir::SemanticAction::SelectWinCancel {
                cancelled_units, ..
            } => {
                assert!(
                    cancelled_units.contains(&b0_unit),
                    "cancelled_units must include direct branch unit: {cancelled_units:?}"
                );
                assert!(
                    cancelled_units.contains(&nested_unit),
                    "cancelled_units must include transitive nested async callee unit: {cancelled_units:?}"
                );
            }
            other => panic!("expected SelectWinCancel, got {other:?}"),
        }
    }

    #[test]
    fn select_multi_target_notify_barrier_and_rwlock_write_cancel_without_deadlock() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let f_b0 = db.intern("multi_wait_branch");
        let f_b1 = db.intern("fast_branch");
        let ty_rw = db.intern("TokioRwLockWriteGuard");
        let ty_rd = db.intern("TokioRwLockReadGuard");
        let ty_notify = db.intern("TokioNotify");
        let ty_bar = db.intern("Barrier");

        let mut pts = PointsToIndex::default();
        let mut bm_rw0 = RoaringBitmap::new();
        bm_rw0.insert(1);
        let mut bm_rw1 = RoaringBitmap::new();
        bm_rw1.insert(2);
        let mut bm_rw_both = RoaringBitmap::new();
        bm_rw_both.insert(1);
        bm_rw_both.insert(2);

        let mut bm_n0 = RoaringBitmap::new();
        bm_n0.insert(11);
        let mut bm_n1 = RoaringBitmap::new();
        bm_n1.insert(12);
        let mut bm_n_both = RoaringBitmap::new();
        bm_n_both.insert(11);
        bm_n_both.insert(12);

        let mut bm_b0 = RoaringBitmap::new();
        bm_b0.insert(21);
        let mut bm_b1 = RoaringBitmap::new();
        bm_b1.insert(22);
        let mut bm_b_both = RoaringBitmap::new();
        bm_b_both.insert(21);
        bm_b_both.insert(22);

        // main declares distinct R0 and R1 for RwLock, Notify, and Barrier.
        let m_rw0 = AliasKey::new(0, 1);
        let m_rw1 = AliasKey::new(0, 2);
        let m_n0 = AliasKey::new(0, 3);
        let m_n1 = AliasKey::new(0, 4);
        let m_b0 = AliasKey::new(0, 5);
        let m_b1 = AliasKey::new(0, 6);
        pts.insert_points_to(m_rw0, bm_rw0);
        pts.insert_points_to(m_rw1, bm_rw1);
        pts.insert_points_to(m_n0, bm_n0);
        pts.insert_points_to(m_n1, bm_n1);
        pts.insert_points_to(m_b0, bm_b0);
        pts.insert_points_to(m_b1, bm_b1);

        // branch0 has may-alias bridge keys pointing to BOTH {R0, R1}!
        let b0_rw = AliasKey::new(1, 1);
        let b0_n = AliasKey::new(1, 2);
        let b0_b = AliasKey::new(1, 3);
        pts.insert_points_to(b0_rw, bm_rw_both);
        pts.insert_points_to(b0_n, bm_n_both);
        pts.insert_points_to(b0_b, bm_b_both);

        let prog = CirProgram {
            crate_name: "multi_target_select_cancel".into(),
            entry_func: Some(0),
            pts,
            embedded_specs: Vec::new(),
            funcs: vec![
                // main: holds read locks on rw0 & rw1, runs select!(b0, b1), releases rw0 & rw1,
                // then reacquires rw0 & rw1 read (deadlocks if WriterWaiting leaked on rw1!).
                CirFunc {
                    id: 0,
                    def_path: f_main,
                    is_coroutine: true,
                    is_entry: true,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: vec![
                        CirLocal {
                            idx: 3,
                            field: None,
                            var_name: None,
                            ty_str: ty_notify,
                            tag: Some(PrimitiveLocalTag::TokioNotify),
                            anchor: SourceAnchorId::NONE,
                        },
                        CirLocal {
                            idx: 4,
                            field: None,
                            var_name: None,
                            ty_str: ty_notify,
                            tag: Some(PrimitiveLocalTag::TokioNotify),
                            anchor: SourceAnchorId::NONE,
                        },
                        CirLocal {
                            idx: 5,
                            field: None,
                            var_name: None,
                            ty_str: ty_bar,
                            tag: Some(PrimitiveLocalTag::Barrier { parties: Some(2) }),
                            anchor: SourceAnchorId::NONE,
                        },
                        CirLocal {
                            idx: 6,
                            field: None,
                            var_name: None,
                            ty_str: ty_bar,
                            tag: Some(PrimitiveLocalTag::Barrier { parties: Some(2) }),
                            anchor: SourceAnchorId::NONE,
                        },
                        CirLocal {
                            idx: 10,
                            field: None,
                            var_name: None,
                            ty_str: ty_rd,
                            tag: Some(PrimitiveLocalTag::LockGuard {
                                kind: LockKind::TokioRwLockRead,
                                receiver: Some(m_rw0),
                                field: None,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                        CirLocal {
                            idx: 11,
                            field: None,
                            var_name: None,
                            ty_str: ty_rd,
                            tag: Some(PrimitiveLocalTag::LockGuard {
                                kind: LockKind::TokioRwLockRead,
                                receiver: Some(m_rw1),
                                field: None,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                        CirLocal {
                            idx: 12,
                            field: None,
                            var_name: None,
                            ty_str: ty_rd,
                            tag: Some(PrimitiveLocalTag::LockGuard {
                                kind: LockKind::TokioRwLockRead,
                                receiver: Some(m_rw1),
                                field: None,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                    ],
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::TokioRwLockRead,
                                guard_key: AliasKey::new(0, 10),
                                receiver_key: m_rw0,
                                target: Some(1),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::TokioRwLockRead,
                                guard_key: AliasKey::new(0, 11),
                                receiver_key: m_rw1,
                                target: Some(2),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::AsyncCombinator {
                                is_select: true,
                                branch_funcs: vec![1, 2],
                                branches: vec![
                                    CirSelectBranch::Coroutine(1),
                                    CirSelectBranch::Coroutine(2),
                                ],
                                degraded: false,
                                target: Some(3),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 3,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockRelease {
                                guard_key: AliasKey::new(0, 10),
                                kind: LockKind::TokioRwLockRead,
                                target: Some(4),
                                is_cleanup: false,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 4,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockRelease {
                                guard_key: AliasKey::new(0, 11),
                                kind: LockKind::TokioRwLockRead,
                                target: Some(5),
                                is_cleanup: false,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 5,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::TokioRwLockRead,
                                guard_key: AliasKey::new(0, 12),
                                receiver_key: m_rw1,
                                target: Some(6),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 6,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockRelease {
                                guard_key: AliasKey::new(0, 12),
                                kind: LockKind::TokioRwLockRead,
                                target: Some(7),
                                is_cleanup: false,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 7,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                // branch0: non-deterministically switches into multi-target TokioNotifyWait,
                // multi-target BarrierWait, or multi-target TokioRwLockWrite!
                CirFunc {
                    id: 1,
                    def_path: f_b0,
                    is_coroutine: true,
                    is_entry: false,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: vec![CirLocal {
                        idx: 10,
                        field: None,
                        var_name: None,
                        ty_str: ty_rw,
                        tag: Some(PrimitiveLocalTag::LockGuard {
                            kind: LockKind::TokioRwLockWrite,
                            receiver: Some(b0_rw),
                            field: None,
                        }),
                        anchor: SourceAnchorId::NONE,
                    }],
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Switch {
                                targets: vec![1, 2, 3],
                                is_coroutine_entry_dispatch: false,
                                predicate_guard: None,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::TokioNotifyWait {
                                notify_key: b0_n,
                                target: Some(4),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::BarrierWait {
                                barrier_key: b0_b,
                                parties: 2,
                                target: Some(4),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 3,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::TokioRwLockWrite,
                                guard_key: AliasKey::new(1, 10),
                                receiver_key: b0_rw,
                                target: Some(4),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 4,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 2,
                    def_path: f_b1,
                    is_coroutine: true,
                    is_entry: false,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: Vec::new(),
                    blocks: vec![CirBlock {
                        id: 0,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Return {
                            is_poll_pending: false,
                            suspend_resume_bb: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    }],
                },
            ],
        };

        assert!(crate::ir::validate_cir(&prog).is_empty());
        let net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        assert!(crate::ir::validate_net(&net, Some(&db)).is_empty());

        // Expect 2 ParkedWaiter places each for Notify, Barrier, and RwLockWrite (= 6 total).
        let parked_count = net
            .places()
            .iter()
            .filter(|p| matches!(p.label.role, crate::ir::PlaceRoleKind::ParkedWaiter { .. }))
            .count();
        assert_eq!(
            parked_count, 6,
            "multi-target Notify/Barrier/RwLockWrite in cancellable branch must allocate per-candidate ParkedWaiter places"
        );

        let (_states, has_dl, all_done) = simulate_net_reachable_full(&net, 50_000);
        assert!(
            !has_dl && all_done,
            "cancelling after parking on candidate R1 must unpark R1 cleanly without deadlocking on R0 or leaking WriterWaiting"
        );
    }

    #[test]
    fn select_and_timeout_panicking_branch_does_not_hang_and_propagates_can_unwind() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let f_mid_sel = db.intern("mid_select");
        let f_mid_to = db.intern("mid_timeout");
        let f_mid_ray = db.intern("mid_rayon");
        let f_panic = db.intern("panic_branch");
        let f_ok = db.intern("ok_branch");

        let prog = CirProgram {
            crate_name: "select_timeout_unwind".into(),
            entry_func: Some(0),
            pts: PointsToIndex::default(),
            embedded_specs: Vec::new(),
            funcs: vec![
                CirFunc {
                    id: 0,
                    def_path: f_main,
                    is_coroutine: true,
                    is_entry: true,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: Vec::new(),
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Call {
                                callee_funcs: vec![1],
                                callee_name: f_mid_sel,
                                target: Some(1),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Call {
                                callee_funcs: vec![2],
                                callee_name: f_mid_to,
                                target: Some(2),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Call {
                                callee_funcs: vec![3],
                                callee_name: f_mid_ray,
                                target: Some(3),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 3,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 1,
                    def_path: f_mid_sel,
                    is_coroutine: true,
                    is_entry: false,
                    is_concurrent_root: false,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: Vec::new(),
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::AsyncCombinator {
                                is_select: true,
                                branch_funcs: vec![4],
                                branches: vec![CirSelectBranch::Coroutine(4)],
                                degraded: false,
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 2,
                    def_path: f_mid_to,
                    is_coroutine: true,
                    is_entry: false,
                    is_concurrent_root: false,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: Vec::new(),
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::AsyncTimeout {
                                inner_func: Some(4),
                                duration_ns: Some(50_000_000),
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 3,
                    def_path: f_mid_ray,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: false,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: Vec::new(),
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::RayonJoin {
                                callees: vec![4, 5],
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 4,
                    def_path: f_panic,
                    is_coroutine: true,
                    is_entry: false,
                    is_concurrent_root: false,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: Vec::new(),
                    blocks: vec![CirBlock {
                        id: 0,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Panic {
                            unwind: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    }],
                },
                CirFunc {
                    id: 5,
                    def_path: f_ok,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: false,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: Vec::new(),
                    blocks: vec![CirBlock {
                        id: 0,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Return {
                            is_poll_pending: false,
                            suspend_resume_bb: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    }],
                },
            ],
        };

        assert!(crate::ir::validate_cir(&prog).is_empty());
        let net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        assert!(crate::ir::validate_net(&net, Some(&db)).is_empty());

        assert!(
            !net.places().iter().any(|p| p.name.ends_with("_unwind_end")),
            "filtered unwind/panic paths must not allocate *_unwind_end places"
        );

        let (_states, has_dl, all_done) = simulate_net_reachable_full(&net, 20_000);
        assert!(
            !has_dl && all_done,
            "filtered panic branch in select!/timeout/rayon must still complete cleanly without hanging"
        );
    }

    #[test]
    fn tokio_notify_one_wakes_multiple_parked_waiters_and_saturates_stored_permit() {
        let build = |signal_before_wait: bool| -> (CirProgram, DiagnosticDb) {
            let db = DiagnosticDb::new();
            let f_main = db.intern("main");
            let f_w1 = db.intern("w1");
            let f_w2 = db.intern("w2");
            let ty_notify = db.intern("TokioNotify");

            let mut pts = PointsToIndex::default();
            let mut bm = RoaringBitmap::new();
            bm.insert(1);
            let n0 = AliasKey::new(0, 1);
            let n1 = AliasKey::new(1, 1);
            let n2 = AliasKey::new(2, 1);
            pts.insert_points_to(n0, bm.clone());
            pts.insert_points_to(n1, bm.clone());
            pts.insert_points_to(n2, bm);

            let main_blocks = if signal_before_wait {
                // Signal twice BEFORE spawning waiters -> permit saturates at 1 -> 2nd waiter deadlocks!
                vec![
                    CirBlock {
                        id: 0,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::TokioNotifySignal {
                            notify_key: n0,
                            notify_all: false,
                            target: Some(1),
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 1,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::TokioNotifySignal {
                            notify_key: n0,
                            notify_all: false,
                            target: Some(2),
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 2,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Spawn {
                            kind: SpawnKind::TokioTask,
                            callee_func: Some(1),
                            handle_local: Some(AliasKey::new(0, 2)),
                            vec_root_local: None,
                            target: Some(3),
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 3,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Spawn {
                            kind: SpawnKind::TokioTask,
                            callee_func: Some(2),
                            handle_local: Some(AliasKey::new(0, 3)),
                            vec_root_local: None,
                            target: Some(4),
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 4,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Join {
                            kind: SpawnKind::TokioTask,
                            handle_key: Some(AliasKey::new(0, 2)),
                            matching_callees: vec![1],
                            ordered_fallback: false,
                            vec_root_local: None,
                            target: Some(5),
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 5,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Join {
                            kind: SpawnKind::TokioTask,
                            handle_key: Some(AliasKey::new(0, 3)),
                            matching_callees: vec![2],
                            ordered_fallback: false,
                            vec_root_local: None,
                            target: Some(6),
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 6,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Return {
                            is_poll_pending: false,
                            suspend_resume_bb: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                ]
            } else {
                // Spawn both waiters first; when both park, two notify_one() calls wake both!
                vec![
                    CirBlock {
                        id: 0,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Spawn {
                            kind: SpawnKind::TokioTask,
                            callee_func: Some(1),
                            handle_local: Some(AliasKey::new(0, 2)),
                            vec_root_local: None,
                            target: Some(1),
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 1,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Spawn {
                            kind: SpawnKind::TokioTask,
                            callee_func: Some(2),
                            handle_local: Some(AliasKey::new(0, 3)),
                            vec_root_local: None,
                            target: Some(2),
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 2,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::TokioNotifySignal {
                            notify_key: n0,
                            notify_all: false,
                            target: Some(3),
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 3,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::TokioNotifySignal {
                            notify_key: n0,
                            notify_all: false,
                            target: Some(4),
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 4,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Join {
                            kind: SpawnKind::TokioTask,
                            handle_key: Some(AliasKey::new(0, 2)),
                            matching_callees: vec![1],
                            ordered_fallback: false,
                            vec_root_local: None,
                            target: Some(5),
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 5,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Join {
                            kind: SpawnKind::TokioTask,
                            handle_key: Some(AliasKey::new(0, 3)),
                            matching_callees: vec![2],
                            ordered_fallback: false,
                            vec_root_local: None,
                            target: Some(6),
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 6,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Return {
                            is_poll_pending: false,
                            suspend_resume_bb: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                ]
            };

            let prog = CirProgram {
                crate_name: "notify_one_two_waiters".into(),
                entry_func: Some(0),
                pts,
                embedded_specs: Vec::new(),
                funcs: vec![
                    CirFunc {
                        id: 0,
                        def_path: f_main,
                        is_coroutine: true,
                        is_entry: true,
                        is_concurrent_root: true,
                        projected_guards: Vec::new(),
                        coroutine_drops: Vec::new(),
                        predicates: Vec::new(),
                        locals: vec![CirLocal {
                            idx: 1,
                            field: None,
                            var_name: None,
                            ty_str: ty_notify,
                            tag: Some(PrimitiveLocalTag::TokioNotify),
                            anchor: SourceAnchorId::NONE,
                        }],
                        blocks: main_blocks,
                    },
                    CirFunc {
                        id: 1,
                        def_path: f_w1,
                        is_coroutine: true,
                        is_entry: false,
                        is_concurrent_root: true,
                        projected_guards: Vec::new(),
                        coroutine_drops: Vec::new(),
                        predicates: Vec::new(),
                        locals: Vec::new(),
                        blocks: vec![
                            CirBlock {
                                id: 0,
                                is_cleanup: false,
                                ops: Vec::new(),
                                anchor: SourceAnchorId::NONE,
                                term: CirTerminator::TokioNotifyWait {
                                    notify_key: n1,
                                    target: Some(1),
                                    anchor: SourceAnchorId::NONE,
                                },
                            },
                            CirBlock {
                                id: 1,
                                is_cleanup: false,
                                ops: Vec::new(),
                                anchor: SourceAnchorId::NONE,
                                term: CirTerminator::Return {
                                    is_poll_pending: false,
                                    suspend_resume_bb: None,
                                    anchor: SourceAnchorId::NONE,
                                },
                            },
                        ],
                    },
                    CirFunc {
                        id: 2,
                        def_path: f_w2,
                        is_coroutine: true,
                        is_entry: false,
                        is_concurrent_root: true,
                        projected_guards: Vec::new(),
                        coroutine_drops: Vec::new(),
                        predicates: Vec::new(),
                        locals: Vec::new(),
                        blocks: vec![
                            CirBlock {
                                id: 0,
                                is_cleanup: false,
                                ops: Vec::new(),
                                anchor: SourceAnchorId::NONE,
                                term: CirTerminator::TokioNotifyWait {
                                    notify_key: n2,
                                    target: Some(1),
                                    anchor: SourceAnchorId::NONE,
                                },
                            },
                            CirBlock {
                                id: 1,
                                is_cleanup: false,
                                ops: Vec::new(),
                                anchor: SourceAnchorId::NONE,
                                term: CirTerminator::Return {
                                    is_poll_pending: false,
                                    suspend_resume_bb: None,
                                    anchor: SourceAnchorId::NONE,
                                },
                            },
                        ],
                    },
                ],
            };
            (prog, db)
        };

        // Case 1: Two notify_one() calls before any waiter parks -> saturates at 1 permit -> deadlock!
        let (prog_pre, mut db_pre) = build(true);
        let net_pre = compile_cir_to_net(
            &prog_pre,
            &mut db_pre,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        assert!(crate::ir::validate_net(&net_pre, Some(&db_pre)).is_empty());
        let (_s1, dl_pre, done_pre) = simulate_net_reachable_full(&net_pre, 20_000);
        assert!(
            dl_pre && !done_pre,
            "two notify_one() calls with 0 parked waiters must saturate at 1 stored permit"
        );

        // Case 2: Waiters can both park before the two notify_one() calls -> both wake cleanly!
        let (prog_conc, mut db_conc) = build(false);
        let net_conc = compile_cir_to_net(
            &prog_conc,
            &mut db_conc,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        assert!(crate::ir::validate_net(&net_conc, Some(&db_conc)).is_empty());
        let (_s2, _dl_conc, done_conc) = simulate_net_reachable_full(&net_conc, 20_000);
        assert!(
            done_conc,
            "two consecutive notify_one() calls while two waiters are parked must wake both waiters"
        );
    }

    #[test]
    fn duplicate_callees_in_scoped_thread_rayon_join_and_async_combinator_validate_cleanly() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let f_plain = db.intern("plain_worker");
        let f_unw = db.intern("unwind_worker");

        let prog = CirProgram {
            crate_name: "dup_callees".into(),
            entry_func: Some(0),
            pts: PointsToIndex::default(),
            embedded_specs: Vec::new(),
            funcs: vec![
                CirFunc {
                    id: 0,
                    def_path: f_main,
                    is_coroutine: true,
                    is_entry: true,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: Vec::new(),
                    blocks: vec![
                        // Two ScopedThread spawns of same non-unwinding callee `plain_worker`
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Spawn {
                                kind: SpawnKind::ScopedThread,
                                callee_func: Some(1),
                                handle_local: None,
                                vec_root_local: None,
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Spawn {
                                kind: SpawnKind::ScopedThread,
                                callee_func: Some(1),
                                handle_local: None,
                                vec_root_local: None,
                                target: Some(2),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        // Duplicate unwindable callees in RayonJoin
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::RayonJoin {
                                callees: vec![2, 2],
                                target: Some(3),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        // Duplicate unwindable branches in tokio::join!
                        CirBlock {
                            id: 3,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::AsyncCombinator {
                                is_select: false,
                                branch_funcs: vec![2, 2],
                                branches: vec![
                                    CirSelectBranch::Coroutine(2),
                                    CirSelectBranch::Coroutine(2),
                                ],
                                degraded: false,
                                target: Some(4),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        // Duplicate unwindable branches in tokio::select!
                        CirBlock {
                            id: 4,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::AsyncCombinator {
                                is_select: true,
                                branch_funcs: vec![2, 2],
                                branches: vec![
                                    CirSelectBranch::Coroutine(2),
                                    CirSelectBranch::Coroutine(2),
                                ],
                                degraded: false,
                                target: Some(5),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 5,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 1,
                    def_path: f_plain,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: Vec::new(),
                    blocks: vec![CirBlock {
                        id: 0,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Return {
                            is_poll_pending: false,
                            suspend_resume_bb: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    }],
                },
                CirFunc {
                    id: 2,
                    def_path: f_unw,
                    is_coroutine: true,
                    is_entry: false,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: Vec::new(),
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Switch {
                                targets: vec![1, 2],
                                is_coroutine_entry_dispatch: false,
                                predicate_guard: None,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Panic {
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
            ],
        };

        assert!(crate::ir::validate_cir(&prog).is_empty());
        let net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        assert!(
            crate::ir::validate_net(&net, Some(&db)).is_empty(),
            "duplicate callees must not produce Input(2)/Output(2) on 1-safe places"
        );
        let (_states, has_dl, all_done) = simulate_net_reachable_full(&net, 10_000);
        assert!(
            !has_dl && all_done,
            "duplicate callees in ScopedThread/RayonJoin/join!/select! must finish cleanly without deadlock"
        );
    }

    #[test]
    fn channel_model_picks_most_specific_kind_regardless_of_endpoint_order() {
        use crate::ir::{ChannelEndpoint, ChannelKind, ResourceKind};

        let mut db = DiagnosticDb::new();
        let f_rx = db.intern("rx_first");
        let f_tx = db.intern("tx_second");
        let pk_std = db.intern("std_mpsc:i32");
        let pk_tokio = db.intern("tokio_mpsc:i32");
        let ty_ch = db.intern("Channel");

        let prog = CirProgram {
            crate_name: "chan_kind_specificity".into(),
            entry_func: Some(0),
            pts: PointsToIndex::default(),
            embedded_specs: Vec::new(),
            funcs: vec![
                // Func 0 appears FIRST with unbounded fallback Receiver kinds!
                CirFunc {
                    id: 0,
                    def_path: f_rx,
                    is_coroutine: false,
                    is_entry: true,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: vec![
                        CirLocal {
                            idx: 1,
                            field: None,
                            var_name: None,
                            ty_str: ty_ch,
                            tag: Some(PrimitiveLocalTag::ChannelEndpoint {
                                channel_kind: ChannelKind::StdMpsc,
                                endpoint: ChannelEndpoint::Receiver,
                                pair_key: pk_std,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                        CirLocal {
                            idx: 2,
                            field: None,
                            var_name: None,
                            ty_str: ty_ch,
                            tag: Some(PrimitiveLocalTag::ChannelEndpoint {
                                channel_kind: ChannelKind::TokioMpsc { bound: None },
                                endpoint: ChannelEndpoint::Receiver,
                                pair_key: pk_tokio,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                    ],
                    blocks: vec![CirBlock {
                        id: 0,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Return {
                            is_poll_pending: false,
                            suspend_resume_bb: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    }],
                },
                // Func 1 appears SECOND with explicit rendezvous & bounded Sender kinds!
                CirFunc {
                    id: 1,
                    def_path: f_tx,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: false,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: vec![
                        CirLocal {
                            idx: 1,
                            field: None,
                            var_name: None,
                            ty_str: ty_ch,
                            tag: Some(PrimitiveLocalTag::ChannelEndpoint {
                                channel_kind: ChannelKind::StdSyncChannel { bound: 0 },
                                endpoint: ChannelEndpoint::Sender,
                                pair_key: pk_std,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                        CirLocal {
                            idx: 2,
                            field: None,
                            var_name: None,
                            ty_str: ty_ch,
                            tag: Some(PrimitiveLocalTag::ChannelEndpoint {
                                channel_kind: ChannelKind::TokioMpsc { bound: Some(4) },
                                endpoint: ChannelEndpoint::Sender,
                                pair_key: pk_tokio,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                    ],
                    blocks: vec![CirBlock {
                        id: 0,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Return {
                            is_poll_pending: false,
                            suspend_resume_bb: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    }],
                },
            ],
        };

        let _net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        assert!(
            db.resources()
                .iter()
                .any(|r| r.kind == ResourceKind::ChannelBounded { cap: 0 }),
            "expected StdSyncChannel(0) to beat StdMpsc regardless of endpoint order: {:?}",
            db.resources()
        );
        assert!(
            db.resources()
                .iter()
                .any(|r| r.kind == ResourceKind::ChannelBounded { cap: 4 }),
            "expected TokioMpsc(Some(4)) to beat TokioMpsc(None) regardless of endpoint order: {:?}",
            db.resources()
        );
    }

    #[test]
    fn barrier_explicit_one_party_not_overridden_and_once_call_unwind_restores_idle() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let f_panicky_init = db.intern("panicky_init");
        let f_ok_init = db.intern("ok_init");
        let f_t1 = db.intern("t1");
        let ty_bar = db.intern("Barrier");
        let ty_once = db.intern("OnceLock");

        let mut pts = PointsToIndex::default();
        let mut bm_bar = RoaringBitmap::new();
        bm_bar.insert(1);
        let mut bm_once = RoaringBitmap::new();
        bm_once.insert(2);
        let bar_main = AliasKey::new(0, 1);
        let bar_worker = AliasKey::new(3, 1);
        let once_main = AliasKey::new(0, 2);
        let once_t1 = AliasKey::new(3, 2);
        pts.insert_points_to(bar_main, bm_bar.clone());
        pts.insert_points_to(bar_worker, bm_bar);
        pts.insert_points_to(once_main, bm_once.clone());
        pts.insert_points_to(once_t1, bm_once);

        let prog = CirProgram {
            crate_name: "barrier_one_and_once_unwind".into(),
            entry_func: Some(0),
            pts,
            embedded_specs: Vec::new(),
            funcs: vec![
                // main declares Barrier::new(1), spawns t1 (which calls BarrierWait { parties: 2 }
                // fallback and OnceCall(panicky_init)), joins t1, then calls OnceCall(ok_init)
                // which must succeed because panicky_init's unwind restored idle_p!
                CirFunc {
                    id: 0,
                    def_path: f_main,
                    is_coroutine: false,
                    is_entry: true,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: vec![
                        CirLocal {
                            idx: 1,
                            field: None,
                            var_name: None,
                            ty_str: ty_bar,
                            tag: Some(PrimitiveLocalTag::Barrier { parties: Some(1) }),
                            anchor: SourceAnchorId::NONE,
                        },
                        CirLocal {
                            idx: 2,
                            field: None,
                            var_name: None,
                            ty_str: ty_once,
                            tag: Some(PrimitiveLocalTag::OnceCell),
                            anchor: SourceAnchorId::NONE,
                        },
                    ],
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Spawn {
                                kind: SpawnKind::OsThread,
                                callee_func: Some(3),
                                handle_local: Some(AliasKey::new(0, 3)),
                                vec_root_local: None,
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Join {
                                kind: SpawnKind::OsThread,
                                handle_key: Some(AliasKey::new(0, 3)),
                                matching_callees: vec![3],
                                ordered_fallback: false,
                                vec_root_local: None,
                                target: Some(2),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::OnceCall {
                                once_key: once_main,
                                init_func: Some(2),
                                target: Some(3),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 3,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                // 1: panicky_init
                CirFunc {
                    id: 1,
                    def_path: f_panicky_init,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: false,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: Vec::new(),
                    blocks: vec![CirBlock {
                        id: 0,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Panic {
                            unwind: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    }],
                },
                // 2: ok_init
                CirFunc {
                    id: 2,
                    def_path: f_ok_init,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: false,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: Vec::new(),
                    blocks: vec![CirBlock {
                        id: 0,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Return {
                            is_poll_pending: false,
                            suspend_resume_bb: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    }],
                },
                // 3: t1 calls BarrierWait { parties: 2 } fallback then OnceCall(panicky_init)
                CirFunc {
                    id: 3,
                    def_path: f_t1,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: Vec::new(),
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::BarrierWait {
                                barrier_key: bar_worker,
                                parties: 2,
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::OnceCall {
                                once_key: once_t1,
                                init_func: Some(1),
                                target: Some(2),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
            ],
        };

        assert!(crate::ir::validate_cir(&prog).is_empty());
        let net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        assert!(crate::ir::validate_net(&net, Some(&db)).is_empty());
        assert!(
            db.resources()
                .iter()
                .any(|r| r.kind == crate::ir::ResourceKind::Barrier { parties: 1 }),
            "explicit Barrier::new(1) local tag must not be overridden by BarrierWait {{ parties: 2 }} fallback: {:?}",
            db.resources()
        );
        let (_states, has_dl, all_done) = simulate_net_reachable_full(&net, 10_000);
        assert!(
            !has_dl && all_done,
            "Barrier(1) and OnceCall unwind restoring idle_p must both complete without deadlock"
        );
    }

    #[test]
    fn timer_ordering_skips_non_pure_summary_for_leading_timer_and_rearms_cleanly() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let f_task = db.intern("task");
        let f_helper = db.intern("lock_helper");
        let ty_guard = db.intern("MutexGuard");

        let mut pts = PointsToIndex::default();
        let mut bm = RoaringBitmap::new();
        bm.insert(1);
        let r_h = AliasKey::new(2, 1);
        pts.insert_points_to(r_h, bm);

        let prog = CirProgram {
            crate_name: "timer_leading_summary".into(),
            entry_func: Some(0),
            pts,
            embedded_specs: Vec::new(),
            funcs: vec![
                // main itself has a leading timer (never spawned!) AND spawns `task`.
                CirFunc {
                    id: 0,
                    def_path: f_main,
                    is_coroutine: true,
                    is_entry: true,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: Vec::new(),
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::AsyncTimerWait {
                                duration_ns: Some(5_000_000),
                                is_periodic: false,
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Spawn {
                                kind: SpawnKind::TokioTask,
                                callee_func: Some(1),
                                handle_local: Some(AliasKey::new(0, 1)),
                                vec_root_local: None,
                                target: Some(2),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Join {
                                kind: SpawnKind::TokioTask,
                                handle_key: Some(AliasKey::new(0, 1)),
                                matching_callees: vec![1],
                                ordered_fallback: false,
                                vec_root_local: None,
                                target: Some(3),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 3,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                // task calls summarized InlineLeaf `lock_helper` BEFORE AsyncTimerWait(20ms).
                CirFunc {
                    id: 1,
                    def_path: f_task,
                    is_coroutine: true,
                    is_entry: false,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: Vec::new(),
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Call {
                                callee_funcs: vec![2],
                                callee_name: f_helper,
                                target: Some(1),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::AsyncTimerWait {
                                duration_ns: Some(20_000_000),
                                is_periodic: false,
                                target: Some(2),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                // lock_helper: InlineLeaf acquiring + releasing a mutex
                CirFunc {
                    id: 2,
                    def_path: f_helper,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: false,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: vec![CirLocal {
                        idx: 2,
                        field: None,
                        var_name: None,
                        ty_str: ty_guard,
                        tag: Some(PrimitiveLocalTag::LockGuard {
                            kind: LockKind::StdMutex,
                            receiver: Some(r_h),
                            field: None,
                        }),
                        anchor: SourceAnchorId::NONE,
                    }],
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::StdMutex,
                                guard_key: AliasKey::new(2, 2),
                                receiver_key: r_h,
                                target: Some(1),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockRelease {
                                guard_key: AliasKey::new(2, 2),
                                kind: LockKind::StdMutex,
                                target: Some(2),
                                is_cleanup: false,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
            ],
        };

        assert!(crate::ir::validate_cir(&prog).is_empty());
        let opts = LowerOptions {
            timer_ordering: true,
            ..LowerOptions::default()
        };
        let net = compile_cir_to_net(&prog, &mut db, &ModelRegistry::with_builtins(), &opts);
        assert!(crate::ir::validate_net(&net, Some(&db)).is_empty());

        // 1. Spawn of `task` must NOT pre-arm `task`'s timer because `lock_helper` is InlineLeaf, not Pure.
        let spawn_t = crate::ir::TransId(
            net.transitions()
                .iter()
                .find(|t| matches!(t.label.action, crate::ir::SemanticAction::Spawn { .. }))
                .expect("spawn transition")
                .id
                .index() as u32,
        );
        let pre_armed_timer = net.arcs_of_trans(spawn_t).any(|a| {
            matches!(a.kind, NetArcKind::Output(_))
                && matches!(
                    net.place_role(a.place),
                    crate::ir::PlaceRoleKind::TimerEpoch(_)
                )
        });
        assert!(
            !pre_armed_timer,
            "Spawn must not pre-arm TimerEpoch across a summarized InlineLeaf lock helper"
        );

        // 2. `main`'s leading timer (not spawned) must emit `_timer_enter_arm` so it still arms TimerEpoch!
        assert!(
            net.transitions()
                .iter()
                .any(|t| t.name.contains("main_bb0_timer_enter_arm")),
            "pre-armed leading timer must pair with Inhibitor(1)+Output(1) _timer_enter_arm transition"
        );

        let graph = crate::engine::explore(&net, &crate::engine::ExploreConfig::default(), &[]);
        assert!(graph.deadlock_states.is_empty());
        assert!(
            graph.capacity_overflows.is_empty(),
            "leading timer Read(1)/Inhibitor(1) split must emit zero CapacityOverflowEvents: {:?}",
            graph.capacity_overflows
        );
    }

    #[test]
    fn alias_unifier_step2_snapshot_no_cascade_whole_field_overlap_and_sperner_summary() {
        // 1. Step 2 snapshot prevents cascade from [Field(1)] -> [] -> [Field(0)], while
        //    linking broader `[]` to both `[Field(1)]` (Alloc(2)) and `[Field(0)]` (Fallback).
        let mut pts = PointsToIndex::default();
        let mut bm2 = RoaringBitmap::new();
        bm2.insert(2);
        let c0_whole = AliasKey::new(0, 1);
        let c1_f0 = AliasKey::with_field(0, 1, Some(0));
        let c2_f1 = AliasKey::with_field(0, 1, Some(1));
        pts.insert_points_to(c2_f1, bm2);

        let plan = alias_unifier::resolve_alloc_resources(&[c0_whole, c1_f0, c2_f1], &pts, false);
        assert_eq!(plan.resources.len(), 2, "Field(0) and Field(1) must stay distinct");
        assert_eq!(plan.candidate_resources[1].len(), 1);
        assert_eq!(plan.candidate_resources[2].len(), 1);
        assert_ne!(
            plan.candidate_resources[1], plan.candidate_resources[2],
            "Field(0) must NOT inherit Alloc(2) via [] cascade from Field(1)"
        );
        assert_eq!(
            plan.candidate_resources[0].len(),
            2,
            "whole-object [] must still alias BOTH Field(0) and Field(1)"
        );

        // 2. Sperner subsumption must NOT discard a summary allocation under a non-summary superset.
        let mut pts_sum = PointsToIndex::default();
        let k0 = AliasKey::new(0, 1);
        let k1 = AliasKey::new(1, 1);
        let mut bm_k0 = RoaringBitmap::new();
        bm_k0.insert(100); // summary alloc owned only by {k0}
        bm_k0.insert(200); // singleton alloc owned by {k0, k1}
        let mut bm_k1 = RoaringBitmap::new();
        bm_k1.insert(200);
        pts_sum.insert_points_to(k0, bm_k0);
        pts_sum.insert_points_to(k1, bm_k1);
        pts_sum.mark_summary_alloc(100);

        let plan_sum = alias_unifier::resolve_alloc_resources(&[k0, k1], &pts_sum, false);
        assert_eq!(
            plan_sum.resources.len(),
            2,
            "summary group must not be pruned by a non-summary strict superset"
        );
        assert_eq!(
            plan_sum.resources.iter().filter(|r| r.is_summary).count(),
            1
        );

        // 3. Strictly-subsumed non-summary allocs remain discoverable via `insert_resolved_resource`.
        let mut pts_sub = PointsToIndex::default();
        let a0 = AliasKey::new(0, 1);
        let b0 = AliasKey::new(1, 1);
        let mut bm_a0 = RoaringBitmap::new();
        bm_a0.insert(20); // wrapper alloc owned only by {a0}
        bm_a0.insert(10); // shared alloc owned by {a0, b0}
        let mut bm_b0 = RoaringBitmap::new();
        bm_b0.insert(10);
        pts_sub.insert_points_to(a0, bm_a0);
        pts_sub.insert_points_to(b0, bm_b0);
        let plan_sub = alias_unifier::resolve_alloc_resources(&[a0, b0], &pts_sub, false);
        assert_eq!(plan_sub.resources.len(), 1);
        assert_eq!(plan_sub.resources[0].alloc_ids, vec![10]);
        assert_eq!(plan_sub.resources[0].subsumed_alloc_ids, vec![20]);

        let mut lookup = alias_unifier::InvertedAliasLookup::default();
        lookup.insert_resolved_resource(&plan_sub.resources[0], &[a0, b0], 42u32, &pts_sub);
        let non_cand_query = AliasKey::new(2, 9);
        let mut bm_q = RoaringBitmap::new();
        bm_q.insert(20);
        pts_sub.insert_points_to(non_cand_query, bm_q);
        assert_eq!(
            lookup.find_matches(&non_cand_query, &pts_sub),
            vec![42u32],
            "non-candidate query hitting subsumed AllocId(20) must still resolve to covering resource"
        );
    }

    #[test]
    fn sync_and_async_locks_partition_mutex_and_rwlock_under_conservative_aliasing() {
        let mut db = DiagnosticDb::new();
        let f0 = db.intern("f_mutex");
        let f1 = db.intern("f_rwlock");
        let ty_g = db.intern("Guard");

        // Unknown-provenance (empty PointsToIndex) Mutex and RwLock in distinct functions!
        let prog = CirProgram {
            crate_name: "lock_kind_partition".into(),
            entry_func: Some(0),
            pts: PointsToIndex::default(),
            embedded_specs: Vec::new(),
            funcs: vec![
                CirFunc {
                    id: 0,
                    def_path: f0,
                    is_coroutine: true,
                    is_entry: true,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: vec![
                        CirLocal {
                            idx: 1,
                            field: None,
                            var_name: None,
                            ty_str: ty_g,
                            tag: Some(PrimitiveLocalTag::LockGuard {
                                kind: LockKind::StdMutex,
                                receiver: Some(AliasKey::new(0, 10)),
                                field: None,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                        CirLocal {
                            idx: 2,
                            field: None,
                            var_name: None,
                            ty_str: ty_g,
                            tag: Some(PrimitiveLocalTag::LockGuard {
                                kind: LockKind::TokioMutex,
                                receiver: Some(AliasKey::new(0, 11)),
                                field: None,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                    ],
                    blocks: vec![CirBlock {
                        id: 0,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Return {
                            is_poll_pending: false,
                            suspend_resume_bb: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    }],
                },
                CirFunc {
                    id: 1,
                    def_path: f1,
                    is_coroutine: true,
                    is_entry: false,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: vec![
                        CirLocal {
                            idx: 1,
                            field: None,
                            var_name: None,
                            ty_str: ty_g,
                            tag: Some(PrimitiveLocalTag::LockGuard {
                                kind: LockKind::StdRwLockRead,
                                receiver: Some(AliasKey::new(1, 10)),
                                field: None,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                        CirLocal {
                            idx: 2,
                            field: None,
                            var_name: None,
                            ty_str: ty_g,
                            tag: Some(PrimitiveLocalTag::LockGuard {
                                kind: LockKind::TokioRwLockWrite,
                                receiver: Some(AliasKey::new(1, 11)),
                                field: None,
                            }),
                            anchor: SourceAnchorId::NONE,
                        },
                    ],
                    blocks: vec![CirBlock {
                        id: 0,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Return {
                            is_poll_pending: false,
                            suspend_resume_bb: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    }],
                },
            ],
        };

        let opts = LowerOptions {
            conservative_unknown_alias: true,
            ..LowerOptions::default()
        };
        let net = compile_cir_to_net(&prog, &mut db, &ModelRegistry::with_builtins(), &opts);
        assert!(crate::ir::validate_net(&net, Some(&db)).is_empty());

        let has_sync_mtx = db
            .resources()
            .iter()
            .any(|r| r.kind == crate::ir::ResourceKind::SyncMutex && r.capacity == 1);
        let has_sync_rw = db.resources().iter().any(|r| {
            matches!(r.kind, crate::ir::ResourceKind::SyncRwLock { .. })
                && r.capacity == DEFAULT_RWLOCK_CAPACITY
        });
        let has_async_mtx = db
            .resources()
            .iter()
            .any(|r| r.kind == crate::ir::ResourceKind::AsyncMutex && r.capacity == 1);
        let has_async_rw = db.resources().iter().any(|r| {
            matches!(r.kind, crate::ir::ResourceKind::AsyncRwLock { .. })
                && r.capacity == DEFAULT_RWLOCK_CAPACITY
        });
        assert!(
            has_sync_mtx && has_sync_rw && has_async_mtx && has_async_rw,
            "Mutex and RwLock must stay partitioned under conservative_unknown_alias: {:?}",
            db.resources()
        );
    }

    #[test]
    fn inline_graph_rejects_cycle_cut_held_terminal_and_prunes_unreachable_arms() {
        use crate::ir::{AtomicOpKind, AtomicOrd};

        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let f_cycle = db.intern("h_cycle_cut");
        let f_held_term = db.intern("h_held_term");
        let f_prunable = db.intern("h_prunable");
        let ty_guard = db.intern("MutexGuard");
        let ty_atomic = db.intern("AtomicUsize");

        let mut pts = PointsToIndex::default();
        let mut bm_a = RoaringBitmap::new();
        bm_a.insert(1);
        let mut bm_m = RoaringBitmap::new();
        bm_m.insert(2);
        let a_key_1 = AliasKey::new(1, 1);
        let a_key_3 = AliasKey::new(3, 1);
        let m_key_2 = AliasKey::new(2, 1);
        pts.insert_points_to(a_key_1, bm_a.clone());
        pts.insert_points_to(a_key_3, bm_a);
        pts.insert_points_to(m_key_2, bm_m);

        let prog = CirProgram {
            crate_name: "inline_graph_hygiene".into(),
            entry_func: Some(0),
            pts,
            embedded_specs: Vec::new(),
            funcs: vec![
                // main calls `h_prunable` and returns
                CirFunc {
                    id: 0,
                    def_path: f_main,
                    is_coroutine: false,
                    is_entry: true,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: Vec::new(),
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Call {
                                callee_funcs: vec![3],
                                callee_name: f_prunable,
                                target: Some(1),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                // 1: h_cycle_cut has `Terminal { label: "cycle_cut" }` -> MUST NOT summarize!
                CirFunc {
                    id: 1,
                    def_path: f_cycle,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: false,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: vec![CirLocal {
                        idx: 1,
                        field: None,
                        var_name: None,
                        ty_str: ty_atomic,
                        tag: Some(PrimitiveLocalTag::Atomic),
                        anchor: SourceAnchorId::NONE,
                    }],
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Switch {
                                targets: vec![1, 2],
                                is_coroutine_entry_dispatch: false,
                                predicate_guard: None,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::AtomicAccess {
                                atomic_key: a_key_1,
                                op: AtomicOpKind::Store,
                                ord: AtomicOrd::SeqCst,
                                target: Some(3),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Terminal {
                                label: "cycle_cut".into(),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 3,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                // 2: h_held_term reaches `unreachable` while holding a lock -> MUST NOT summarize!
                CirFunc {
                    id: 2,
                    def_path: f_held_term,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: false,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: vec![CirLocal {
                        idx: 2,
                        field: None,
                        var_name: None,
                        ty_str: ty_guard,
                        tag: Some(PrimitiveLocalTag::LockGuard {
                            kind: LockKind::StdMutex,
                            receiver: Some(m_key_2),
                            field: None,
                        }),
                        anchor: SourceAnchorId::NONE,
                    }],
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::StdMutex,
                                guard_key: AliasKey::new(2, 2),
                                receiver_key: m_key_2,
                                target: Some(1),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Switch {
                                targets: vec![2, 3],
                                is_coroutine_entry_dispatch: false,
                                predicate_guard: None,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockRelease {
                                guard_key: AliasKey::new(2, 2),
                                kind: LockKind::StdMutex,
                                target: Some(4),
                                is_cleanup: false,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 3,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Terminal {
                                label: "unreachable".into(),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 4,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                // 3: h_prunable has a clean Switch([atomic_bb, goto_unreach_bb]) -> prunes dead arm!
                CirFunc {
                    id: 3,
                    def_path: f_prunable,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: false,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: vec![CirLocal {
                        idx: 1,
                        field: None,
                        var_name: None,
                        ty_str: ty_atomic,
                        tag: Some(PrimitiveLocalTag::Atomic),
                        anchor: SourceAnchorId::NONE,
                    }],
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Switch {
                                targets: vec![1, 2],
                                is_coroutine_entry_dispatch: false,
                                predicate_guard: None,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::AtomicAccess {
                                atomic_key: a_key_3,
                                op: AtomicOpKind::Store,
                                ord: AtomicOrd::SeqCst,
                                target: Some(4),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Goto { target: 3 },
                        },
                        CirBlock {
                            id: 3,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Terminal {
                                label: "unreachable".into(),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 4,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
            ],
        };

        assert!(crate::ir::validate_cir(&prog).is_empty());
        let summaries = FuncSummaryTable::compute(&prog, &db);
        assert!(
            !summaries.contains_key(&1),
            "h_cycle_cut must NOT be summarized as InlineGraph"
        );
        assert!(
            !summaries.contains_key(&2),
            "h_held_term with held lock reaching Terminal must NOT be summarized"
        );
        match summaries.get(&3) {
            Some(FuncSummary::InlineGraph { nodes, .. }) => {
                assert!(
                    !nodes
                        .iter()
                        .any(|n| matches!(n.term, InlineTerm::Unreachable)),
                    "InlineGraph must prune unreachable arms cleanly: {nodes:?}"
                );
            }
            other => panic!("expected InlineGraph for h_prunable, got {other:?}"),
        }

        let net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        assert!(crate::ir::validate_net(&net, Some(&db)).is_empty());
        let (_states, has_dl, all_done) = simulate_net_reachable_full(&net, 5_000);
        assert!(
            !has_dl && all_done,
            "lowered InlineGraph with pruned unreachable arm must have no dead-end Control places"
        );
    }

    #[test]
    fn unwind_flag_excludes_summary_and_wires_lock_acquire_unwind() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let f_helper = db.intern("helper_lock_unwind");
        let ty_guard = db.intern("MutexGuard");

        let mut pts = PointsToIndex::default();
        let mut bm = RoaringBitmap::new();
        bm.insert(1);
        let r_h = AliasKey::new(1, 1);
        pts.insert_points_to(r_h, bm);

        let prog = CirProgram {
            crate_name: "lock_acquire_unwind".into(),
            entry_func: Some(0),
            pts,
            embedded_specs: Vec::new(),
            funcs: vec![
                CirFunc {
                    id: 0,
                    def_path: f_main,
                    is_coroutine: false,
                    is_entry: true,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: Vec::new(),
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Call {
                                callee_funcs: vec![1],
                                callee_name: f_helper,
                                target: Some(1),
                                unwind: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 1,
                    def_path: f_helper,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: false,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: vec![CirLocal {
                        idx: 2,
                        field: None,
                        var_name: None,
                        ty_str: ty_guard,
                        tag: Some(PrimitiveLocalTag::LockGuard {
                            kind: LockKind::StdMutex,
                            receiver: Some(r_h),
                            field: None,
                        }),
                        anchor: SourceAnchorId::NONE,
                    }],
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockAcquire {
                                kind: LockKind::StdMutex,
                                guard_key: AliasKey::new(1, 2),
                                receiver_key: r_h,
                                target: Some(1),
                                unwind: Some(3),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockRelease {
                                guard_key: AliasKey::new(1, 2),
                                kind: LockKind::StdMutex,
                                target: Some(2),
                                is_cleanup: false,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 3,
                            is_cleanup: true,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Unwind {
                                cleanup_target: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
            ],
        };

        assert!(crate::ir::validate_cir(&prog).is_empty());
        assert!(
            FuncSummaryTable::compute(&prog, &db).contains_key(&1),
            "helper with unreachable cleanup pad stays summarizable since unwind/cleanup is filtered"
        );

        let net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        assert!(crate::ir::validate_net(&net, Some(&db)).is_empty());
        assert!(
            !net.transitions().iter().any(|t| t.name.contains("unwind")),
            "filtered unwind edges must not emit unwind transitions"
        );
    }

    #[test]
    fn active_predicate_switch_omits_pred_guard_tag_while_inactive_emits_it() {
        use crate::ir::{CirPredicateDecl, CirTraceTag};

        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");

        let prog = CirProgram {
            crate_name: "pred_guard_tags".into(),
            entry_func: Some(0),
            pts: PointsToIndex::default(),
            embedded_specs: Vec::new(),
            funcs: vec![CirFunc {
                id: 0,
                def_path: f_main,
                is_coroutine: false,
                is_entry: true,
                is_concurrent_root: true,
                projected_guards: Vec::new(),
                coroutine_drops: Vec::new(),
                predicates: vec![
                    CirPredicateDecl {
                        id: 0,
                        num_variants: 2,
                        initial_variant: Some(0),
                        lazy: false, // ACTIVE
                    },
                    CirPredicateDecl {
                        id: 1,
                        num_variants: 2,
                        initial_variant: Some(0),
                        lazy: true, // INACTIVE
                    },
                ],
                locals: Vec::new(),
                blocks: vec![
                    CirBlock {
                        id: 0,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Switch {
                            targets: vec![1, 2],
                            is_coroutine_entry_dispatch: false,
                            predicate_guard: Some((0, vec![Some(0), Some(1)])),
                        },
                    },
                    CirBlock {
                        id: 1,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Switch {
                            targets: vec![2, 2],
                            is_coroutine_entry_dispatch: false,
                            predicate_guard: Some((1, vec![Some(0), Some(1)])),
                        },
                    },
                    CirBlock {
                        id: 2,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Return {
                            is_poll_pending: false,
                            suspend_resume_bb: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                ],
            }],
        };

        assert!(crate::ir::validate_cir(&prog).is_empty());
        let net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        assert!(crate::ir::validate_net(&net, Some(&db)).is_empty());

        let has_active_tag = net.transitions().iter().any(|t| {
            t.label.cir_trace_tags.iter().any(|tag| {
                matches!(
                    tag,
                    CirTraceTag::PredGuard {
                        func_id: 0,
                        pred_id: 0,
                        ..
                    }
                )
            })
        });
        assert!(
            !has_active_tag,
            "active predicate Switch must NOT emit PredGuard CEGAR tags"
        );

        let has_inactive_tag = net.transitions().iter().any(|t| {
            t.label.cir_trace_tags.iter().any(|tag| {
                matches!(
                    tag,
                    CirTraceTag::PredGuard {
                        func_id: 0,
                        pred_id: 1,
                        ..
                    }
                )
            })
        });
        assert!(
            has_inactive_tag,
            "inactive lazy predicate Switch must emit PredGuard CEGAR tags"
        );
    }

    #[test]
    fn semaphore_capacity_covers_large_permits_and_clamps_zero_permits() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let ty_sem = db.intern("Semaphore");
        let ty_perm = db.intern("SemaphorePermit");

        let mut pts = PointsToIndex::default();
        let mut bm = RoaringBitmap::new();
        bm.insert(1);
        let sk = AliasKey::new(0, 1);
        pts.insert_points_to(sk, bm);

        let prog = CirProgram {
            crate_name: "sem_cap_clamp".into(),
            entry_func: Some(0),
            pts,
            embedded_specs: Vec::new(),
            funcs: vec![CirFunc {
                id: 0,
                def_path: f_main,
                is_coroutine: true,
                is_entry: true,
                is_concurrent_root: true,
                projected_guards: Vec::new(),
                coroutine_drops: Vec::new(),
                predicates: Vec::new(),
                locals: vec![
                    CirLocal {
                        idx: 1,
                        field: None,
                        var_name: None,
                        ty_str: ty_sem,
                        tag: Some(PrimitiveLocalTag::Semaphore {
                            initial_permits: Some(2),
                        }),
                        anchor: SourceAnchorId::NONE,
                    },
                    CirLocal {
                        idx: 2,
                        field: None,
                        var_name: None,
                        ty_str: ty_perm,
                        tag: Some(PrimitiveLocalTag::SemaphorePermit {
                            permits: 24,
                            receiver: Some(sk),
                            field: None,
                        }),
                        anchor: SourceAnchorId::NONE,
                    },
                    CirLocal {
                        idx: 3,
                        field: None,
                        var_name: None,
                        ty_str: ty_perm,
                        tag: Some(PrimitiveLocalTag::SemaphorePermit {
                            permits: 0,
                            receiver: Some(sk),
                            field: None,
                        }),
                        anchor: SourceAnchorId::NONE,
                    },
                ],
                blocks: vec![
                    CirBlock {
                        id: 0,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::SemaphoreAcquire {
                            sem_key: sk,
                            permit_key: AliasKey::new(0, 2),
                            permits: 24,
                            target: Some(1),
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 1,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::SemaphoreRelease {
                            permit_key: AliasKey::new(0, 2),
                            permits: 24,
                            target: Some(2),
                            is_cleanup: false,
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 2,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::SemaphoreAcquire {
                            sem_key: sk,
                            permit_key: AliasKey::new(0, 3),
                            permits: 0,
                            target: Some(3),
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 3,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::SemaphoreRelease {
                            permit_key: AliasKey::new(0, 3),
                            permits: 0,
                            target: Some(4),
                            is_cleanup: false,
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                    CirBlock {
                        id: 4,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Return {
                            is_poll_pending: false,
                            suspend_resume_bb: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    },
                ],
            }],
        };

        assert!(crate::ir::validate_cir(&prog).is_empty());
        let net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        assert!(
            crate::ir::validate_net(&net, Some(&db)).is_empty(),
            "Semaphore pool capacity must cover permits=24 and clamp permits=0 without NET003/NET005"
        );
        assert!(
            db.resources()
                .iter()
                .any(|r| matches!(r.kind, crate::ir::ResourceKind::Semaphore { .. }) && r.capacity >= 24),
            "expected Semaphore capacity >= 24, got {:?}",
            db.resources()
        );
    }

    #[test]
    fn join_before_spawn_block_order_resolves_without_warning() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let f_worker = db.intern("worker");

        let prog = CirProgram {
            crate_name: "join_bb_lt_spawn_bb".into(),
            entry_func: Some(0),
            pts: PointsToIndex::default(),
            embedded_specs: Vec::new(),
            funcs: vec![
                // CFG: bb0 -> Goto(bb2) -> Spawn(worker, h) -> Goto(bb1) -> Join(h) -> bb3(Return)
                // Notice Join bb.id (1) < Spawn bb.id (2)!
                CirFunc {
                    id: 0,
                    def_path: f_main,
                    is_coroutine: false,
                    is_entry: true,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: Vec::new(),
                    blocks: vec![
                        CirBlock {
                            id: 0,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Goto { target: 2 },
                        },
                        CirBlock {
                            id: 1,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Join {
                                kind: SpawnKind::OsThread,
                                handle_key: Some(AliasKey::new(0, 7)),
                                matching_callees: Vec::new(),
                                ordered_fallback: false,
                                vec_root_local: None,
                                target: Some(3),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Spawn {
                                kind: SpawnKind::OsThread,
                                callee_func: Some(1),
                                handle_local: Some(AliasKey::new(0, 7)),
                                vec_root_local: None,
                                target: Some(1),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 3,
                            is_cleanup: false,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::Return {
                                is_poll_pending: false,
                                suspend_resume_bb: None,
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                    ],
                },
                CirFunc {
                    id: 1,
                    def_path: f_worker,
                    is_coroutine: false,
                    is_entry: false,
                    is_concurrent_root: true,
                    projected_guards: Vec::new(),
                    coroutine_drops: Vec::new(),
                    predicates: Vec::new(),
                    locals: Vec::new(),
                    blocks: vec![CirBlock {
                        id: 0,
                        is_cleanup: false,
                        ops: Vec::new(),
                        anchor: SourceAnchorId::NONE,
                        term: CirTerminator::Return {
                            is_poll_pending: false,
                            suspend_resume_bb: None,
                            anchor: SourceAnchorId::NONE,
                        },
                    }],
                },
            ],
        };

        assert!(crate::ir::validate_cir(&prog).is_empty());
        let net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        assert!(crate::ir::validate_net(&net, Some(&db)).is_empty());
        assert!(
            !db.warnings()
                .iter()
                .any(|w| matches!(w, crate::ir::ApproximationWarning::UnresolvedJoinTarget { .. })),
            "Join at bb1 < Spawn at bb2 must resolve cleanly without UnresolvedJoinTarget: {:?}",
            db.warnings()
        );
        let worker_end = crate::ir::PlaceId(
            net.places()
                .iter()
                .find(|p| p.name == "worker_end")
                .expect("worker_end place")
                .id
                .index() as u32,
        );
        let join_t = crate::ir::TransId(
            net.transitions()
                .iter()
                .find(|t| matches!(t.label.action, crate::ir::SemanticAction::Join { .. }))
                .expect("join transition")
                .id
                .index() as u32,
        );
        assert!(
            net.arcs_of_trans(join_t)
                .any(|a| a.place == worker_end && matches!(a.kind, NetArcKind::Input(1))),
            "Join transition must consume worker_end even when Join bb.id < Spawn bb.id"
        );
        let (_states, has_dl, all_done) = simulate_net_reachable_full(&net, 5_000);
        assert!(!has_dl && all_done);
    }
}
