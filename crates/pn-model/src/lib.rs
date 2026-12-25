//! Extensible concurrency-primitive modeling plugins and O(N) alias unification.

pub mod alias_unifier;
pub mod atomics;
pub mod channels;
pub mod condvar_sync;
pub mod lib_audit;
pub mod plugin;
pub mod shared_mem;
pub mod summary;
pub mod sync_locks;
pub mod tasks;
pub mod tokio_async;

pub use lib_audit::{
    AuditTarget, AuditTargetKind, LibAuditScreenStats, are_borrow_compatible, build_audit_slice,
    screen_library_candidates, screen_test_candidates,
};
pub use plugin::{
    ChannelPlaces, DEFAULT_CHANNEL_CAPACITY, DEFAULT_RWLOCK_CAPACITY, LowerOptions, LoweringCtx,
    ModelRegistry, PrimitiveModel, ResourceTable, compile_cir_to_net,
};
pub use summary::{FuncSummary, FuncSummaryTable, InlineNode, InlineTerm, SummaryStep};

#[cfg(test)]
mod tests {
    use super::*;
use pn_ir::{
    AliasKey, CirBlock, CirFunc, CirLocal, CirProgram, CirSelectBranch, CirTerminator,
    DiagnosticDb, LockKind, NetArcKind, PointsToIndex, PrimitiveLocalTag, ReceiverMutability, SourceAnchorId,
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

        let groups = alias_unifier::unify_alias_keys(&[k0, k1, k2], &pts, true);
        assert_eq!(groups.len(), 2);
        assert_eq!(groups[0], vec![0, 1]);
        assert_eq!(groups[1], vec![2]);
    }

    #[test]
    fn alias_unifier_honors_conservative_on_empty_with_field_guard() {
        let pts = PointsToIndex::default();
        let f0 = AliasKey::with_field(0, 1, Some(0));
        let f1_same_field = AliasKey::with_field(1, 2, Some(0));
        let f1_diff_field = AliasKey::with_field(1, 3, Some(1));

        let (groups_cons, merges_cons) = alias_unifier::unify_alias_keys_tracked(
            &[f0, f1_same_field, f1_diff_field],
            &pts,
            true,
        );
        assert_eq!(merges_cons, 1);
        assert_eq!(groups_cons.len(), 2);
        assert_eq!(groups_cons[0], vec![0, 1]);
        assert_eq!(groups_cons[1], vec![2]);

        let (groups_strict, merges_strict) = alias_unifier::unify_alias_keys_tracked(
            &[f0, f1_same_field, f1_diff_field],
            &pts,
            false,
        );
        assert_eq!(merges_strict, 0);
        assert_eq!(groups_strict.len(), 3);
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
        assert!(net.places.len() >= 10);
        assert!(net.transitions.len() >= 10);
    }

    fn simulate_net_reachable(net: &pn_ir::CompiledNet, max_states: usize) -> (usize, bool) {
        let (states, found_deadlock, _) = simulate_net_reachable_full(net, max_states);
        (states, found_deadlock)
    }

    fn simulate_net_reachable_full(
        net: &pn_ir::CompiledNet,
        max_states: usize,
    ) -> (usize, bool, bool) {
        use std::collections::{HashSet, VecDeque};

        let init = net.initial_marking_vec();
        let mut seen: HashSet<Vec<u16>> = HashSet::new();
        let mut queue = VecDeque::new();
        let mut any_all_finished = net.all_units_finished(&init);
        seen.insert(init.clone());
        queue.push_back(init);
        let mut found_deadlock = false;

        while let Some(m) = queue.pop_front() {
            if net.all_units_finished(&m) {
                any_all_finished = true;
            }
            let mut any_enabled = false;
            for t in &net.transitions {
                let mut enabled = true;
                for arc in net.arcs_of_trans(t.id) {
                    let cur = m[arc.place.index()];
                    match arc.kind {
                        NetArcKind::Input(w) | NetArcKind::Read(w) => {
                            if cur < w {
                                enabled = false;
                                break;
                            }
                        }
                        NetArcKind::Inhibitor(w) => {
                            if cur >= w {
                                enabled = false;
                                break;
                            }
                        }
                        NetArcKind::Output(_) | NetArcKind::Reset | NetArcKind::BroadcastTo(_) => {}
                    }
                }
                if !enabled {
                    continue;
                }
                any_enabled = true;
                let mut next = m.clone();
                for arc in net.arcs_of_trans(t.id) {
                    if let NetArcKind::Input(w) = arc.kind {
                        next[arc.place.index()] -= w;
                    }
                }
                for arc in net.arcs_of_trans(t.id) {
                    if let NetArcKind::Output(w) = arc.kind {
                        let p = &net.places[arc.place.index()];
                        let sum = next[arc.place.index()].saturating_add(w);
                        next[arc.place.index()] = p.capacity.map_or(sum, |c| sum.min(c));
                    }
                }
                for arc in net.arcs_of_trans(t.id) {
                    if let NetArcKind::Reset = arc.kind {
                        next[arc.place.index()] = 0;
                    }
                }
                for arc in net.arcs_of_trans(t.id) {
                    if let NetArcKind::BroadcastTo(dst) = arc.kind {
                        let moved = next[arc.place.index()];
                        if moved > 0 {
                            next[arc.place.index()] = 0;
                            let dp = &net.places[dst.index()];
                            let sum = next[dst.index()].saturating_add(moved);
                            next[dst.index()] = dp.capacity.map_or(sum, |c| sum.min(c));
                        }
                    }
                }
                if seen.insert(next.clone()) && seen.len() < max_states {
                    queue.push_back(next);
                }
            }
            if !any_enabled && net.is_deadlock_marking(&m) {
                found_deadlock = true;
            }
        }
        (seen.len(), found_deadlock, any_all_finished)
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
        use pn_ir::{CirPredicateDecl, CirStmtOp};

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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
        use pn_ir::{ChannelEndpoint, ChannelKind};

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
                        is_public: false,
                        receiver_mutability: ReceiverMutability::None,
                        receiver_type: None,
                        is_drop_impl: false,
                        is_test_entry: false,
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
                        is_public: false,
                        receiver_mutability: ReceiverMutability::None,
                        receiver_type: None,
                        is_drop_impl: false,
                        is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::MutRef,
                    receiver_type: None,
                    is_drop_impl: true,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::MutRef,
                    receiver_type: None,
                    is_drop_impl: true,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
        use pn_ir::{ChannelEndpoint, ChannelKind};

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
                is_public: false,
                receiver_mutability: ReceiverMutability::None,
                receiver_type: None,
                is_drop_impl: false,
                is_test_entry: false,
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
                is_public: false,
                receiver_mutability: ReceiverMutability::None,
                receiver_type: None,
                is_drop_impl: false,
                is_test_entry: false,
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
        use pn_ir::{AtomicOpKind, AtomicOrd};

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
                is_public: false,
                receiver_mutability: ReceiverMutability::None,
                receiver_type: None,
                is_drop_impl: false,
                is_test_entry: false,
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
                is_public: false,
                receiver_mutability: ReceiverMutability::None,
                receiver_type: None,
                is_drop_impl: false,
                is_test_entry: false,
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
        use pn_ir::SpawnKind;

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

        let mk_waiter = |fid: u32, def_path: pn_ir::Spur, nkey: AliasKey| CirFunc {
            id: fid,
            def_path,
            is_coroutine: true,
            is_entry: false,
            is_concurrent_root: true,
            is_public: false,
            receiver_mutability: ReceiverMutability::None,
            receiver_type: None,
            is_drop_impl: false,
            is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
        use pn_ir::SpawnKind;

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

            let mk_waiter = |fid: u32, def_path: pn_ir::Spur| CirFunc {
                id: fid,
                def_path,
                is_coroutine: false,
                is_entry: false,
                is_concurrent_root: true,
                is_public: false,
                receiver_mutability: ReceiverMutability::None,
                receiver_type: None,
                is_drop_impl: false,
                is_test_entry: false,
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
                        is_public: false,
                        receiver_mutability: ReceiverMutability::None,
                        receiver_type: None,
                        is_drop_impl: false,
                        is_test_entry: false,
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
                is_public: false,
                receiver_mutability: ReceiverMutability::None,
                receiver_type: None,
                is_drop_impl: false,
                is_test_entry: false,
                projected_guards: Vec::new(),
                coroutine_drops: Vec::new(),
                predicates: Vec::new(),
                locals: vec![CirLocal {
                    idx: 1,
                    field: None,
                    var_name: Some(db.intern("rx")),
                    ty_str: ty_rx,
                    tag: Some(PrimitiveLocalTag::ChannelEndpoint {
                        channel_kind: pn_ir::ChannelKind::TokioMpsc { bound: Some(4) },
                        endpoint: pn_ir::ChannelEndpoint::Receiver,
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
            .places
            .iter()
            .find(|p| matches!(p.role, pn_ir::PlaceRoleKind::ChannelClosed(_)))
            .expect("ChannelClosed place must exist");
        let has_set_arc = net.transitions.iter().any(|t| {
            matches!(t.action, pn_ir::SemanticAction::ChannelClose { .. })
                && net.arcs_of_trans(t.id).any(|a| {
                    a.place == closed_place.id && matches!(a.kind, NetArcKind::Output(1))
                })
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                .any(|w| matches!(w, pn_ir::ApproximationWarning::UnresolvedJoinTarget { .. })),
            "expected UnresolvedJoinTarget warning, got {ws:?}"
        );
        assert!(
            ws.iter()
                .any(|w| matches!(w, pn_ir::ApproximationWarning::OpaqueCalleeSkipped { .. })),
            "expected OpaqueCalleeSkipped warning, got {ws:?}"
        );
        assert!(
            ws.iter()
                .any(|w| matches!(w, pn_ir::ApproximationWarning::CleanupPathSimplified { .. })),
            "expected CleanupPathSimplified warning, got {ws:?}"
        );
        assert!(
            ws.iter()
                .any(|w| matches!(w, pn_ir::ApproximationWarning::UnknownAliasConservative { .. })),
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
            !net.places.iter().any(|p| p.name.contains("pure_compute_start")),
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
        assert!(!net.places.iter().any(|p| p.name.contains("lock_pair_start")));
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                                op: pn_ir::AtomicOpKind::Load,
                                ord: pn_ir::AtomicOrd::Relaxed,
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
                                op: pn_ir::AtomicOpKind::Store,
                                ord: pn_ir::AtomicOrd::Relaxed,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
            !net.places.iter().any(|p| p.name.contains("MetricsLogger::init_start")),
            "branching atomic helper must be summarized as InlineGraph without FuncStart(1)"
        );
        let load_units: rustc_hash::FxHashSet<_> = net
            .transitions
            .iter()
            .filter_map(|t| match t.action {
                pn_ir::SemanticAction::AtomicLoad { unit, .. } => Some(unit),
                _ => None,
            })
            .collect();
        let store_units: rustc_hash::FxHashSet<_> = net
            .transitions
            .iter()
            .filter_map(|t| match t.action {
                pn_ir::SemanticAction::AtomicStore { unit, .. } => Some(unit),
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
            !net.places.iter().any(|p| p.name.contains("MyPool::alloc_start")),
            "opaque wrapper helper must not create shared FuncStart(1)"
        );
        assert!(
            db.warnings().iter().any(|w| matches!(
                w,
                pn_ir::ApproximationWarning::OpaqueCalleeSkipped { callee }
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::MutRef,
                    receiver_type: None,
                    is_drop_impl: true,
                    is_test_entry: false,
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
            has_dl,
            "re-locking held mutex on panic unwind cleanup drop path must deadlock"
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                            term: CirTerminator::Panic {
                                unwind: Some(2),
                                anchor: SourceAnchorId::NONE,
                            },
                        },
                        CirBlock {
                            id: 2,
                            is_cleanup: true,
                            ops: Vec::new(),
                            anchor: SourceAnchorId::NONE,
                            term: CirTerminator::LockRelease {
                                guard_key: guard_worker,
                                kind: LockKind::StdMutex,
                                target: Some(3),
                                is_cleanup: true,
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

        let net = compile_cir_to_net(
            &prog,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        let (_states, has_dl) = simulate_net_reachable(&net, 5000);
        assert!(
            !has_dl,
            "clean panic unwind releasing mutex and exiting via unwind_end must not deadlock join"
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
        use pn_ir::{ChannelEndpoint, ChannelKind};
        let mut db = DiagnosticDb::new();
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
            let mut db = DiagnosticDb::new();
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                                op: pn_ir::AtomicOpKind::Rmw,
                                ord: pn_ir::AtomicOrd::SeqCst,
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
            .places
            .iter()
            .find_map(|p| match p.role {
                pn_ir::PlaceRoleKind::UncommittedEffect { unit, .. } => Some((p.id, unit)),
                _ => None,
            })
            .expect("AsyncTimeout inner coroutine must receive an UncommittedEffect place");
        let cancel_t = net
            .transitions
            .iter()
            .find(|t| match &t.action {
                pn_ir::SemanticAction::SelectWinCancel {
                    cancelled_units, ..
                } => cancelled_units.contains(&eff_place.1),
                _ => false,
            })
            .expect("AsyncTimeout must emit a SelectWinCancel transition cancelling inner_func");
        assert!(
            net.arcs_of_trans(cancel_t.id)
                .any(|a| a.place == eff_place.0 && matches!(a.kind, pn_ir::NetArcKind::Reset)),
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
        use pn_ir::{ChannelEndpoint, ChannelKind};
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: true,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: true,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                                    pn_ir::CirSelectBranch::Coroutine(1),
                                    pn_ir::CirSelectBranch::ExternalReady,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                                op: pn_ir::AtomicOpKind::Store,
                                ord: pn_ir::AtomicOrd::SeqCst,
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
            !net.places
                .iter()
                .any(|p| matches!(p.role, pn_ir::PlaceRoleKind::UncommittedEffect { .. })),
            "atomic store after the final .await must NOT emit UncommittedEffect"
        );
    }

    #[test]
    fn branch_may_alias_bridge_lock_does_not_collapse_disjoint_locks() {
        use pn_ir::ResourceKind;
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
                is_public: true,
                receiver_mutability: ReceiverMutability::None,
                receiver_type: None,
                is_drop_impl: false,
                is_test_entry: false,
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
            .transitions
            .iter()
            .filter(|t| t.name.contains("bb4_lock_c"))
            .collect();
        assert_eq!(
            bridge_enters.len(),
            4,
            "expected two-step AcquireTry/AcquireEnter pairs for both candidate mutexes at bb4"
        );
        let bridge_releases: Vec<_> = net
            .transitions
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
                    is_public: false,
                    receiver_mutability: Default::default(),
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: Default::default(),
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: Default::default(),
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
            net.places
                .iter()
                .any(|p| matches!(p.role, pn_ir::PlaceRoleKind::UncommittedEffect { .. })),
            "BarrierWait arm inside select! must allocate an UncommittedEffect place for PN042"
        );
        assert!(
            net.transitions.iter().any(|t| matches!(
                &t.action,
                pn_ir::SemanticAction::SelectWinCancel { cancelled_units, .. } if !cancelled_units.is_empty()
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
        use pn_ir::SpawnKind;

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

            let mk_waiter = |fid: u32, def_path: pn_ir::Spur| CirFunc {
                id: fid,
                def_path,
                is_coroutine: false,
                is_entry: false,
                is_concurrent_root: true,
                is_public: false,
                receiver_mutability: ReceiverMutability::None,
                receiver_type: None,
                is_drop_impl: false,
                is_test_entry: false,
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
                    is_public: false,
                    receiver_mutability: ReceiverMutability::None,
                    receiver_type: None,
                    is_drop_impl: false,
                    is_test_entry: false,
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
                        is_public: false,
                        receiver_mutability: ReceiverMutability::None,
                        receiver_type: None,
                        is_drop_impl: false,
                        is_test_entry: false,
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
                        is_public: false,
                        receiver_mutability: ReceiverMutability::None,
                        receiver_type: None,
                        is_drop_impl: false,
                        is_test_entry: false,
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
                !net.transitions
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
}
