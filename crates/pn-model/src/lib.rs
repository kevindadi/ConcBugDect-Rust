//! Extensible concurrency-primitive modeling plugins and O(N) alias unification.

pub mod alias_unifier;
pub mod atomics;
pub mod channels;
pub mod condvar_sync;
pub mod plugin;
pub mod shared_mem;
pub mod sync_locks;
pub mod tasks;
pub mod tokio_async;

pub use plugin::{
    ChannelPlaces, DEFAULT_CHANNEL_CAPACITY, DEFAULT_RWLOCK_CAPACITY, LowerOptions, LoweringCtx,
    ModelRegistry, PrimitiveModel, ResourceTable, compile_cir_to_net,
};

#[cfg(test)]
mod tests {
    use super::*;
    use pn_ir::{
        AliasKey, CirBlock, CirFunc, CirLocal, CirProgram, CirTerminator, DiagnosticDb, LockKind,
        PointsToIndex, PrimitiveLocalTag, SourceAnchorId, SpawnKind,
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
}
