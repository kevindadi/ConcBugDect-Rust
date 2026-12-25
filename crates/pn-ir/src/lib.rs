//! Core compiler-independent IR, interned diagnostic symbol database, and compiled Petri-net model.

pub mod cir;
pub mod db;
pub mod net;
pub mod validate;
pub mod warning;

pub use lasso::Spur;

pub use cir::{
    AliasKey, AtomicOpKind, ChannelEndpoint, ChannelKind, CirBlock, CirCoroutineDropVariant,
    CirDropRelease, CirFunc, CirLocal, CirPredicateDecl, CirProgram, CirSelectBranch, CirStmtOp,
    CirTerminator, FutureAcquireKind, LockKind, PointsToIndex, PrimitiveLocalTag, SpawnKind,
};
pub use db::{
    AtomicOrd, DiagnosticDb, DiagnosticSnapshot, ExecUnitDecl, ExecUnitId, ExecUnitKind, FileId,
    ResourceDecl, ResourceId, ResourceKind, SourceAnchor, SourceAnchorId, SourceFileEntry,
};
pub use net::{
    CirTraceTag, CompiledNet, NetArc, NetArcKind, NetBuilder, PlaceId, PlaceMeta, PlaceRoleKind,
    SemanticAction, SharedAccessEvent, TransId, TransMeta, UncommittedEffectKind,
};
pub use validate::{ValidationIssue, validate_cir, validate_net};
pub use warning::{ApproximationWarning, ConfidenceLevel};

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn diagnostic_db_interns_files_anchors_and_resources() {
        let mut db = DiagnosticDb::new();
        let file = db.register_file("src/main.rs", Some("fn main() {}".into()));
        let fn_sym = db.intern("demo::main");
        let var_sym = db.intern("mtx_a");
        let anchor = db.add_anchor(SourceAnchor {
            file,
            byte_start: 0,
            byte_end: 10,
            start_line: 3,
            start_col: 5,
            end_line: 3,
            end_col: 15,
            enclosing_fn: fn_sym,
            var_name: Some(var_sym),
            ..Default::default()
        });
        let res = db.add_resource(
            "mtx_a".to_string(),
            Some(var_sym),
            ResourceKind::SyncMutex,
            anchor,
            1,
            1,
        );
        assert_eq!(db.format_anchor(anchor), "src/main.rs:3:5");
        assert_eq!(db.resource(res).unwrap().display_name, "mtx_a");
        assert_eq!(db.confidence(), ConfidenceLevel::High);
    }

    #[test]
    fn net_builder_merges_parallel_arcs_and_detects_deadlock_marking() {
        let mut db = DiagnosticDb::new();
        let main_fn = db.intern("main");
        let u0 = db.add_exec_unit(
            ExecUnitKind::MainThread,
            "main".into(),
            main_fn,
            SourceAnchorId::NONE,
        );
        let r0 = db.add_resource(
            "m".into(),
            None,
            ResourceKind::SyncMutex,
            SourceAnchorId::NONE,
            1,
            1,
        );
        let mut nb = NetBuilder::new();
        let p_ctrl = nb.add_place(
            "bb0".into(),
            PlaceRoleKind::Control(u0),
            1,
            Some(1),
            SourceAnchorId::NONE,
        );
        let p_end = nb.add_place(
            "end".into(),
            PlaceRoleKind::FuncEnd(u0),
            0,
            Some(1),
            SourceAnchorId::NONE,
        );
        let p_mtx = nb.add_place(
            "m".into(),
            PlaceRoleKind::ResourcePool(r0),
            1,
            Some(1),
            SourceAnchorId::NONE,
        );
        let t = nb.add_transition(
            "lock".into(),
            Some(u0),
            SemanticAction::AcquireEnter {
                unit: u0,
                res: r0,
                is_write: true,
            },
            SourceAnchorId::NONE,
        );
        nb.add_input(p_ctrl, t, 1);
        nb.add_input(p_mtx, t, 1);
        nb.add_output(t, p_end, 1);
        let net = nb.build();
        assert_eq!(net.arcs_of_trans(t).count(), 3);
        assert!(net.is_deadlock_marking(&[1, 0, 0]));
        assert!(!net.is_deadlock_marking(&[0, 1, 0]));
        assert!(net.all_units_finished(&[0, 1, 0]));
    }

    #[test]
    fn points_to_may_alias_honors_conservative_on_empty_flag() {
        let mut pts = PointsToIndex::default();
        let mut bm = roaring::RoaringBitmap::new();
        bm.insert(1);
        let k_known = AliasKey::new(0, 1);
        let k_unknown = AliasKey::new(1, 2);
        pts.insert_points_to(k_known, bm);

        assert!(pts.may_alias(&k_known, &k_unknown, true));
        assert!(!pts.may_alias(&k_known, &k_unknown, false));
    }

    #[test]
    fn cir_net_and_diagnostic_snapshot_roundtrip_json() {
        let mut db = DiagnosticDb::new();
        let file = db.register_file("src/main.rs", None);
        let main_sym = db.intern("demo::main");
        let mtx_sym = db.intern("mtx");
        let anchor = db.add_anchor(SourceAnchor {
            file,
            start_line: 4,
            start_col: 9,
            end_line: 4,
            end_col: 18,
            enclosing_fn: main_sym,
            var_name: Some(mtx_sym),
            ..Default::default()
        });
        let u0 = db.add_exec_unit(ExecUnitKind::MainThread, "main".into(), main_sym, anchor);
        let r0 = db.add_resource("mtx".into(), Some(mtx_sym), ResourceKind::SyncMutex, anchor, 1, 1);

        let mut pts = PointsToIndex::default();
        let mut bm = roaring::RoaringBitmap::new();
        bm.insert(7);
        pts.insert_points_to(AliasKey::new(0, 1), bm);
        pts.insert_type_param_group(AliasKey::new(0, 2), 3);

        let cir = CirProgram {
            crate_name: "demo".into(),
            entry_func: Some(0),
            funcs: vec![CirFunc {
                id: 0,
                def_path: main_sym,
                is_coroutine: false,
                is_entry: true,
                is_concurrent_root: true,
                locals: Vec::new(),
                projected_guards: Vec::new(),
                coroutine_drops: Vec::new(),
                predicates: Vec::new(),
                blocks: vec![CirBlock {
                    id: 0,
                    is_cleanup: false,
                    ops: Vec::new(),
                    term: CirTerminator::Return {
                        is_poll_pending: false,
                        suspend_resume_bb: None,
                        anchor,
                    },
                    anchor,
                }],
            }],
            pts,
            embedded_specs: Vec::new(),
        };

        let mut nb = NetBuilder::new();
        let p0 = nb.add_place("start".into(), PlaceRoleKind::FuncStart(u0), 1, Some(1), anchor);
        let p1 = nb.add_place("end".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), anchor);
        let pm = nb.add_place("mtx".into(), PlaceRoleKind::ResourcePool(r0), 1, Some(1), anchor);
        let t0 = nb.add_transition("step".into(), Some(u0), SemanticAction::NoopControl, anchor);
        nb.add_input(p0, t0, 1);
        nb.add_input(pm, t0, 1);
        nb.add_output(t0, pm, 1);
        nb.add_output(t0, p1, 1);
        nb.entry_start = Some(p0);
        nb.entry_end = Some(p1);
        let net = nb.build();

        let snap = db.snapshot();
        let cir_json = serde_json::to_string(&cir).expect("serialize CirProgram");
        let net_json = serde_json::to_string(&net).expect("serialize CompiledNet");
        let snap_json = serde_json::to_string(&snap).expect("serialize DiagnosticSnapshot");

        let cir2: CirProgram = serde_json::from_str(&cir_json).expect("deserialize CirProgram");
        let net2: CompiledNet = serde_json::from_str(&net_json).expect("deserialize CompiledNet");
        let snap2: DiagnosticSnapshot =
            serde_json::from_str(&snap_json).expect("deserialize DiagnosticSnapshot");

        assert_eq!(cir2.funcs.len(), 1);
        assert_eq!(snap2.resolve(cir2.funcs[0].def_path), Some("demo::main"));
        assert!(cir2.pts.points_to.contains_key(&AliasKey::new(0, 1)));
        assert_eq!(net2.places.len(), 3);
        assert_eq!(net2.transitions.len(), 1);
        assert!(validate_cir(&cir2).is_empty());
        assert!(validate_net(&net2, Some(&snap2.to_diagnostic_db())).is_empty());
    }
}
