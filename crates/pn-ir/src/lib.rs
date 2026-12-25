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
    AtomicOrd, DiagnosticDb, ExecUnitDecl, ExecUnitId, ExecUnitKind, FileId, ResourceDecl,
    ResourceId, ResourceKind, SourceAnchor, SourceAnchorId, SourceFileEntry,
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
}
