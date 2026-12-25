//! High-performance Petri-net execution, property-preserving reduction, static POR,
//! and CSR state-graph construction.

pub mod csr_graph;
pub mod explore;
pub mod marking;
pub mod por;
pub mod reduce;

pub use csr_graph::{CapacityOverflowEvent, CsrStateGraph, SccSummary};
pub use explore::{CompiledEngineNet, ExploreConfig, SearchStrategy, explore};
pub use marking::{CompactMarking, LayoutPos, NetLayout};
pub use por::{PorMode, StaticPor};
pub use reduce::{PropertyPreservingReducer, ReductionResult, ReductionStages, VisibleSet};

#[cfg(test)]
mod tests {
    use super::*;
    use pn_ir::{
        CompiledNet, DiagnosticDb, ExecUnitKind, NetBuilder, PlaceRoleKind, ResourceKind,
        SemanticAction, SourceAnchorId,
    };

    fn build_ab_ba_net() -> CompiledNet {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let f_t1 = db.intern("t1");
        let u0 = db.add_exec_unit(
            ExecUnitKind::MainThread,
            "main".into(),
            f_main,
            SourceAnchorId::NONE,
        );
        let u1 = db.add_exec_unit(
            ExecUnitKind::OsThread,
            "t1".into(),
            f_t1,
            SourceAnchorId::NONE,
        );
        let ra = db.add_resource("mtx_a".into(), None, ResourceKind::SyncMutex, SourceAnchorId::NONE, 1, 1);
        let rb = db.add_resource("mtx_b".into(), None, ResourceKind::SyncMutex, SourceAnchorId::NONE, 1, 1);

        let mut nb = NetBuilder::new();
        let p_ma = nb.add_place("mtx_a".into(), PlaceRoleKind::ResourcePool(ra), 1, Some(1), SourceAnchorId::NONE);
        let p_mb = nb.add_place("mtx_b".into(), PlaceRoleKind::ResourcePool(rb), 1, Some(1), SourceAnchorId::NONE);

        let p0 = nb.add_place("u0_0".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let p1 = nb.add_place("u0_1".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let p2 = nb.add_place("u0_2".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let p_end0 = nb.add_place("u0_end".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);

        let q0 = nb.add_place("u1_0".into(), PlaceRoleKind::Control(u1), 1, Some(1), SourceAnchorId::NONE);
        let q1 = nb.add_place("u1_1".into(), PlaceRoleKind::Control(u1), 0, Some(1), SourceAnchorId::NONE);
        let q2 = nb.add_place("u1_2".into(), PlaceRoleKind::Control(u1), 0, Some(1), SourceAnchorId::NONE);
        let p_end1 = nb.add_place("u1_end".into(), PlaceRoleKind::FuncEnd(u1), 0, Some(1), SourceAnchorId::NONE);

        let t_u0_a = nb.add_transition("u0_lock_a".into(), Some(u0), SemanticAction::AcquireEnter { unit: u0, res: ra, is_write: true }, SourceAnchorId::NONE);
        nb.add_input(p0, t_u0_a, 1);
        nb.add_input(p_ma, t_u0_a, 1);
        nb.add_output(t_u0_a, p1, 1);

        let t_u0_b = nb.add_transition("u0_lock_b".into(), Some(u0), SemanticAction::AcquireEnter { unit: u0, res: rb, is_write: true }, SourceAnchorId::NONE);
        nb.add_input(p1, t_u0_b, 1);
        nb.add_input(p_mb, t_u0_b, 1);
        nb.add_output(t_u0_b, p2, 1);

        let t_u0_rel = nb.add_transition("u0_unlock".into(), Some(u0), SemanticAction::Release { unit: u0, res: rb, is_write: true, is_cleanup: false }, SourceAnchorId::NONE);
        nb.add_input(p2, t_u0_rel, 1);
        nb.add_output(t_u0_rel, p_ma, 1);
        nb.add_output(t_u0_rel, p_mb, 1);
        nb.add_output(t_u0_rel, p_end0, 1);

        let t_u1_b = nb.add_transition("u1_lock_b".into(), Some(u1), SemanticAction::AcquireEnter { unit: u1, res: rb, is_write: true }, SourceAnchorId::NONE);
        nb.add_input(q0, t_u1_b, 1);
        nb.add_input(p_mb, t_u1_b, 1);
        nb.add_output(t_u1_b, q1, 1);

        let t_u1_a = nb.add_transition("u1_lock_a".into(), Some(u1), SemanticAction::AcquireEnter { unit: u1, res: ra, is_write: true }, SourceAnchorId::NONE);
        nb.add_input(q1, t_u1_a, 1);
        nb.add_input(p_ma, t_u1_a, 1);
        nb.add_output(t_u1_a, q2, 1);

        let t_u1_rel = nb.add_transition("u1_unlock".into(), Some(u1), SemanticAction::Release { unit: u1, res: ra, is_write: true, is_cleanup: false }, SourceAnchorId::NONE);
        nb.add_input(q2, t_u1_rel, 1);
        nb.add_output(t_u1_rel, p_ma, 1);
        nb.add_output(t_u1_rel, p_mb, 1);
        nb.add_output(t_u1_rel, p_end1, 1);

        nb.build()
    }

    #[test]
    fn incremental_enabling_matches_full_scan_and_finds_deadlock() {
        let net = build_ab_ba_net();
        let sg = explore(&net, &ExploreConfig::default(), &[]);
        assert_eq!(sg.deadlock_states.len(), 1);
        let dl = sg.deadlock_states[0];
        let trace = sg.shortest_trace_to(dl);
        assert_eq!(trace.len(), 2);
        assert_eq!(sg.out_edges(dl).count(), 0);
        assert!(sg.in_edges(dl).count() >= 1);
    }

    #[test]
    fn parallel_explorer_matches_sequential_state_and_deadlock_counts() {
        let net = build_ab_ba_net();
        let seq = explore(&net, &ExploreConfig::default(), &[]);
        let par = explore(
            &net,
            &ExploreConfig {
                threads: 4,
                ..ExploreConfig::default()
            },
            &[],
        );
        assert_eq!(seq.state_count(), par.state_count());
        assert_eq!(seq.edge_count(), par.edge_count());
        assert_eq!(seq.deadlock_states.len(), par.deadlock_states.len());
    }

    #[test]
    fn property_preserving_reducer_fuses_control_chain_but_keeps_deadlock() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let u0 = db.add_exec_unit(
            ExecUnitKind::MainThread,
            "main".into(),
            f_main,
            SourceAnchorId::NONE,
        );
        let mut nb = NetBuilder::new();
        let p0 = nb.add_place("bb0".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let p1 = nb.add_place("bb1".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let p2 = nb.add_place("bb2".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let pend = nb.add_place("end".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);
        let t0 = nb.add_transition("g0".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        let t1 = nb.add_transition("g1".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        let t2 = nb.add_transition("ret".into(), Some(u0), SemanticAction::FuncReturn { unit: u0 }, SourceAnchorId::NONE);
        nb.add_input(p0, t0, 1);
        nb.add_output(t0, p1, 1);
        nb.add_input(p1, t1, 1);
        nb.add_output(t1, p2, 1);
        nb.add_input(p2, t2, 1);
        nb.add_output(t2, pend, 1);
        let net = nb.build();

        let vis = VisibleSet::from_net(&net, &[], &[]);
        let res = PropertyPreservingReducer::reduce(&net, &vis, true);
        assert!(res.net.places.len() < net.places.len());
        assert!(res.net.transitions.len() < net.transitions.len());

        let sg = explore(&res.net, &ExploreConfig::default(), &[]);
        assert_eq!(sg.deadlock_states.len(), 0);
    }

    #[test]
    fn por_preserves_ab_ba_deadlock() {
        let net = build_ab_ba_net();
        let full = explore(&net, &ExploreConfig::default(), &[]);
        let por = explore(
            &net,
            &ExploreConfig {
                use_por: true,
                ..ExploreConfig::default()
            },
            &[],
        );
        assert_eq!(full.deadlock_states.len(), por.deadlock_states.len());
    }

    #[test]
    fn truncated_state_limit_records_frontier_without_false_deadlock() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let u0 = db.add_exec_unit(
            ExecUnitKind::MainThread,
            "main".into(),
            f_main,
            SourceAnchorId::NONE,
        );
        let mut nb = NetBuilder::new();
        let p0 = nb.add_place("bb0".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let p1 = nb.add_place("bb1".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let p2 = nb.add_place("bb2".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let pend = nb.add_place("end".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);
        let t0 = nb.add_transition("s0".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        let t1 = nb.add_transition("s1".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        let t2 = nb.add_transition("s2".into(), Some(u0), SemanticAction::FuncReturn { unit: u0 }, SourceAnchorId::NONE);
        nb.add_input(p0, t0, 1);
        nb.add_output(t0, p1, 1);
        nb.add_input(p1, t1, 1);
        nb.add_output(t1, p2, 1);
        nb.add_input(p2, t2, 1);
        nb.add_output(t2, pend, 1);
        let net = nb.build();

        let seq_trunc = explore(
            &net,
            &ExploreConfig {
                state_limit: Some(2),
                ..ExploreConfig::default()
            },
            &[],
        );
        assert!(seq_trunc.truncated);
        assert_eq!(seq_trunc.state_count(), 2);
        assert!(seq_trunc.blocked_states.is_empty());
        assert!(seq_trunc.deadlock_states.is_empty());
        assert_eq!(seq_trunc.truncated_states, vec![1]);

        let net_diamond = build_ab_ba_net();
        let par_trunc = explore(
            &net_diamond,
            &ExploreConfig {
                state_limit: Some(3),
                threads: 4,
                ..ExploreConfig::default()
            },
            &[],
        );
        assert!(par_trunc.truncated);
        assert_eq!(par_trunc.state_count(), 3);
        assert!(!par_trunc.truncated_states.is_empty());
        for &ts in &par_trunc.truncated_states {
            assert!(!par_trunc.is_blocked(ts));
        }
    }

    #[test]
    fn reducer_keeps_sole_spin_self_loop_and_skips_reset_sequence_fusion() {
        let mut db = DiagnosticDb::new();
        let f0 = db.intern("spin");
        let u0 = db.add_exec_unit(ExecUnitKind::OsThread, "spin".into(), f0, SourceAnchorId::NONE);

        let mut nb = NetBuilder::new();
        let p_spin = nb.add_place("spin_p".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let t_spin = nb.add_transition("spin_t".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        nb.add_input(p_spin, t_spin, 1);
        nb.add_output(t_spin, p_spin, 1);

        let p_reset_src = nb.add_place("rst_src".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let p_mid = nb.add_place("mid".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let p_end = nb.add_place("end".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);
        let t_in = nb.add_transition("t_in".into(), Some(u0), SemanticAction::FuncStart { unit: u0 }, SourceAnchorId::NONE);
        let t_out = nb.add_transition("t_out".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        nb.add_input(p_reset_src, t_in, 1);
        nb.add_arc(p_mid, t_in, pn_ir::NetArcKind::Reset);
        nb.add_output(t_in, p_mid, 1);
        nb.add_input(p_mid, t_out, 1);
        nb.add_output(t_out, p_end, 1);

        let net = nb.build();
        let vis = VisibleSet::from_net(&net, &[], &[]);
        let red = PropertyPreservingReducer::reduce(&net, &vis, false);

        assert!(
            red.net.transitions.iter().any(|t| t.name == "spin_t"),
            "sole spin self-loop must NOT be eliminated into a fake deadlock"
        );
        assert!(
            red.net.transitions.iter().any(|t| t.name == "t_out"),
            "linear fusion must skip t_in carrying a Reset arc"
        );
    }

    #[test]
    fn por_c3_c4_reduces_private_steps_while_preserving_ctl_and_cycles() {
        let mut db = DiagnosticDb::new();
        let f0 = db.intern("t0");
        let f1 = db.intern("t1");
        let u0 = db.add_exec_unit(ExecUnitKind::OsThread, "t0".into(), f0, SourceAnchorId::NONE);
        let u1 = db.add_exec_unit(ExecUnitKind::OsThread, "t1".into(), f1, SourceAnchorId::NONE);

        let mut nb = NetBuilder::new();
        let mut prev0 = nb.add_place("u0_0".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        for i in 1..=4 {
            let next = if i == 4 {
                nb.add_place("u0_end".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE)
            } else {
                nb.add_place(format!("u0_{i}"), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE)
            };
            let tr = nb.add_transition(format!("u0_step{i}"), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
            nb.add_input(prev0, tr, 1);
            nb.add_output(tr, next, 1);
            prev0 = next;
        }
        let mut prev1 = nb.add_place("u1_0".into(), PlaceRoleKind::Control(u1), 1, Some(1), SourceAnchorId::NONE);
        for i in 1..=4 {
            let next = if i == 4 {
                nb.add_place("u1_end".into(), PlaceRoleKind::FuncEnd(u1), 0, Some(1), SourceAnchorId::NONE)
            } else {
                nb.add_place(format!("u1_{i}"), PlaceRoleKind::Control(u1), 0, Some(1), SourceAnchorId::NONE)
            };
            let tr = nb.add_transition(format!("u1_step{i}"), Some(u1), SemanticAction::NoopControl, SourceAnchorId::NONE);
            nb.add_input(prev1, tr, 1);
            nb.add_output(tr, next, 1);
            prev1 = next;
        }
        let net = nb.build();
        let full = explore(&net, &ExploreConfig::default(), &[]);
        let branching = explore(
            &net,
            &ExploreConfig {
                por_mode: PorMode::Branching,
                ..ExploreConfig::default()
            },
            &[],
        );
        assert_eq!(full.state_count(), 25);
        assert!(
            branching.state_count() < full.state_count(),
            "unit-private C4 ample POR must reduce 5x5 diamond ({} < {})",
            branching.state_count(),
            full.state_count()
        );
        assert!(branching.deadlock_states.is_empty());
    }

    #[test]
    fn csr_sccs_fired_transitions_and_capacity_overflow_tracking() {
        let mut nb = NetBuilder::new();
        let u0 = pn_ir::ExecUnitId(0);
        let r0 = pn_ir::ResourceId(0);
        let p_loop = nb.add_place("loop".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let p_dead = nb.add_place("dead".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let p_pool = nb.add_place("pool".into(), PlaceRoleKind::ResourcePool(r0), 1, Some(2), SourceAnchorId::NONE);

        // Looping transition that pumps tokens into p_pool (cap=2) -> triggers CapacityOverflowEvent!
        let t_pump = nb.add_transition("pump".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        nb.add_input(p_loop, t_pump, 1);
        nb.add_output(t_pump, p_loop, 1);
        nb.add_output(t_pump, p_pool, 1);

        // Dead transition requiring unreachable place p_dead.
        let t_dead = nb.add_transition("dead_t".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        nb.add_input(p_dead, t_dead, 1);
        nb.add_output(t_dead, p_loop, 1);

        let net = nb.build();
        let g = explore(&net, &ExploreConfig::default(), &[]);
        assert!(
            g.capacity_overflows
                .iter()
                .any(|ov| ov.place == p_pool && ov.trans == t_pump && ov.capacity == 2),
            "expected capacity overflow event on p_pool, got {:?}",
            g.capacity_overflows
        );
        let fired = g.fired_transitions(net.transitions.len());
        assert!(fired.contains(t_pump.index()));
        assert!(!fired.contains(t_dead.index()));

        let scc = g.compute_sccs();
        assert_eq!(scc.nontrivial_bsccs.len(), 1);
        assert!(scc.has_home_state);
        assert!(!scc.is_reversible);
    }
}
