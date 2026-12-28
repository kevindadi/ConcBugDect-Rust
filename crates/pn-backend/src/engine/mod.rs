//! High-performance Petri-net execution, property-preserving structural reduction,
//! static partial-order reduction (POR), and CSR state-graph construction.
//!
//! # Crate Architecture
//! `pn-engine` is pure Rust (zero `rustc_private` dependencies) and implements the state-space
//! backend between `pn-model` ([`crate::ir::CompiledNet`]) and `pn-check` / `pn-report`:
//! - [`marking`]: Hybrid bit-packed 1-safe + bounded `u16` marking storage ([`NetLayout`],
//!   [`CompactMarking`]).
//! - [`reduce`]: Three-stage [`PropertyPreservingReducer`] preserving deadlocks, CTL*/LTL,
//!   BSCC livelock, capacity overflows, and `CirTraceTag` provenance.
//! - [`por`]: Static Stubborn/Ample-Set dependency, conflict, and C2 visibility tables
//!   ([`StaticPor`], [`PorMode`]).
//! - [`mod@explore`]: Bitmask-compiled transition firing ([`CompiledEngineNet`]), sequential
//!   BFS/DFS exploration (with POR cycle proviso, `Safety` sleep sets, and `fail_fast_deadlock`),
//!   and lock-free multi-threaded work-stealing exploration.
//! - [`csr_graph`]: Flat Compressed Sparse Row [`CsrStateGraph`] with exact BFS shortest-path
//!   trees ([`CsrStateGraph::shortest_trace_to`]) and iterative Tarjan SCC/BSCC condensation
//!   ([`CsrStateGraph::compute_sccs`]).

pub mod csr_graph;
pub mod explore;
pub mod marking;
pub mod por;
pub mod reduce;

pub use csr_graph::{CapacityOverflowEvent, CsrStateGraph, SccSummary};
pub use explore::{
    CompiledEngineNet, CompiledNetSystem, ExploreConfig, PnEngineExplorer, SearchStrategy, explore,
};
pub use marking::{CompactMarking, CompactMarkingView, CompactMarkingViewMut, LayoutPos, NetLayout};
pub use por::{PorMode, StaticPor};
pub use reduce::{PropertyPreservingReducer, ReductionResult, ReductionStages, VisibleSet};

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::{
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
        assert!(res.net.num_places() < net.num_places());
        assert!(res.net.num_transitions() < net.num_transitions());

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
        nb.add_arc(p_mid, t_in, crate::ir::NetArcKind::Reset);
        nb.add_output(t_in, p_mid, 1);
        nb.add_input(p_mid, t_out, 1);
        nb.add_output(t_out, p_end, 1);

        let net = nb.build();
        let vis = VisibleSet::from_net(&net, &[], &[]);
        let red = PropertyPreservingReducer::reduce(&net, &vis, false);

        assert!(
            red.net.transitions().iter().any(|t| t.name == "spin_t"),
            "sole spin self-loop must NOT be eliminated into a fake deadlock"
        );
        assert!(
            red.net.transitions().iter().any(|t| t.name == "t_out"),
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
        let u0 = crate::ir::ExecUnitId(0);
        let r0 = crate::ir::ResourceId(0);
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
        let fired = g.fired_transitions(net.num_transitions());
        assert!(fired.contains(t_pump.index()));
        assert!(!fired.contains(t_dead.index()));

        let scc = g.compute_sccs();
        assert_eq!(scc.nontrivial_bsccs.len(), 1);
        assert!(scc.has_home_state);
        assert!(!scc.is_reversible);
    }

    #[test]
    fn parallel_state_limit_has_no_dropped_edges_or_spurious_truncation() {
        // Build a 3-thread x 3-step concurrent cube (4^3 = 64 states) to provoke heavy
        // concurrent try_insert & state_limit contention across 4 worker threads.
        let mut nb = NetBuilder::new();
        for u in 0..3u32 {
            let uid = crate::ir::ExecUnitId(u);
            let mut prev = nb.add_place(
                format!("u{u}_0"),
                PlaceRoleKind::Control(uid),
                1,
                Some(1),
                SourceAnchorId::NONE,
            );
            for step in 1..=3u32 {
                let next = if step == 3 {
                    nb.add_place(
                        format!("u{u}_end"),
                        PlaceRoleKind::FuncEnd(uid),
                        0,
                        Some(1),
                        SourceAnchorId::NONE,
                    )
                } else {
                    nb.add_place(
                        format!("u{u}_{step}"),
                        PlaceRoleKind::Control(uid),
                        0,
                        Some(1),
                        SourceAnchorId::NONE,
                    )
                };
                let t = nb.add_transition(
                    format!("u{u}_t{step}"),
                    Some(uid),
                    SemanticAction::NoopControl,
                    SourceAnchorId::NONE,
                );
                nb.add_input(prev, t, 1);
                nb.add_output(t, next, 1);
                prev = next;
            }
        }
        let net = nb.build();
        let seq = explore(
            &net,
            &ExploreConfig {
                state_limit: None,
                ..ExploreConfig::default()
            },
            &[],
        );
        let total_states = seq.state_count();
        let total_edges = seq.edge_count();
        assert_eq!(total_states, 64);

        // Exact-fit state_limit == total_states: must NEVER spuriously truncate or drop edges.
        for _ in 0..20 {
            let par = explore(
                &net,
                &ExploreConfig {
                    state_limit: Some(total_states),
                    threads: 4,
                    ..ExploreConfig::default()
                },
                &[],
            );
            assert_eq!(par.state_count(), total_states);
            assert_eq!(par.edge_count(), total_edges);
            assert!(!par.truncated, "exact-fit parallel state_limit must not spuriously truncate");
            assert!(par.truncated_states.is_empty());
        }

        // Tight limit == total_states / 2: must reach exact limit, mark truncated, and NEVER drop
        // any edge whose target marking is in the discovered state set.
        let half = total_states / 2;
        let engine = CompiledEngineNet::compile(&net, &[]);
        for _ in 0..20 {
            let par = explore(
                &net,
                &ExploreConfig {
                    state_limit: Some(half),
                    threads: 4,
                    ..ExploreConfig::default()
                },
                &[],
            );
            assert_eq!(par.state_count(), half);
            assert!(par.truncated);
            assert!(!par.truncated_states.is_empty());

            let mut marking_to_id = std::collections::HashMap::with_capacity(par.state_count());
            for (idx, m) in par.states.iter().enumerate() {
                marking_to_id.insert(m.clone(), idx as u32);
            }
            for (src_idx, m) in par.states.iter().enumerate() {
                let out_set: std::collections::HashSet<(u32, crate::ir::TransId)> =
                    par.out_edges(src_idx as u32).collect();
                for tr in engine.enabled_all(m) {
                    let next_m = engine.fire_enabled(m, tr);
                    if let Some(&dst_idx) = marking_to_id.get(&next_m) {
                        assert!(
                            out_set.contains(&(dst_idx, tr)),
                            "parallel explorer dropped edge ({src_idx}, {dst_idx}, {tr:?}) to an existing state"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn onesafe_heavy_output_weight_ge_2_always_records_capacity_overflow() {
        let mut nb = NetBuilder::new();
        let u0 = crate::ir::ExecUnitId(0);
        let r0 = crate::ir::ResourceId(0);
        let p0 = nb.add_place("c0".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let p1 = nb.add_place("c1".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let pend = nb.add_place("end".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);
        let p_one = nb.add_place("one_safe_res".into(), PlaceRoleKind::ResourcePool(r0), 0, Some(1), SourceAnchorId::NONE);

        // Outputs weight 2 onto an EMPTY 1-safe place (pre_tokens = 0, added = 2, cap = 1).
        let t_empty_heavy = nb.add_transition("heavy_on_empty".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        nb.add_input(p0, t_empty_heavy, 1);
        nb.add_output(t_empty_heavy, p1, 1);
        nb.add_output(t_empty_heavy, p_one, 2);

        // Outputs weight 3 onto an ALREADY-MARKED 1-safe place (pre_tokens = 1, added = 3, cap = 1).
        let t_marked_heavy = nb.add_transition("heavy_on_marked".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        nb.add_input(p1, t_marked_heavy, 1);
        nb.add_output(t_marked_heavy, pend, 1);
        nb.add_output(t_marked_heavy, p_one, 3);

        let net = nb.build();
        let g = explore(&net, &ExploreConfig::default(), &[]);
        assert!(
            g.capacity_overflows.iter().any(|ev| {
                ev.place == p_one
                    && ev.trans == t_empty_heavy
                    && ev.pre_tokens == 0
                    && ev.added == 2
                    && ev.capacity == 1
            }),
            "expected exact overflow (pre=0, added=2, cap=1) on empty 1-safe place, got {:?}",
            g.capacity_overflows
        );
        assert!(
            g.capacity_overflows.iter().any(|ev| {
                ev.place == p_one
                    && ev.trans == t_marked_heavy
                    && ev.pre_tokens == 1
                    && ev.added == 3
                    && ev.capacity == 1
            }),
            "expected exact overflow (pre=1, added=3, cap=1) on marked 1-safe place, got {:?}",
            g.capacity_overflows
        );
    }

    #[test]
    fn fail_fast_deadlock_marks_truncated_and_records_unexpanded_frontier() {
        let mut nb = NetBuilder::new();
        let u0 = crate::ir::ExecUnitId(0);
        let p0 = nb.add_place("p0".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let p_dl = nb.add_place("p_dl".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let p_live1 = nb.add_place("p_live1".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let p_live2 = nb.add_place("p_live2".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let p_end = nb.add_place("p_end".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);

        // Listed first so BFS queues `p_dl` before `p_live1` and pops `p_dl` while `p_live1` is still queued.
        let t_dl = nb.add_transition("to_dl".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        nb.add_input(p0, t_dl, 1);
        nb.add_output(t_dl, p_dl, 1);

        let t_l1 = nb.add_transition("to_l1".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        nb.add_input(p0, t_l1, 1);
        nb.add_output(t_l1, p_live1, 1);

        let t_l2 = nb.add_transition("to_l2".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        nb.add_input(p_live1, t_l2, 1);
        nb.add_output(t_l2, p_live2, 1);

        let t_end = nb.add_transition("to_end".into(), Some(u0), SemanticAction::FuncReturn { unit: u0 }, SourceAnchorId::NONE);
        nb.add_input(p_live2, t_end, 1);
        nb.add_output(t_end, p_end, 1);

        let net = nb.build();
        let g = explore(
            &net,
            &ExploreConfig {
                fail_fast_deadlock: true,
                ..ExploreConfig::default()
            },
            &[],
        );
        assert_eq!(g.deadlock_states.len(), 1);
        assert!(g.truncated, "fail_fast_deadlock breaking with queued states must mark truncated=true");
        assert!(
            !g.truncated_states.is_empty(),
            "fail_fast_deadlock must record unexpanded queued states in truncated_states"
        );
        for &ts in &g.truncated_states {
            assert!(!g.is_blocked(ts));
            assert_eq!(g.states[ts as usize].tokens(&g.layout, p_live1), 1);
        }

        // When no queued states remain at the deadlock break, the graph is complete (`truncated == false`).
        let mut nb_only = NetBuilder::new();
        let q0 = nb_only.add_place("q0".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let q_dl = nb_only.add_place("q_dl".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let t_only = nb_only.add_transition("t_only".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        nb_only.add_input(q0, t_only, 1);
        nb_only.add_output(t_only, q_dl, 1);
        let net_only = nb_only.build();
        let g_only = explore(
            &net_only,
            &ExploreConfig {
                fail_fast_deadlock: true,
                ..ExploreConfig::default()
            },
            &[],
        );
        assert_eq!(g_only.deadlock_states.len(), 1);
        assert!(!g_only.truncated);
        assert!(g_only.truncated_states.is_empty());
    }

    #[test]
    fn shortest_trace_to_returns_true_bfs_shortest_path_under_dfs_and_parallel() {
        let mut nb = NetBuilder::new();
        let u0 = crate::ir::ExecUnitId(0);
        let p0 = nb.add_place("p0".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let p_goal = nb.add_place("p_goal".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);

        // 1-step shortcut listed FIRST, then a 5-step long path listed SECOND so DFS (`pop_back`)
        // explores the 5-step chain first and discovers `p_goal` at DFS depth 5.
        let t_short = nb.add_transition("t_short".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        nb.add_input(p0, t_short, 1);
        nb.add_output(t_short, p_goal, 1);

        let mut prev = p0;
        for i in 0..5u32 {
            let next = if i == 4 {
                p_goal
            } else {
                nb.add_place(format!("long_{i}"), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE)
            };
            let t = nb.add_transition(format!("t_long_{i}"), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
            nb.add_input(prev, t, 1);
            nb.add_output(t, next, 1);
            prev = next;
        }

        let net = nb.build();
        for cfg in [
            ExploreConfig { strategy: SearchStrategy::Bfs, ..ExploreConfig::default() },
            ExploreConfig { strategy: SearchStrategy::Dfs, ..ExploreConfig::default() },
            ExploreConfig { threads: 4, ..ExploreConfig::default() },
        ] {
            let g = explore(&net, &cfg, &[]);
            assert_eq!(g.deadlock_states.len(), 1);
            let dl = g.deadlock_states[0];
            let trace = g.shortest_trace_to(dl);
            assert_eq!(
                trace.len(),
                1,
                "shortest_trace_to must return true 1-step BFS shortest path under {cfg:?}, got {trace:?}"
            );
            assert_eq!(trace[0].0, g.initial);
            assert_eq!(trace[0].1, t_short);
            assert_eq!(trace[0].2, dl);
        }
    }

    #[test]
    fn unipn_state_graph_explorer_and_net_reducer_traits_work_end_to_end() {
        use unipn::{
            BidirStateGraph, PreservedSet, StateExplorer, StateGraph, find_deadlocks_in,
            unfired_transitions_in,
        };

        // 1. StateExplorer + StateGraph + BidirStateGraph on AB-BA deadlock net.
        let net = build_ab_ba_net();
        let sys = CompiledNetSystem::new(&net);
        let explorer = PnEngineExplorer::new(ExploreConfig::default(), Vec::new());
        let graph = explorer.explore(&sys, sys.initial_state()).unwrap();

        assert_eq!(StateGraph::state_count(&graph), graph.states.len());
        assert_eq!(StateGraph::edge_count(&graph), graph.out_targets.len());
        assert_eq!(StateGraph::initial_state(&graph), 0);
        assert!(!StateGraph::is_truncated(&graph));
        assert_eq!(StateGraph::blocked_states(&graph).len(), graph.blocked_states.len());

        let dls = find_deadlocks_in(&graph, |m| {
            let mut buf = vec![0u16; graph.layout.num_places];
            m.unpack_into(&graph.layout, &mut buf);
            net.is_deadlock_marking(&buf)
        });
        assert_eq!(dls.len(), 1);
        let trace = StateGraph::trace_to(&graph, dls[0]);
        assert_eq!(trace.len(), 2);

        // BidirStateGraph reverse edges agree with forward edges.
        let mut in_count = 0usize;
        BidirStateGraph::for_each_in_edge(&graph, dls[0], |_, _| in_count += 1);
        assert!(in_count >= 1);

        let typed = net.to_typed_unipn(None);
        let dead_t = unfired_transitions_in(&typed.net, &graph);
        assert!(dead_t.is_empty(), "every transition fires in some interleaving");

        // 2. NetReducer via `UniversalModel::reduce_with` fuses control chain and honors PreservedSet.
        let mut nb = NetBuilder::new();
        let u0 = crate::ir::ExecUnitId(0);
        let p0 = nb.add_place("p0".into(), PlaceRoleKind::FuncStart(u0), 1, Some(1), SourceAnchorId::NONE);
        let p1 = nb.add_place("p1".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let p2 = nb.add_place("p2".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let p3 = nb.add_place("p3".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);
        nb.entry_start = Some(p0);
        nb.entry_end = Some(p3);
        let t0 = nb.add_transition("t0".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        let t1 = nb.add_transition("t1".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        let t2 = nb.add_transition("t2".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        nb.add_input(p0, t0, 1);
        nb.add_output(t0, p1, 1);
        nb.add_input(p1, t1, 1);
        nb.add_output(t1, p2, 1);
        nb.add_input(p2, t2, 1);
        nb.add_output(t2, p3, 1);

        let chain_net = nb.build();
        let chain_typed = chain_net.to_typed_unipn(None);

        let red_unprotected = chain_typed.reduce_with(&PropertyPreservingReducer, &PreservedSet::new());
        assert!(red_unprotected.removed_places >= 1);
        assert!(red_unprotected.model.validate().is_ok());

        // Preserving `p1` prevents it from being eliminated.
        let mut preserved = PreservedSet::new();
        preserved.preserve_place(unipn::PlaceId(p1.index()));
        let red_protected = chain_typed.reduce_with(&PropertyPreservingReducer, &preserved);
        assert!(
            red_protected.place_map[p1.index()].is_some(),
            "PreservedSet place must survive NetReducer"
        );
    }

    #[test]
    fn unipn_multi_formalism_traits_work_across_pn_engine() {
        use unipn::analysis::invariants::{FarkasLimits, p_semiflows};
        use unipn::{
            AnalysisConfig, CapacityClampEvent, CountMarkingMut, CountMarkingView,
            FnStopCondition, IndependenceAmpleSelector, ModelReducer, ObservableTransitionSystem,
            PorExplorer, PorPreservation, PreservedSet, ProfileFlag, StateExplorer, StateGraph,
            compute_sccs_in,
        };

        // 1. CompactMarkingView / CompactMarkingViewMut as CountMarkingView / CountMarkingMut.
        let net = build_ab_ba_net();
        let typed = net.to_typed_unipn(None);
        let layout = NetLayout::from_net(&net);
        let mut m = CompactMarking::initial(&net, &layout);
        let m_view = m.view(&layout);
        assert_eq!(m_view.num_places(), net.num_places());
        assert_eq!(m_view.tokens_opt(unipn::PlaceId(0)), Some(1));
        let allowed = net.allowed_terminal_places();
        assert!(m_view.has_tokens_outside(&allowed));
        let mut clean_m = CompactMarking::zero(&layout);
        clean_m.set_tokens(&layout, crate::ir::PlaceId(5), 1); // u0_end (FuncEnd)
        assert!(!clean_m.view(&layout).has_tokens_outside(&allowed));
        let semiflows = p_semiflows(&typed.net, FarkasLimits::default()).expect("p_semiflows");
        assert!(!semiflows.is_empty());
        let init_sum = semiflows[0].weighted_sum_view(&m_view);
        assert!(init_sum.is_some());
        {
            let mut mut_view = m.view_mut(&layout);
            assert!(mut_view.set_tokens(unipn::PlaceId(0), 0));
            assert!(!mut_view.set_tokens(unipn::PlaceId(999), 1));
            assert_eq!(mut_view.tokens_opt(unipn::PlaceId(0)), Some(0));
        }
        assert_eq!(m.tokens(&layout, crate::ir::PlaceId(0)), 0);

        // 2. ObservableTransitionSystem emits CapacityClampEvent on saturated 1-safe output.
        let mut ov_b = NetBuilder::new();
        let u0 = crate::ir::ExecUnitId(0);
        let p_src = ov_b.add_place("src".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let p_dst = ov_b.add_place("dst".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let t_ov = ov_b.add_transition("overflow".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        ov_b.add_input(p_src, t_ov, 1);
        ov_b.add_output(t_ov, p_dst, 1);
        let ov_net = ov_b.build();
        let ov_sys = CompiledNetSystem::new(&ov_net);
        let mut events: Vec<CapacityClampEvent> = Vec::new();
        let next = ov_sys.fire_observed(
            &ov_sys.initial_state(),
            &unipn::TransitionId(t_ov.index()),
            &mut events,
        );
        assert!(next.is_some());
        assert_eq!(events.len(), 1);
        assert_eq!(events[0].place, unipn::PlaceId(p_dst.index()));
        assert_eq!(events[0].capacity, 1);

        // 3. PnEngineExplorer::explore_with_stop populates truncated_states + compute_sccs_in parity.
        let sys = CompiledNetSystem::new(&net);
        let explorer = PnEngineExplorer::new(ExploreConfig::default(), Vec::new());
        let full = explorer.explore(&sys, sys.initial_state()).unwrap();
        let scc_local = full.compute_sccs();
        let scc_unipn = compute_sccs_in(&full);
        assert_eq!(scc_unipn.sccs.len(), scc_local.sccs.len());
        assert_eq!(scc_unipn.bsccs.len(), scc_local.bsccs.len());
        assert_eq!(scc_unipn.is_reversible, scc_local.is_reversible);
        assert_eq!(scc_unipn.has_home_state, scc_local.has_home_state);

        let stopped = explorer.explore_with_stop(
            &sys,
            sys.initial_state(),
            &FnStopCondition(|_: &CompactMarking, idx: usize, _: bool| idx == 0),
        );
        assert!(StateGraph::is_truncated(&stopped));
        assert!(!StateGraph::truncated_states(&stopped).is_empty());
        assert!(StateGraph::is_truncated_frontier(&stopped, 0));

        // 4. StaticPor plugged into UniPN's PorExplorer via IndependenceRelation.
        let por = StaticPor::build(&net, &[]);
        let selector = IndependenceAmpleSelector::new(por);
        let por_explorer = PorExplorer::new(
            AnalysisConfig::default(),
            PorPreservation::Branching,
            selector,
        );
        let por_graph = por_explorer.explore(&sys, sys.initial_state()).unwrap();
        assert!(!por_graph.blocked_states().is_empty());
        assert!(por_graph.state_count() <= full.state_count());

        // 5. PropertyPreservingReducer as ModelReducer skips unsupported profiles safely.
        let mut cb = NetBuilder::new();
        let p0 = cb.add_place("p0".into(), PlaceRoleKind::FuncStart(u0), 1, Some(1), SourceAnchorId::NONE);
        let p1 = cb.add_place("p1".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let p2 = cb.add_place("p2".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let p3 = cb.add_place("p3".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);
        cb.entry_start = Some(p0);
        cb.entry_end = Some(p3);
        let t0 = cb.add_transition("t0".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        let t1 = cb.add_transition("t1".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        let t2 = cb.add_transition("t2".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        cb.add_input(p0, t0, 1);
        cb.add_output(t0, p1, 1);
        cb.add_input(p1, t1, 1);
        cb.add_output(t1, p2, 1);
        cb.add_input(p2, t2, 1);
        cb.add_output(t2, p3, 1);
        let chain_net = cb.build();
        let chain_typed = chain_net.to_typed_unipn(None);

        let reduced_lpn = chain_typed.reduce_model_with(&PropertyPreservingReducer, &PreservedSet::new());
        assert!(reduced_lpn.removed_places >= 1);
        assert!(
            PropertyPreservingReducer
                .supported_profiles()
                .contains(ProfileFlag::Labeled)
        );

        // Direct schema-generic `Net::reduce_with` on `ConcBugNet` without UniversalModel lifting.
        let direct_reduced = chain_net.net.reduce_with(
            &chain_net.initial,
            &PropertyPreservingReducer,
            &PreservedSet::new(),
        );
        assert!(direct_reduced.removed_places >= 1);

        let mut timed_model = chain_typed.clone();
        timed_model.profiles |= ProfileFlag::Time;
        let skipped = timed_model.reduce_model_with(&PropertyPreservingReducer, &PreservedSet::new());
        assert_eq!(skipped.removed_places, 0);
        assert_eq!(skipped.removed_transitions, 0);
        assert_eq!(skipped.model.net.num_places(), timed_model.net.num_places());
    }
}
