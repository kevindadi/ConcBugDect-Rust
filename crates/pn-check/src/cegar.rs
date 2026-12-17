use pn_ir::{CirTraceTag, CompiledNet, ExecUnitId, SemanticAction};
use rustc_hash::FxHashMap;

use crate::detectors::CheckReport;

/// Inspects counterexample witness traces in `report` and identifies any inactive
/// `(func_id, pred_id)` lazy predicates whose path-condition transitions conflict along
/// a reported bug trace.
///
/// A conflict occurs when an execution unit executes `PredAssign(variant = Some(v))`
/// (or previously took a `PredGuard(variant = v)` branch without an intervening re-assignment
/// or `FuncStart`) and later takes `PredGuard(variant = v')` with `v != v'`.
pub fn find_spurious_predicates(net: &CompiledNet, report: &CheckReport) -> Vec<(u32, u32)> {
    let mut spurious: Vec<(u32, u32)> = Vec::new();

    for finding in &report.findings {
        let Some(trace) = &finding.trace else {
            continue;
        };
        let mut state: FxHashMap<(ExecUnitId, u32, u32), Option<u8>> = FxHashMap::default();
        for step in &trace.steps {
            let Some(tm) = net.transitions.get(step.trans.index()) else {
                continue;
            };
            if let SemanticAction::FuncStart { unit } = tm.action {
                state.retain(|&(u, _, _), _| u != unit);
            }
            let Some(unit) = tm.unit else {
                continue;
            };
            for &tag in &tm.cir_trace_tags {
                match tag {
                    CirTraceTag::PredAssign {
                        func_id,
                        pred_id,
                        variant,
                    } => {
                        state.insert((unit, func_id, pred_id), variant);
                    }
                    CirTraceTag::PredGuard {
                        func_id,
                        pred_id,
                        variant,
                    } => {
                        let key = (unit, func_id, pred_id);
                        match state.get(&key).copied().flatten() {
                            Some(prev) if prev != variant => {
                                spurious.push((func_id, pred_id));
                            }
                            None => {
                                state.insert(key, Some(variant));
                            }
                            _ => {}
                        }
                    }
                }
            }
        }
    }

    spurious.sort_unstable();
    spurious.dedup();
    spurious
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::detectors::{CheckConfig, CheckMode, FindingKind, run_checks};
    use pn_engine::{ExploreConfig, explore};
    use pn_ir::{DiagnosticDb, ExecUnitKind, NetBuilder, PlaceRoleKind, SourceAnchorId};

    #[test]
    fn find_spurious_predicates_flags_conflicting_assign_and_guard_tags() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("worker");
        let u0 = db.add_exec_unit(
            ExecUnitKind::MainThread,
            "worker".into(),
            f_main,
            SourceAnchorId::NONE,
        );
        let mtx = db.add_resource(
            "mtx".into(),
            None,
            pn_ir::ResourceKind::SyncMutex,
            SourceAnchorId::NONE,
            1,
            1,
        );

        let build_net = |refined: bool| -> CompiledNet {
            let mut b = NetBuilder::new();
            let p_start = b.add_place("start".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
            let p_assigned = b.add_place("assigned".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
            let p_end = b.add_place("end".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);
            let p_mtx = b.add_place("mtx".into(), PlaceRoleKind::ResourcePool(mtx), 1, Some(1), SourceAnchorId::NONE);
            let p_dead = b.add_place("u0_wait".into(), PlaceRoleKind::ContendWait { unit: u0, res: mtx }, 0, Some(1), SourceAnchorId::NONE);

            let t_assign = b.add_transition("assign_mode0".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
            b.add_transition_tag(
                t_assign,
                CirTraceTag::PredAssign {
                    func_id: 0,
                    pred_id: 0,
                    variant: Some(0),
                },
            );
            b.add_input(p_start, t_assign, 1);
            b.add_output(t_assign, p_assigned, 1);

            let p_pred0 = refined.then(|| {
                b.add_place(
                    "pred0".into(),
                    PlaceRoleKind::PredicateFlag { id: 0, variant: 0 },
                    1,
                    Some(1),
                    SourceAnchorId::NONE,
                )
            });
            let p_pred1 = refined.then(|| {
                b.add_place(
                    "pred1".into(),
                    PlaceRoleKind::PredicateFlag { id: 0, variant: 1 },
                    0,
                    Some(1),
                    SourceAnchorId::NONE,
                )
            });
            if let Some(pp0) = p_pred0 {
                b.add_arc(pp0, t_assign, pn_ir::NetArcKind::Read(1));
            }

            let t_arm0 = b.add_transition("arm0_ok".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
            b.add_transition_tag(t_arm0, CirTraceTag::PredGuard { func_id: 0, pred_id: 0, variant: 0 });
            b.add_input(p_assigned, t_arm0, 1);
            if let Some(pp0) = p_pred0 {
                b.add_arc(pp0, t_arm0, pn_ir::NetArcKind::Read(1));
            }
            b.add_output(t_arm0, p_end, 1);

            // Infeasible branch variant 1 blocks on unavailable mtx.
            let t_arm1 = b.add_transition("arm1_bad".into(), Some(u0), SemanticAction::AcquireTry { unit: u0, res: mtx, is_write: true }, SourceAnchorId::NONE);
            b.add_transition_tag(t_arm1, CirTraceTag::PredGuard { func_id: 0, pred_id: 0, variant: 1 });
            b.add_input(p_assigned, t_arm1, 1);
            b.add_input(p_mtx, t_arm1, 1); // consume mtx then wait on p_dead forever
            if let Some(pp1) = p_pred1 {
                b.add_arc(pp1, t_arm1, pn_ir::NetArcKind::Read(1));
            }
            b.add_output(t_arm1, p_dead, 1);

            b.build()
        };

        let net_coarse = build_net(false);
        let graph_coarse = explore(&net_coarse, &ExploreConfig::default(), &[]);
        let cfg = CheckConfig {
            modes: vec![CheckMode::Deadlock],
            ..CheckConfig::default()
        };
        let report_coarse = run_checks(&net_coarse, &db, &graph_coarse, &cfg);
        assert!(
            report_coarse
                .findings
                .iter()
                .any(|f| matches!(f.kind, FindingKind::GlobalDeadlock))
        );
        let spurious = find_spurious_predicates(&net_coarse, &report_coarse);
        assert_eq!(spurious, vec![(0, 0)]);

        let net_refined = build_net(true);
        let graph_refined = explore(&net_refined, &ExploreConfig::default(), &[]);
        let report_refined = run_checks(&net_refined, &db, &graph_refined, &cfg);
        assert!(
            report_refined.findings.is_empty(),
            "CEGAR refinement of spurious predicate (0,0) must eliminate false deadlock"
        );
    }
}
