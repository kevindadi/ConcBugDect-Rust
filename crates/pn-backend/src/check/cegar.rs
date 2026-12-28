//! Lazy-predicate Counterexample-Guided Abstraction Refinement (CEGAR) trace checker.
//!
//! # Algorithm
//! Inspects counterexample traces in a [`CheckReport`] and replays each unit's
//! [`CirTraceTag::PredAssign`] and [`CirTraceTag::PredGuard`] path-condition provenance tags:
//! - Tracks per-`(ExecUnitId, func_id, pred_id)` predicate state (`None` = explicitly unknown
//!   after `PredAssign { variant: None }`, `Some(v)` = known variant `v`, absent = initial
//!   function-entry value from `initial_variants` if provided).
//! - Clears a unit's entries upon `SemanticAction::FuncStart { unit }` so fresh function
//!   invocations re-read their initial variant.
//! - For infinite lasso traces ([`TraceKind::Lasso { stem_len }`]), replays the cycle segment
//!   `steps[stem_len..]` a second time to detect wrap-around contradictions where the tail of
//!   the loop assigns a variant that conflicts with a guard at the head of the next iteration.

use std::collections::HashMap;
use std::hash::BuildHasher;

use crate::ir::{CirTraceTag, CompiledNet, ExecUnitId, SemanticAction};
use rustc_hash::FxHashMap;

use crate::check::ast::{TraceKind, TraceStep};
use crate::check::detectors::CheckReport;

/// Inspects counterexample witness traces in `report` and identifies any inactive
/// `(func_id, pred_id)` lazy predicates whose path-condition transitions conflict along
/// a reported bug trace.
///
/// Backwards-compatible wrapper around [`find_spurious_predicates_with_initial`] with no
/// pre-populated entry variants.
pub fn find_spurious_predicates(net: &CompiledNet, report: &CheckReport) -> Vec<(u32, u32)> {
    let empty: FxHashMap<(u32, u32), u8> = FxHashMap::default();
    find_spurious_predicates_with_initial(net, report, &empty)
}

/// Inspects counterexample witness traces in `report` using optional function-entry
/// `initial_variants` (`(func_id, pred_id) -> initial_variant`) and identifies any inactive
/// `(func_id, pred_id)` lazy predicates whose path-condition transitions conflict along a
/// reported bug trace (including second-iteration wrap-around conflicts on lasso cycles).
///
/// A conflict occurs when an execution unit observes `PredGuard(variant = v')` while its
/// current predicate value—from a prior `PredAssign(Some(v))`, a prior `PredGuard(v)`, or
/// `initial_variants` when untouched since unit entry / last `FuncStart`—is `Some(v)` with
/// `v != v'`.
pub fn find_spurious_predicates_with_initial<S: BuildHasher>(
    net: &CompiledNet,
    report: &CheckReport,
    initial_variants: &HashMap<(u32, u32), u8, S>,
) -> Vec<(u32, u32)> {
    let mut spurious: Vec<(u32, u32)> = Vec::new();

    for finding in &report.findings {
        let Some(trace) = &finding.trace else {
            continue;
        };
        let mut state: FxHashMap<(ExecUnitId, u32, u32), Option<u8>> = FxHashMap::default();

        let mut replay_step = |step: &TraceStep| {
            let Some(tm) = net.transitions().get(step.trans.index()) else {
                return;
            };
            if let SemanticAction::FuncStart { unit } = tm.label.action {
                state.retain(|&(u, _, _), _| u != unit);
            }
            let Some(unit) = tm.label.unit else {
                return;
            };
            for &tag in &tm.label.cir_trace_tags {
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
                        match state.get(&key) {
                            Some(&Some(prev)) => {
                                if prev != variant {
                                    spurious.push((func_id, pred_id));
                                }
                            }
                            Some(&None) => {
                                // Explicitly assigned unknown (`None`); adopt observed branch variant.
                                state.insert(key, Some(variant));
                            }
                            None => {
                                // First observation since unit start / last `FuncStart`.
                                if let Some(&init_v) = initial_variants.get(&(func_id, pred_id)) {
                                    if init_v != variant {
                                        spurious.push((func_id, pred_id));
                                    } else {
                                        state.insert(key, Some(variant));
                                    }
                                } else {
                                    state.insert(key, Some(variant));
                                }
                            }
                        }
                    }
                }
            }
        };

        for step in &trace.steps {
            replay_step(step);
        }
        // Unroll lasso loop once more to detect wrap-around conflicts between the end of
        // iteration 1 and guards at the beginning of iteration 2.
        if let TraceKind::Lasso { stem_len } = trace.kind
            && stem_len < trace.steps.len()
        {
            for step in &trace.steps[stem_len..] {
                replay_step(step);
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
    use crate::check::detectors::{CheckConfig, CheckMode, FindingKind, run_checks};
    use crate::engine::{ExploreConfig, explore};
    use crate::ir::{DiagnosticDb, ExecUnitKind, NetBuilder, PlaceRoleKind, SourceAnchorId};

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
            crate::ir::ResourceKind::SyncMutex,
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
                b.add_arc(pp0, t_assign, crate::ir::NetArcKind::Read(1));
            }

            let t_arm0 = b.add_transition("arm0_ok".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
            b.add_transition_tag(t_arm0, CirTraceTag::PredGuard { func_id: 0, pred_id: 0, variant: 0 });
            b.add_input(p_assigned, t_arm0, 1);
            if let Some(pp0) = p_pred0 {
                b.add_arc(pp0, t_arm0, crate::ir::NetArcKind::Read(1));
            }
            b.add_output(t_arm0, p_end, 1);

            // Infeasible branch variant 1 blocks on unavailable mtx.
            let t_arm1 = b.add_transition("arm1_bad".into(), Some(u0), SemanticAction::AcquireTry { unit: u0, res: mtx, is_write: true }, SourceAnchorId::NONE);
            b.add_transition_tag(t_arm1, CirTraceTag::PredGuard { func_id: 0, pred_id: 0, variant: 1 });
            b.add_input(p_assigned, t_arm1, 1);
            b.add_input(p_mtx, t_arm1, 1); // consume mtx then wait on p_dead forever
            if let Some(pp1) = p_pred1 {
                b.add_arc(pp1, t_arm1, crate::ir::NetArcKind::Read(1));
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

    #[test]
    fn cegar_detects_lasso_wraparound_and_initial_variant_conflicts() {
        use crate::check::ast::WitnessTrace;
        use crate::check::detectors::{CheckFinding, CheckStats, Severity};

        let u0 = ExecUnitId(0);
        let mut b = NetBuilder::new();
        let p0 = b.add_place("p0".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let p1 = b.add_place("p1".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);

        // Loop step 1: PredGuard(variant = 0)
        let t_guard0 = b.add_transition("guard0".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_transition_tag(
            t_guard0,
            CirTraceTag::PredGuard {
                func_id: 2,
                pred_id: 5,
                variant: 0,
            },
        );
        b.add_input(p0, t_guard0, 1);
        b.add_output(t_guard0, p1, 1);

        // Loop step 2: PredAssign(variant = Some(1)) back to p0 -> conflicts on 2nd iteration!
        let t_assign1 = b.add_transition("assign1".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_transition_tag(
            t_assign1,
            CirTraceTag::PredAssign {
                func_id: 2,
                pred_id: 5,
                variant: Some(1),
            },
        );
        b.add_input(p1, t_assign1, 1);
        b.add_output(t_assign1, p0, 1);

        // Explicit unknown assignment + guard1 (must NOT conflict with initial_variant = 0).
        let t_assign_unk = b.add_transition("assign_unk".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_transition_tag(
            t_assign_unk,
            CirTraceTag::PredAssign {
                func_id: 3,
                pred_id: 7,
                variant: None,
            },
        );
        let t_guard1 = b.add_transition("guard1".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_transition_tag(
            t_guard1,
            CirTraceTag::PredGuard {
                func_id: 3,
                pred_id: 7,
                variant: 1,
            },
        );

        let net = b.build();

        // 1. Lasso wrap-around conflict: pass 1 sets (2,5)=0 then overwrites to 1; pass 2 hits guard 0!
        let lasso_report = CheckReport {
            findings: vec![CheckFinding {
                kind: FindingKind::Livelock {
                    active_units: vec![u0],
                    bscc_size: 2,
                },
                severity: Severity::Error,
                title: "livelock".into(),
                summary: String::new(),
                hint: String::new(),
                spans: Vec::new(),
                blocked_units: Vec::new(),
                trace: Some(WitnessTrace::lasso(
                    vec![
                        TraceStep { from_state: 0, trans: t_guard0, to_state: 1 },
                        TraceStep { from_state: 1, trans: t_assign1, to_state: 0 },
                    ],
                    0,
                    0,
                    "lasso",
                )),
            }],
            p_semiflows: Vec::new(),
            stats: CheckStats::default(),
        };
        assert_eq!(
            find_spurious_predicates(&net, &lasso_report),
            vec![(2, 5)],
            "second-pass lasso replay must catch wrap-around guard conflict"
        );

        // 2. Initial variant conflict: guard1 directly contradicts initial_variant = 0.
        let mut init = FxHashMap::default();
        init.insert((3, 7), 0u8);
        let init_conflict_report = CheckReport {
            findings: vec![CheckFinding {
                kind: FindingKind::GlobalDeadlock,
                severity: Severity::Error,
                title: "deadlock".into(),
                summary: String::new(),
                hint: String::new(),
                spans: Vec::new(),
                blocked_units: Vec::new(),
                trace: Some(WitnessTrace::finite(
                    vec![TraceStep { from_state: 0, trans: t_guard1, to_state: 1 }],
                    1,
                    "init conflict",
                )),
            }],
            p_semiflows: Vec::new(),
            stats: CheckStats::default(),
        };
        assert_eq!(
            find_spurious_predicates_with_initial(&net, &init_conflict_report, &init),
            vec![(3, 7)],
            "guard contradicting initial_variant must be flagged spurious"
        );

        // 3. Explicit `PredAssign { variant: None }` overrides initial_variant cleanly (no conflict).
        let unk_report = CheckReport {
            findings: vec![CheckFinding {
                kind: FindingKind::GlobalDeadlock,
                severity: Severity::Error,
                title: "deadlock".into(),
                summary: String::new(),
                hint: String::new(),
                spans: Vec::new(),
                blocked_units: Vec::new(),
                trace: Some(WitnessTrace::finite(
                    vec![
                        TraceStep { from_state: 0, trans: t_assign_unk, to_state: 1 },
                        TraceStep { from_state: 1, trans: t_guard1, to_state: 2 },
                    ],
                    2,
                    "unknown overwrite",
                )),
            }],
            p_semiflows: Vec::new(),
            stats: CheckStats::default(),
        };
        assert!(
            find_spurious_predicates_with_initial(&net, &unk_report, &init).is_empty(),
            "PredAssign(None) must clear initial_variant without false conflict"
        );
    }
}
