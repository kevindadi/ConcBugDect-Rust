use pn_check::{BlockedUnitSnapshot, CheckFinding, TraceKind, TraceStep};
use pn_engine::{CsrStateGraph, StaticPor};
use pn_ir::{CompiledNet, DiagnosticDb, ExecUnitId, ResourceId, SemanticAction};
use rustc_hash::FxHashMap;

use crate::model::{RefinedStep, RefinedTrace, WaitForEdge};

/// Refines a raw model-checker `WitnessTrace` using Foata / adjacent-independent commutation
/// to minimize context switches, elides `NoopControl` bookkeeping steps, and derives the Wait-For graph.
pub fn refine_finding_trace(
    net: &CompiledNet,
    db: &DiagnosticDb,
    graph: &CsrStateGraph,
    por: &StaticPor,
    finding: &CheckFinding,
) -> Option<RefinedTrace> {
    let wait_for_cycle = build_wait_for_edges(db, &finding.blocked_units);
    let trace = finding.trace.as_ref()?;

    let raw_steps = &trace.steps;
    let stem_len = match trace.kind {
        TraceKind::FiniteCounterexample => raw_steps.len(),
        TraceKind::Lasso { stem_len } => stem_len.min(raw_steps.len()),
    };

    // Commute independent adjacent steps within stem and loop independently so lasso structure stays valid.
    let mut stem = raw_steps[..stem_len].to_vec();
    let mut loop_tail = raw_steps[stem_len..].to_vec();
    commute_for_min_switches(net, graph, por, &mut stem);
    if !loop_tail.is_empty() {
        commute_for_min_switches(net, graph, por, &mut loop_tail);
    }

    let mut elided_noop_count = 0usize;
    let mut observable_steps: Vec<(TraceStep, bool)> = Vec::new();

    for st in stem {
        if matches!(
            net.transitions[st.trans.index()].action,
            SemanticAction::NoopControl
        ) {
            elided_noop_count += 1;
        } else {
            observable_steps.push((st, false));
        }
    }

    let lasso_loop_start = if loop_tail.is_empty() {
        None
    } else {
        let start_idx = observable_steps.len();
        let mut first = true;
        for st in loop_tail {
            if matches!(
                net.transitions[st.trans.index()].action,
                SemanticAction::NoopControl
            ) {
                elided_noop_count += 1;
            } else {
                observable_steps.push((st, first));
                first = false;
            }
        }
        if observable_steps.len() > start_idx {
            Some(start_idx)
        } else {
            None
        }
    };

    let mut refined = Vec::with_capacity(observable_steps.len());
    let mut prev_unit: Option<ExecUnitId> = None;
    let mut context_switches = 0usize;

    for (idx, (st, is_loop_entry)) in observable_steps.into_iter().enumerate() {
        let tm = &net.transitions[st.trans.index()];
        let unit = tm.unit.or_else(|| tm.action.unit());
        let switch = match (prev_unit, unit) {
            (Some(p), Some(c)) if p != c => {
                context_switches += 1;
                true
            }
            _ => false,
        };
        if unit.is_some() {
            prev_unit = unit;
        }
        let unit_name = unit
            .and_then(|u| db.exec_unit(u).map(|d| format!("T{} ({})", u.0, d.name)))
            .unwrap_or_else(|| "System".to_string());
        let verb = tm.action.short_verb().to_string();
        let description = describe_action(db, &tm.action);
        let formatted_loc = if tm.anchor.is_valid() {
            db.format_anchor(tm.anchor)
        } else {
            tm.name.clone()
        };

        refined.push(RefinedStep {
            step_no: idx + 1,
            from_state: st.from_state,
            to_state: st.to_state,
            trans: st.trans,
            unit,
            unit_name,
            verb,
            description,
            anchor: tm.anchor,
            formatted_loc,
            context_switch: switch,
            is_loop_entry,
        });
    }

    Some(RefinedTrace {
        steps: refined,
        elided_noop_count,
        context_switches,
        lasso_loop_start,
        wait_for_cycle,
        note: trace.note.clone(),
    })
}

/// Adjacent-independent Foata bubble commutation: greedily moves steps belonging to the current
/// active `ExecUnitId` forward across independent transitions from other units, minimizing context switches
/// without changing the final reachable marking, reordering visible events, or corrupting state IDs.
fn commute_for_min_switches(
    net: &CompiledNet,
    graph: &CsrStateGraph,
    por: &StaticPor,
    steps: &mut [TraceStep],
) {
    if steps.len() < 3 {
        return;
    }
    let unit_of = |st: &TraceStep| -> Option<ExecUnitId> {
        let tm = &net.transitions[st.trans.index()];
        tm.unit.or_else(|| tm.action.unit())
    };

    let mut i = 0;
    while i + 1 < steps.len() {
        let cur_unit = unit_of(&steps[i]);
        if let Some(cu) = cur_unit {
            // Find the earliest `j > i` with the same unit that can bubble back to `i + 1`
            // without crossing any dependent or mutually visible transition.
            if unit_of(&steps[i + 1]) != Some(cu) {
                for j in (i + 2)..steps.len() {
                    if unit_of(&steps[j]) == Some(cu) {
                        let tj = steps[j].trans;
                        let can_bubble = (i + 1..j).all(|k| {
                            let tk = steps[k].trans;
                            por.are_independent(tk, tj)
                                && !(por.is_visible(tk) && por.is_visible(tj))
                        });
                        if can_bubble {
                            // Verify reordered path exists on `graph` and reaches the original `steps[j].to_state`.
                            let start_s = steps[i + 1].from_state;
                            let end_s = steps[j].to_state;
                            let mut reordered_trans = Vec::with_capacity(j - i);
                            reordered_trans.push(tj);
                            for k in (i + 1)..j {
                                reordered_trans.push(steps[k].trans);
                            }
                            let mut cur_s = start_s;
                            let mut replayed = Vec::with_capacity(reordered_trans.len());
                            let mut ok = true;
                            for tid in reordered_trans {
                                if let Some((next_s, _)) =
                                    graph.out_edges(cur_s).find(|&(_, t)| t == tid)
                                {
                                    replayed.push(TraceStep {
                                        from_state: cur_s,
                                        trans: tid,
                                        to_state: next_s,
                                    });
                                    cur_s = next_s;
                                } else {
                                    ok = false;
                                    break;
                                }
                            }
                            if ok && cur_s == end_s {
                                for (offset, st) in replayed.into_iter().enumerate() {
                                    steps[i + 1 + offset] = st;
                                }
                                break;
                            }
                        }
                    }
                }
            }
        }
        i += 1;
    }
}

pub fn build_wait_for_edges(
    db: &DiagnosticDb,
    blocked: &[BlockedUnitSnapshot],
) -> Vec<WaitForEdge> {
    if blocked.is_empty() {
        return Vec::new();
    }
    let mut holders: FxHashMap<ResourceId, ExecUnitId> = FxHashMap::default();
    for b in blocked {
        for &h in &b.holding {
            holders.entry(h).or_insert(b.unit);
        }
    }

    blocked
        .iter()
        .map(|b| {
            let unit_name = db
                .exec_unit(b.unit)
                .map(|u| format!("T{} ({})", b.unit.0, u.name))
                .unwrap_or_else(|| format!("T{}", b.unit.0));
            let resource_name = b
                .waiting_on
                .and_then(|r| db.resource(r).map(|d| d.display_name.clone()))
                .unwrap_or_else(|| "control".to_string());
            let holder_unit = b.waiting_on.and_then(|r| holders.get(&r).copied());
            let holder_name = holder_unit.map(|hu| {
                db.exec_unit(hu)
                    .map(|u| format!("T{} ({})", hu.0, u.name))
                    .unwrap_or_else(|| format!("T{}", hu.0))
            });
            WaitForEdge {
                unit: b.unit,
                unit_name,
                waiting_on: b.waiting_on,
                resource_name,
                holder_unit,
                holder_name,
            }
        })
        .collect()
}

fn res_name(db: &DiagnosticDb, res: ResourceId) -> String {
    db.resource(res)
        .map(|r| r.display_name.clone())
        .unwrap_or_else(|| format!("Res#{}", res.0))
}

fn describe_action(db: &DiagnosticDb, action: &SemanticAction) -> String {
    match action {
        SemanticAction::NoopControl => "control step".to_string(),
        SemanticAction::FuncStart { .. } => "enter execution unit".to_string(),
        SemanticAction::FuncReturn { .. } => "return from execution unit".to_string(),
        SemanticAction::Spawn { child, .. } => {
            let cname = db
                .exec_unit(*child)
                .map(|u| u.name.as_str())
                .unwrap_or("child");
            format!("spawn task `{cname}` (T{})", child.0)
        }
        SemanticAction::Join { target: Some(t), .. } => {
            let tname = db.exec_unit(*t).map(|u| u.name.as_str()).unwrap_or("target");
            format!("join `{tname}` (T{})", t.0)
        }
        SemanticAction::Join { target: None, .. } => "join task handle".to_string(),
        SemanticAction::AcquireTry { res, is_write, .. } => {
            let mode = if *is_write { "write/excl" } else { "read" };
            format!("try {mode} lock `{}`", res_name(db, *res))
        }
        SemanticAction::AcquireEnter { res, is_write, .. } => {
            let mode = if *is_write { "acquired" } else { "read-acquired" };
            format!("{mode} `{}`", res_name(db, *res))
        }
        SemanticAction::Release {
            res, is_cleanup, ..
        } => {
            let extra = if *is_cleanup { " (unwind drop)" } else { "" };
            format!("released `{}`{extra}", res_name(db, *res))
        }
        SemanticAction::WaitPark { res, .. } => format!("parked waiting on `{}`", res_name(db, *res)),
        SemanticAction::WaitWake { res, .. } => format!("woken up from `{}`", res_name(db, *res)),
        SemanticAction::Notify { res, notify_all, .. } => {
            let verb = if *notify_all { "notify_all" } else { "notify_one" };
            format!("{verb} on `{}`", res_name(db, *res))
        }
        SemanticAction::ChannelSend { res, .. } => format!("send on channel `{}`", res_name(db, *res)),
        SemanticAction::ChannelRecv { res, .. } => format!("recv from channel `{}`", res_name(db, *res)),
        SemanticAction::ChannelClose { res, .. } => format!("close channel `{}`", res_name(db, *res)),
        SemanticAction::ChannelClone { res, .. } => {
            format!("clone sender for channel `{}`", res_name(db, *res))
        }
        SemanticAction::BarrierArrive { res, .. } => format!("arrive at barrier `{}`", res_name(db, *res)),
        SemanticAction::OnceRun { res, .. } => format!("once init `{}`", res_name(db, *res)),
        SemanticAction::SuspendAwait { .. } => "suspend at `.await`".to_string(),
        SemanticAction::ResumeAwait { .. } => "resume after `.await`".to_string(),
        SemanticAction::TimerWait {
            duration_ns,
            is_periodic,
            ..
        } => {
            let kind = if *is_periodic { "interval tick" } else { "sleep" };
            format!("wait for {kind} ({})", format_duration_ns(*duration_ns))
        }
        SemanticAction::TimerWake {
            duration_ns,
            is_periodic,
            ..
        } => {
            let kind = if *is_periodic { "interval tick" } else { "sleep" };
            format!("wake from {kind} ({})", format_duration_ns(*duration_ns))
        }
        SemanticAction::SelectWinCancel { .. } => "select! branch won, cancelling siblings".to_string(),
        SemanticAction::AtomicLoad { res, ord, .. } => {
            format!("atomic load `{}` ({ord:?})", res_name(db, *res))
        }
        SemanticAction::AtomicStore { res, ord, .. } => {
            format!("atomic store `{}` ({ord:?})", res_name(db, *res))
        }
        SemanticAction::AtomicRmw { res, ord, .. } => {
            format!("atomic RMW `{}` ({ord:?})", res_name(db, *res))
        }
        SemanticAction::BlockingSyscall { api_name, .. } => {
            format!("blocking syscall `{}`", db.resolve(*api_name))
        }
        SemanticAction::AtomicFlush { res, .. } => {
            format!("flush buffered store to `{}`", res_name(db, *res))
        }
        SemanticAction::SharedMem(evs) => {
            let names: Vec<String> = evs
                .iter()
                .map(|e| {
                    let op = if e.is_write { "write" } else { "read" };
                    format!("{op} `{}`", res_name(db, e.res))
                })
                .collect();
            names.join(", ")
        }
        SemanticAction::UnwindPanic { .. } => "panic unwind".to_string(),
    }
}

fn format_duration_ns(duration_ns: Option<u64>) -> String {
    let Some(ns) = duration_ns else {
        return "dynamic".to_string();
    };
    if ns == 0 {
        return "0ms".to_string();
    }
    if ns % 1_000_000_000 == 0 {
        format!("{}s", ns / 1_000_000_000)
    } else if ns % 1_000_000 == 0 {
        format!("{}ms", ns / 1_000_000)
    } else if ns % 1_000 == 0 {
        format!("{}us", ns / 1_000)
    } else {
        format!("{ns}ns")
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use pn_check::{CheckFinding, FindingKind, Severity, WitnessTrace};
    use pn_engine::{ExploreConfig, explore};
    use pn_ir::{ExecUnitKind, NetBuilder, PlaceRoleKind, SharedAccessEvent, SourceAnchorId};

    #[test]
    fn commute_preserves_state_chain_and_never_reorders_conflicting_shared_mem() {
        let mut db = DiagnosticDb::new();
        let s0 = db.intern("u0");
        let s1 = db.intern("u1");
        let u0 = db.add_exec_unit(ExecUnitKind::OsThread, "u0".into(), s0, SourceAnchorId::NONE);
        let u1 = db.add_exec_unit(ExecUnitKind::OsThread, "u1".into(), s1, SourceAnchorId::NONE);
        let r = db.add_resource(
            "cell".into(),
            None,
            pn_ir::ResourceKind::SharedMemLoc { is_static_mut: false },
            SourceAnchorId::NONE,
            0,
            0,
        );

        let mut b = NetBuilder::new();
        let p0a = b.add_place("p0a".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let p0b = b.add_place("p0b".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let p0e = b.add_place("p0e".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);
        let p1a = b.add_place("p1a".into(), PlaceRoleKind::Control(u1), 1, Some(1), SourceAnchorId::NONE);
        let p1e = b.add_place("p1e".into(), PlaceRoleKind::FuncEnd(u1), 0, Some(1), SourceAnchorId::NONE);

        let t0_1 = b.add_transition("t0_1".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p0a, t0_1, 1);
        b.add_output(t0_1, p0b, 1);
        let t0_2 = b.add_transition("t0_2".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p0b, t0_2, 1);
        b.add_output(t0_2, p0e, 1);
        let t1_1 = b.add_transition("t1_1".into(), Some(u1), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p1a, t1_1, 1);
        b.add_output(t1_1, p1e, 1);

        let net = b.build();
        let graph = explore(&net, &ExploreConfig::default(), &[]);
        let por = StaticPor::build(&net, &[]);
        let s_1 = graph.out_edges(graph.initial).find(|&(_, t)| t == t0_1).unwrap().0;
        let s_2 = graph.out_edges(s_1).find(|&(_, t)| t == t1_1).unwrap().0;
        let s_3 = graph.out_edges(s_2).find(|&(_, t)| t == t0_2).unwrap().0;
        let mut steps = vec![
            TraceStep { from_state: graph.initial, trans: t0_1, to_state: s_1 },
            TraceStep { from_state: s_1, trans: t1_1, to_state: s_2 },
            TraceStep { from_state: s_2, trans: t0_2, to_state: s_3 },
        ];
        commute_for_min_switches(&net, &graph, &por, &mut steps);
        assert_eq!(steps[0].trans, t0_1);
        assert_eq!(steps[1].trans, t0_2);
        assert_eq!(steps[2].trans, t1_1);
        for w in steps.windows(2) {
            assert_eq!(w[0].to_state, w[1].from_state);
        }

        // Now verify conflicting SharedMem transitions are NOT reordered.
        let mut b2 = NetBuilder::new();
        let p0a = b2.add_place("p0a".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let p0b = b2.add_place("p0b".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let p0e = b2.add_place("p0e".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);
        let p1a = b2.add_place("p1a".into(), PlaceRoleKind::Control(u1), 1, Some(1), SourceAnchorId::NONE);
        let p1e = b2.add_place("p1e".into(), PlaceRoleKind::FuncEnd(u1), 0, Some(1), SourceAnchorId::NONE);

        let tw0 = b2.add_transition(
            "tw0".into(),
            Some(u0),
            SemanticAction::SharedMem(vec![SharedAccessEvent { res: r, is_write: true, bb: 0, anchor: SourceAnchorId::NONE }]),
            SourceAnchorId::NONE,
        );
        b2.add_input(p0a, tw0, 1);
        b2.add_output(tw0, p0b, 1);
        let tr0 = b2.add_transition(
            "tr0".into(),
            Some(u0),
            SemanticAction::SharedMem(vec![SharedAccessEvent { res: r, is_write: false, bb: 0, anchor: SourceAnchorId::NONE }]),
            SourceAnchorId::NONE,
        );
        b2.add_input(p0b, tr0, 1);
        b2.add_output(tr0, p0e, 1);
        let tw1 = b2.add_transition(
            "tw1".into(),
            Some(u1),
            SemanticAction::SharedMem(vec![SharedAccessEvent { res: r, is_write: true, bb: 0, anchor: SourceAnchorId::NONE }]),
            SourceAnchorId::NONE,
        );
        b2.add_input(p1a, tw1, 1);
        b2.add_output(tw1, p1e, 1);

        let net2 = b2.build();
        let graph2 = explore(&net2, &ExploreConfig::default(), &[]);
        let por2 = StaticPor::build(&net2, &[]);
        let m1 = graph2.out_edges(graph2.initial).find(|&(_, t)| t == tw0).unwrap().0;
        let m2 = graph2.out_edges(m1).find(|&(_, t)| t == tw1).unwrap().0;
        let m3 = graph2.out_edges(m2).find(|&(_, t)| t == tr0).unwrap().0;
        let finding = CheckFinding {
            kind: FindingKind::GlobalDeadlock,
            severity: Severity::Error,
            title: "test".into(),
            summary: "test".into(),
            hint: "test".into(),
            spans: Vec::new(),
            blocked_units: Vec::new(),
            trace: Some(WitnessTrace::finite(
                vec![
                    TraceStep { from_state: graph2.initial, trans: tw0, to_state: m1 },
                    TraceStep { from_state: m1, trans: tw1, to_state: m2 },
                    TraceStep { from_state: m2, trans: tr0, to_state: m3 },
                ],
                m3,
                "test",
            )),
        };
        let refined = refine_finding_trace(&net2, &db, &graph2, &por2, &finding).unwrap();
        assert_eq!(refined.steps[0].trans, tw0);
        assert_eq!(refined.steps[1].trans, tw1);
        assert_eq!(refined.steps[2].trans, tr0);
    }
}
