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
    _graph: &CsrStateGraph,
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
    commute_for_min_switches(net, por, &mut stem);
    if !loop_tail.is_empty() {
        commute_for_min_switches(net, por, &mut loop_tail);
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
/// without changing the final reachable marking or dependency partial order.
fn commute_for_min_switches(net: &CompiledNet, por: &StaticPor, steps: &mut [TraceStep]) {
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
            // without crossing any dependent transition.
            if unit_of(&steps[i + 1]) != Some(cu) {
                for j in (i + 2)..steps.len() {
                    if unit_of(&steps[j]) == Some(cu) {
                        let can_bubble = (i + 1..j)
                            .all(|k| por.are_independent(steps[k].trans, steps[j].trans));
                        if can_bubble {
                            for k in (i + 1..j).rev() {
                                steps.swap(k, k + 1);
                            }
                            break;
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
