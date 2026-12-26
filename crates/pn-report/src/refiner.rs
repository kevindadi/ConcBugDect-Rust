//! Counterexample trace refinement, Foata context-switch minimization, and Wait-For graph builder.
//!
//! # Refinement Pipeline
//! Given a raw [`pn_check::WitnessTrace`] from the state-space or temporal model checker,
//! [`refine_finding_trace`] produces a compact, human-readable [`RefinedTrace`] while
//! strictly preserving counterexample validity:
//! 1. **Property-Aware Foata Commutation** ([`commute_for_min_switches`]):
//!    - For state-reachability and concurrency-hazard findings (deadlocks, data races,
//!      soundness, boundedness, async hazards, over-release), greedily bubbles independent
//!      transitions of the active `ExecUnitId` forward across independent transitions of
//!      other units to minimize context switches, subject to:
//!      (a) static independence (`por.are_independent(tk, tj)` — disjoint mutated places
//!          and no conflicting `SharedMem`),
//!      (b) no reordering of two atomic operations (`AtomicLoad`/`AtomicStore`/`AtomicRmw`)
//!          targeting the same `ResourceId`, and
//!      (c) exact graph replay verification on [`CsrStateGraph`] landing on the original
//!          target state `steps[j].to_state`.
//!    - For order- and temporal-sensitive findings (`AtomicityViolation`, `OrderViolation`,
//!      `SpecViolation`), enforces the conservative `!(por.is_visible(tk) && por.is_visible(tj))`
//!      guard so temporal step order (`X`/`U`/`AV1`–`AV3`/WeakMP) is never distorted.
//!    - Stem and lasso cycle suffixes are commuted independently so lasso entry/exit states
//!      remain invariant.
//! 2. **Visibility-Aware `NoopControl` Elision**:
//!    - Only elides `SemanticAction::NoopControl` transitions when `!por.is_visible(trans)`,
//!      preserving transitions protected by `--spec` observables (`extra_visible`) or
//!      observable place mutations (e.g., `FuncEnd`).
//!    - For `TraceKind::Lasso`, if eliding non-visible `NoopControl` steps would erase the
//!      entire loop suffix (e.g., a pure busy-wait spin livelock), retains the loop steps
//!      so `lasso_loop_start` is never lost.
//! 3. **Multi-Holder Wait-For Graph Derivation** ([`build_wait_for_edges`]):
//!    - Tracks all distinct holders per `ResourceId` so shared `RwLock` read locks and
//!      multi-permit `Semaphore`s emit edges to every blocking holder (while preserving
//!      self-edges for `DoubleLock`).

use pn_check::{BlockedUnitSnapshot, CheckFinding, FindingKind, TraceKind, TraceStep};
use pn_engine::{CsrStateGraph, StaticPor};
use pn_ir::{CompiledNet, DiagnosticDb, ExecUnitId, ResourceId, SemanticAction, TransId};
use rustc_hash::FxHashMap;

use crate::model::{RefinedStep, RefinedTrace, WaitForEdge};

/// Returns `true` when commuting two independent observable transitions of different execution
/// units preserves counterexample validity for `kind`.
///
/// Order- and temporal-sensitive findings (`AtomicityViolation`, `OrderViolation`,
/// `SpecViolation`) return `false` so observable event ordering is strictly preserved.
fn allows_observable_commutation(kind: &FindingKind) -> bool {
    match kind {
        FindingKind::AtomicityViolation { .. }
        | FindingKind::OrderViolation { .. }
        | FindingKind::SpecViolation { .. } => false,
        FindingKind::GlobalDeadlock
        | FindingKind::CycleDeadlock
        | FindingKind::PartialDeadlock { .. }
        | FindingKind::DoubleLock { .. }
        | FindingKind::LostWakeup { .. }
        | FindingKind::Starvation { .. }
        | FindingKind::Livelock { .. }
        | FindingKind::ResourceLeak { .. }
        | FindingKind::OrphanedTask { .. }
        | FindingKind::DataRace { .. }
        | FindingKind::CapacityOverflow { .. }
        | FindingKind::DeadSyncTransition { .. }
        | FindingKind::OverRelease { .. }
        | FindingKind::SyncLockAcrossAwait { .. }
        | FindingKind::ChannelClosedSendOrDeadlock { .. }
        | FindingKind::CancelSafetyViolation { .. }
        | FindingKind::BlockingInAsync { .. }
        | FindingKind::ChannelShutdownHang { .. } => true,
    }
}

/// Extracts the target `ResourceId` if `action` is an atomic memory operation.
fn atomic_resource_of(action: &SemanticAction) -> Option<ResourceId> {
    match action {
        SemanticAction::AtomicLoad { res, .. }
        | SemanticAction::AtomicStore { res, .. }
        | SemanticAction::AtomicRmw { res, .. } => Some(*res),
        _ => None,
    }
}

/// Checks whether two transitions `tk` and `tj` may safely commute during trace presentation.
fn can_commute_pair(
    net: &CompiledNet,
    por: &StaticPor,
    tk: TransId,
    tj: TransId,
    allow_observable: bool,
) -> bool {
    if !por.are_independent(tk, tj) {
        return false;
    }
    if !allow_observable {
        return !(por.is_visible(tk) && por.is_visible(tj));
    }
    // Under SC interleaving, `StaticPor` does not connect atomic actions via a shared place,
    // so guard explicitly against reordering two atomic operations on the same `ResourceId`.
    if let (Some(rk), Some(rj)) = (
        atomic_resource_of(&net.transitions[tk.index()].action),
        atomic_resource_of(&net.transitions[tj.index()].action),
    ) && rk == rj
    {
        return false;
    }
    true
}

/// Refines a raw model-checker `WitnessTrace` using Foata / adjacent-independent commutation
/// to minimize context switches, elides non-visible `NoopControl` bookkeeping steps, and
/// derives the Wait-For graph.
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

    let allow_observable = allows_observable_commutation(&finding.kind);

    // Commute independent adjacent steps within stem and loop independently so lasso structure stays valid.
    let mut stem = raw_steps[..stem_len].to_vec();
    let mut loop_tail = raw_steps[stem_len..].to_vec();
    commute_for_min_switches(net, graph, por, &mut stem, allow_observable);
    if !loop_tail.is_empty() {
        commute_for_min_switches(net, graph, por, &mut loop_tail, allow_observable);
    }

    // Retain any `NoopControl` transition marked visible in `por` (e.g., custom `--spec`
    // transitions protected via `collect_spec_observables` or `FuncEnd`-entering steps).
    let should_elide = |st: &TraceStep| -> bool {
        matches!(
            net.transitions[st.trans.index()].action,
            SemanticAction::NoopControl
        ) && !por.is_visible(st.trans)
    };

    let mut elided_noop_count = 0usize;
    let mut observable_steps: Vec<(TraceStep, bool)> = Vec::new();

    for st in stem {
        if should_elide(&st) {
            elided_noop_count += 1;
        } else {
            observable_steps.push((st, false));
        }
    }

    let lasso_loop_start = if loop_tail.is_empty() {
        None
    } else {
        let start_idx = observable_steps.len();
        let has_retained_loop_step = loop_tail.iter().any(|st| !should_elide(st));
        let mut first = true;
        if has_retained_loop_step {
            for st in loop_tail {
                if should_elide(&st) {
                    elided_noop_count += 1;
                } else {
                    observable_steps.push((st, first));
                    first = false;
                }
            }
        } else {
            // Preserve pure-`NoopControl` lasso loops (e.g., busy-spin livelocks) so
            // `lasso_loop_start` is not erased.
            for st in loop_tail {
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
/// active `ExecUnitId` forward across independent transitions from other units, minimizing context
/// switches without changing the final reachable marking or corrupting state IDs.
fn commute_for_min_switches(
    net: &CompiledNet,
    graph: &CsrStateGraph,
    por: &StaticPor,
    steps: &mut [TraceStep],
    allow_observable: bool,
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
            // without crossing any dependent, conflicting, or disallowed transition.
            if unit_of(&steps[i + 1]) != Some(cu) {
                for j in (i + 2)..steps.len() {
                    if unit_of(&steps[j]) == Some(cu) {
                        let tj = steps[j].trans;
                        let can_bubble = (i + 1..j).all(|k| {
                            let tk = steps[k].trans;
                            can_commute_pair(net, por, tk, tj, allow_observable)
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

/// Builds Wait-For dependency edges from blocked execution unit snapshots.
///
/// Emits one [`WaitForEdge`] per distinct holder currently holding `waiting_on`, supporting
/// both exclusive locks (including self-edges for `DoubleLock`) and multi-holder shared
/// resources (`RwLock` read locks, multi-permit `Semaphore`s).
pub fn build_wait_for_edges(
    db: &DiagnosticDb,
    blocked: &[BlockedUnitSnapshot],
) -> Vec<WaitForEdge> {
    if blocked.is_empty() {
        return Vec::new();
    }
    let mut holders: FxHashMap<ResourceId, Vec<ExecUnitId>> = FxHashMap::default();
    for b in blocked {
        for &h in &b.holding {
            let list = holders.entry(h).or_default();
            if !list.contains(&b.unit) {
                list.push(b.unit);
            }
        }
    }

    let format_unit = |u: ExecUnitId| -> String {
        db.exec_unit(u)
            .map(|d| format!("T{} ({})", u.0, d.name))
            .unwrap_or_else(|| format!("T{}", u.0))
    };

    let mut edges = Vec::with_capacity(blocked.len());
    for b in blocked {
        let unit_name = format_unit(b.unit);
        let resource_name = b
            .waiting_on
            .and_then(|r| db.resource(r).map(|d| d.display_name.clone()))
            .unwrap_or_else(|| "control".to_string());
        let holder_list = b
            .waiting_on
            .and_then(|r| holders.get(&r))
            .map(Vec::as_slice)
            .unwrap_or(&[]);

        if holder_list.is_empty() {
            edges.push(WaitForEdge {
                unit: b.unit,
                unit_name,
                waiting_on: b.waiting_on,
                resource_name,
                holder_unit: None,
                holder_name: None,
            });
        } else {
            for &hu in holder_list {
                edges.push(WaitForEdge {
                    unit: b.unit,
                    unit_name: unit_name.clone(),
                    waiting_on: b.waiting_on,
                    resource_name: resource_name.clone(),
                    holder_unit: Some(hu),
                    holder_name: Some(format_unit(hu)),
                });
            }
        }
    }
    edges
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
    use pn_ir::{
        AtomicOrd, ExecUnitKind, NetBuilder, PlaceRoleKind, ResourceKind, SharedAccessEvent,
        SourceAnchorId,
    };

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
            ResourceKind::SharedMemLoc { is_static_mut: false },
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
        let orig_steps = vec![
            TraceStep { from_state: graph.initial, trans: t0_1, to_state: s_1 },
            TraceStep { from_state: s_1, trans: t1_1, to_state: s_2 },
            TraceStep { from_state: s_2, trans: t0_2, to_state: s_3 },
        ];

        // With `allow_observable = true` (deadlock/reachability), independent FuncEnd transitions
        // commute to minimize context switches while maintaining a valid state chain.
        let mut steps_commuted = orig_steps.clone();
        commute_for_min_switches(&net, &graph, &por, &mut steps_commuted, true);
        assert_eq!(steps_commuted[0].trans, t0_1);
        assert_eq!(steps_commuted[1].trans, t0_2);
        assert_eq!(steps_commuted[2].trans, t1_1);
        for w in steps_commuted.windows(2) {
            assert_eq!(w[0].to_state, w[1].from_state);
        }

        // With `allow_observable = false` (SpecViolation/OrderViolation/AtomicityViolation),
        // mutually visible FuncEnd transitions keep their original temporal order.
        let mut steps_conservative = orig_steps;
        commute_for_min_switches(&net, &graph, &por, &mut steps_conservative, false);
        assert_eq!(steps_conservative[0].trans, t0_1);
        assert_eq!(steps_conservative[1].trans, t1_1);
        assert_eq!(steps_conservative[2].trans, t0_2);

        // Now verify conflicting SharedMem transitions are NOT reordered even under GlobalDeadlock.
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

    #[test]
    fn refine_reduces_context_switches_on_independent_deadlock_but_preserves_atomic_and_spec_order() {
        let mut db = DiagnosticDb::new();
        let f0 = db.intern("t0");
        let f1 = db.intern("t1");
        let u0 = db.add_exec_unit(ExecUnitKind::MainThread, "t0".into(), f0, SourceAnchorId::NONE);
        let u1 = db.add_exec_unit(ExecUnitKind::OsThread, "t1".into(), f1, SourceAnchorId::NONE);
        let m1 = db.add_resource("m1".into(), None, ResourceKind::SyncMutex, SourceAnchorId::NONE, 1, 1);
        let m2 = db.add_resource("m2".into(), None, ResourceKind::SyncMutex, SourceAnchorId::NONE, 1, 1);
        let m3 = db.add_resource("m3".into(), None, ResourceKind::SyncMutex, SourceAnchorId::NONE, 1, 1);
        let m4 = db.add_resource("m4".into(), None, ResourceKind::SyncMutex, SourceAnchorId::NONE, 1, 1);

        // Two threads acquiring disjoint locks: T0 locks m1 then m2; T1 locks m3 then m4.
        let mut b = NetBuilder::new();
        let p0a = b.add_place("p0a".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let p0b = b.add_place("p0b".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let p0c = b.add_place("p0c".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let p1a = b.add_place("p1a".into(), PlaceRoleKind::Control(u1), 1, Some(1), SourceAnchorId::NONE);
        let p1b = b.add_place("p1b".into(), PlaceRoleKind::Control(u1), 0, Some(1), SourceAnchorId::NONE);
        let p1c = b.add_place("p1c".into(), PlaceRoleKind::Control(u1), 0, Some(1), SourceAnchorId::NONE);
        let pm1 = b.add_place("m1".into(), PlaceRoleKind::ResourcePool(m1), 1, Some(1), SourceAnchorId::NONE);
        let pm2 = b.add_place("m2".into(), PlaceRoleKind::ResourcePool(m2), 1, Some(1), SourceAnchorId::NONE);
        let pm3 = b.add_place("m3".into(), PlaceRoleKind::ResourcePool(m3), 1, Some(1), SourceAnchorId::NONE);
        let pm4 = b.add_place("m4".into(), PlaceRoleKind::ResourcePool(m4), 1, Some(1), SourceAnchorId::NONE);

        let t0_1 = b.add_transition("t0_m1".into(), Some(u0), SemanticAction::AcquireEnter { unit: u0, res: m1, is_write: true }, SourceAnchorId::NONE);
        b.add_input(p0a, t0_1, 1); b.add_input(pm1, t0_1, 1); b.add_output(t0_1, p0b, 1);
        let t0_2 = b.add_transition("t0_m2".into(), Some(u0), SemanticAction::AcquireEnter { unit: u0, res: m2, is_write: true }, SourceAnchorId::NONE);
        b.add_input(p0b, t0_2, 1); b.add_input(pm2, t0_2, 1); b.add_output(t0_2, p0c, 1);

        let t1_1 = b.add_transition("t1_m3".into(), Some(u1), SemanticAction::AcquireEnter { unit: u1, res: m3, is_write: true }, SourceAnchorId::NONE);
        b.add_input(p1a, t1_1, 1); b.add_input(pm3, t1_1, 1); b.add_output(t1_1, p1b, 1);
        let t1_2 = b.add_transition("t1_m4".into(), Some(u1), SemanticAction::AcquireEnter { unit: u1, res: m4, is_write: true }, SourceAnchorId::NONE);
        b.add_input(p1b, t1_2, 1); b.add_input(pm4, t1_2, 1); b.add_output(t1_2, p1c, 1);

        let net = b.build();
        let graph = explore(&net, &ExploreConfig::default(), &[]);
        let por = StaticPor::build(&net, &[]);

        // Raw trace has 3 context switches: T0 -> T1 -> T0 -> T1.
        let s1 = graph.out_edges(graph.initial).find(|&(_, t)| t == t0_1).unwrap().0;
        let s2 = graph.out_edges(s1).find(|&(_, t)| t == t1_1).unwrap().0;
        let s3 = graph.out_edges(s2).find(|&(_, t)| t == t0_2).unwrap().0;
        let s4 = graph.out_edges(s3).find(|&(_, t)| t == t1_2).unwrap().0;
        let interleaved = vec![
            TraceStep { from_state: graph.initial, trans: t0_1, to_state: s1 },
            TraceStep { from_state: s1, trans: t1_1, to_state: s2 },
            TraceStep { from_state: s2, trans: t0_2, to_state: s3 },
            TraceStep { from_state: s3, trans: t1_2, to_state: s4 },
        ];

        let dl_finding = CheckFinding {
            kind: FindingKind::GlobalDeadlock,
            severity: Severity::Error,
            title: "dl".into(),
            summary: "dl".into(),
            hint: String::new(),
            spans: Vec::new(),
            blocked_units: Vec::new(),
            trace: Some(WitnessTrace::finite(interleaved.clone(), s4, "dl")),
        };
        let refined_dl = refine_finding_trace(&net, &db, &graph, &por, &dl_finding).unwrap();
        assert_eq!(refined_dl.context_switches, 1, "Foata commutation should reduce switches from 3 to 1");
        assert_eq!(
            refined_dl.steps.iter().map(|s| s.trans).collect::<Vec<_>>(),
            vec![t0_1, t0_2, t1_1, t1_2]
        );
        for w in refined_dl.steps.windows(2) {
            assert_eq!(w[0].to_state, w[1].from_state);
        }

        // SpecViolation MUST keep exact original observable order (3 switches).
        let spec_finding = CheckFinding {
            kind: FindingKind::SpecViolation { spec_name: "LTL: G(p)".into() },
            severity: Severity::Error,
            title: "spec".into(),
            summary: "spec".into(),
            hint: String::new(),
            spans: Vec::new(),
            blocked_units: Vec::new(),
            trace: Some(WitnessTrace::finite(interleaved, s4, "spec")),
        };
        let refined_spec = refine_finding_trace(&net, &db, &graph, &por, &spec_finding).unwrap();
        assert_eq!(refined_spec.context_switches, 3);
        assert_eq!(
            refined_spec.steps.iter().map(|s| s.trans).collect::<Vec<_>>(),
            vec![t0_1, t1_1, t0_2, t1_2]
        );

        // Same-resource atomic ops must NEVER commute even under GlobalDeadlock.
        let atom = db.add_resource("flag".into(), None, ResourceKind::AtomicCell { default_ord: AtomicOrd::SeqCst }, SourceAnchorId::NONE, 0, 0);
        let mut ba = NetBuilder::new();
        let pa0 = ba.add_place("pa0".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let pa1 = ba.add_place("pa1".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let pa2 = ba.add_place("pa2".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let pb0 = ba.add_place("pb0".into(), PlaceRoleKind::Control(u1), 1, Some(1), SourceAnchorId::NONE);
        let pb1 = ba.add_place("pb1".into(), PlaceRoleKind::Control(u1), 0, Some(1), SourceAnchorId::NONE);

        let ta0 = ba.add_transition("ta0".into(), Some(u0), SemanticAction::AtomicStore { unit: u0, res: atom, ord: AtomicOrd::Release }, SourceAnchorId::NONE);
        ba.add_input(pa0, ta0, 1); ba.add_output(ta0, pa1, 1);
        let ta1 = ba.add_transition("ta1".into(), Some(u0), SemanticAction::AtomicRmw { unit: u0, res: atom, ord: AtomicOrd::SeqCst }, SourceAnchorId::NONE);
        ba.add_input(pa1, ta1, 1); ba.add_output(ta1, pa2, 1);
        let tb0 = ba.add_transition("tb0".into(), Some(u1), SemanticAction::AtomicLoad { unit: u1, res: atom, ord: AtomicOrd::Acquire }, SourceAnchorId::NONE);
        ba.add_input(pb0, tb0, 1); ba.add_output(tb0, pb1, 1);

        let net_a = ba.build();
        let g_a = explore(&net_a, &ExploreConfig::default(), &[]);
        let por_a = StaticPor::build(&net_a, &[]);
        let a1 = g_a.out_edges(g_a.initial).find(|&(_, t)| t == ta0).unwrap().0;
        let a2 = g_a.out_edges(a1).find(|&(_, t)| t == tb0).unwrap().0;
        let a3 = g_a.out_edges(a2).find(|&(_, t)| t == ta1).unwrap().0;
        let atom_finding = CheckFinding {
            kind: FindingKind::GlobalDeadlock,
            severity: Severity::Error,
            title: "atom".into(),
            summary: "atom".into(),
            hint: String::new(),
            spans: Vec::new(),
            blocked_units: Vec::new(),
            trace: Some(WitnessTrace::finite(
                vec![
                    TraceStep { from_state: g_a.initial, trans: ta0, to_state: a1 },
                    TraceStep { from_state: a1, trans: tb0, to_state: a2 },
                    TraceStep { from_state: a2, trans: ta1, to_state: a3 },
                ],
                a3,
                "atom",
            )),
        };
        let refined_a = refine_finding_trace(&net_a, &db, &g_a, &por_a, &atom_finding).unwrap();
        assert_eq!(
            refined_a.steps.iter().map(|s| s.trans).collect::<Vec<_>>(),
            vec![ta0, tb0, ta1],
            "same-resource atomic operations must not be reordered"
        );
    }

    #[test]
    fn refine_retains_visible_noop_control_and_preserves_pure_noop_lasso_loop() {
        let mut db = DiagnosticDb::new();
        let f0 = db.intern("spin");
        let u0 = db.add_exec_unit(ExecUnitKind::MainThread, "spin".into(), f0, SourceAnchorId::NONE);

        let mut b = NetBuilder::new();
        let p0 = b.add_place("p0".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let p1 = b.add_place("p1".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let p2 = b.add_place("p2".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);

        // Stem transition marked extra_visible (simulating a custom `--spec` transition).
        let t_spec_noop = b.add_transition("t_spec".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p0, t_spec_noop, 1);
        b.add_output(t_spec_noop, p1, 1);

        // Pure non-visible NoopControl spin loop: p1 -> p2 -> p1.
        let t_spin1 = b.add_transition("t_spin1".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p1, t_spin1, 1);
        b.add_output(t_spin1, p2, 1);
        let t_spin2 = b.add_transition("t_spin2".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p2, t_spin2, 1);
        b.add_output(t_spin2, p1, 1);

        let net = b.build();
        let graph = explore(&net, &ExploreConfig::default(), &[]);
        let por = StaticPor::build(&net, &[t_spec_noop]);
        let s1 = graph.out_edges(graph.initial).find(|&(_, t)| t == t_spec_noop).unwrap().0;
        let s2 = graph.out_edges(s1).find(|&(_, t)| t == t_spin1).unwrap().0;
        let s3 = graph.out_edges(s2).find(|&(_, t)| t == t_spin2).unwrap().0;
        assert_eq!(s3, s1);

        let finding = CheckFinding {
            kind: FindingKind::Livelock { active_units: vec![u0], bscc_size: 2 },
            severity: Severity::Error,
            title: "livelock".into(),
            summary: "spin".into(),
            hint: String::new(),
            spans: Vec::new(),
            blocked_units: Vec::new(),
            trace: Some(WitnessTrace::lasso(
                vec![
                    TraceStep { from_state: graph.initial, trans: t_spec_noop, to_state: s1 },
                    TraceStep { from_state: s1, trans: t_spin1, to_state: s2 },
                    TraceStep { from_state: s2, trans: t_spin2, to_state: s3 },
                ],
                1,
                s1,
                "pure-noop livelock",
            )),
        };

        let refined = refine_finding_trace(&net, &db, &graph, &por, &finding).unwrap();
        assert_eq!(refined.steps.len(), 3, "visible stem NoopControl + pure-NoopControl lasso loop must all be retained");
        assert_eq!(refined.steps[0].trans, t_spec_noop);
        assert_eq!(refined.lasso_loop_start, Some(1));
        assert!(refined.steps[1].is_loop_entry);
        assert_eq!(refined.elided_noop_count, 0);
    }

    #[test]
    fn build_wait_for_edges_emits_all_multi_holders_and_double_lock_self_edge() {
        let mut db = DiagnosticDb::new();
        let f0 = db.intern("r1");
        let f1 = db.intern("r2");
        let f2 = db.intern("writer");
        let u0 = db.add_exec_unit(ExecUnitKind::OsThread, "r1".into(), f0, SourceAnchorId::NONE);
        let u1 = db.add_exec_unit(ExecUnitKind::OsThread, "r2".into(), f1, SourceAnchorId::NONE);
        let u2 = db.add_exec_unit(ExecUnitKind::OsThread, "writer".into(), f2, SourceAnchorId::NONE);
        let rw = db.add_resource("rw".into(), None, ResourceKind::SyncRwLock { max_readers: 10 }, SourceAnchorId::NONE, 10, 10);
        let m = db.add_resource("m".into(), None, ResourceKind::SyncMutex, SourceAnchorId::NONE, 1, 1);

        // Both u0 and u1 hold read locks on `rw` while u2 waits to write `rw`.
        let edges = build_wait_for_edges(
            &db,
            &[
                BlockedUnitSnapshot { unit: u0, waiting_on: Some(m), holding: vec![rw, rw], anchor: SourceAnchorId::NONE },
                BlockedUnitSnapshot { unit: u1, waiting_on: Some(m), holding: vec![rw], anchor: SourceAnchorId::NONE },
                BlockedUnitSnapshot { unit: u2, waiting_on: Some(rw), holding: vec![m], anchor: SourceAnchorId::NONE },
            ],
        );
        let u2_holders: Vec<Option<ExecUnitId>> = edges
            .iter()
            .filter(|e| e.unit == u2)
            .map(|e| e.holder_unit)
            .collect();
        assert_eq!(u2_holders, vec![Some(u0), Some(u1)], "waiter on shared RwLock must emit edges to every distinct holder");

        // Self-edge for DoubleLock (u0 holds m and waits on m).
        let dbl_edges = build_wait_for_edges(
            &db,
            &[BlockedUnitSnapshot { unit: u0, waiting_on: Some(m), holding: vec![m], anchor: SourceAnchorId::NONE }],
        );
        assert_eq!(dbl_edges.len(), 1);
        assert_eq!(dbl_edges[0].unit, u0);
        assert_eq!(dbl_edges[0].holder_unit, Some(u0));
    }
}
