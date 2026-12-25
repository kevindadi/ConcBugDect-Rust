use std::collections::VecDeque;
use std::time::{Duration, Instant};

use fixedbitset::FixedBitSet;
use pn_engine::CsrStateGraph;
use pn_ir::{
    CompiledNet, DiagnosticDb, ExecUnitId, PlaceRoleKind, ResourceId, SemanticAction,
    SourceAnchorId, TransId, UncommittedEffectKind,
};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};

use crate::algebraic::{PSemiflow, PruneVerdict, StateEquationPruner, p_semiflows};
use crate::ast::{
    AtomPred, CtlFormula, FairnessConstraint, LtlFormula, ResRef, SpecFormula, TransFilter,
    UnitRef, WitnessTrace,
};
use crate::ctl::check_ctl;
use crate::eval_ctx::EvalContext;
use crate::ltl::check_ltl;
use crate::ptltl;
use crate::symbolic::{SymbolicDeadlockVerdict, analyze_deadlock_structurally};
use crate::trace_automata::find_atomicity_violations;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum CheckMode {
    Deadlock,
    DataRace,
    Atomic,
    Async,
    Starvation,
    Order,
    Check,
    All,
}

impl CheckMode {
    pub fn includes(self, target: CheckMode) -> bool {
        self == CheckMode::All || self == target
    }
}

#[derive(Debug, Clone)]
pub struct CheckConfig {
    pub modes: Vec<CheckMode>,
    pub specs: Vec<SpecFormula>,
    pub enable_state_eq_pruning: bool,
    pub compute_p_invariants: bool,
    pub enable_symbolic_check: bool,
}

impl Default for CheckConfig {
    fn default() -> Self {
        Self {
            modes: vec![CheckMode::Deadlock],
            specs: Vec::new(),
            enable_state_eq_pruning: true,
            compute_p_invariants: true,
            enable_symbolic_check: false,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum Severity {
    Error,
    Warning,
    Info,
}

/// Distinguishes formal Petri-net state-space / temporal model-checking findings
/// from lightweight syntactic or heuristic pattern lints layered over traces/APIs.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum VerificationBasis {
    /// Verified by formal Petri-net reachability, CTL/LTL/ptLTL, co-enabled transitions,
    /// or modeled protocol invariants.
    PetriNetModelCheck,
    /// Detected by a lightweight static pattern lint (API allowlist, SC trace-pattern
    /// heuristic, or syntactic cancel-safety marker) rather than a complete formal proof.
    StaticPatternLint,
}

impl VerificationBasis {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::PetriNetModelCheck => "petri_net_model_check",
            Self::StaticPatternLint => "static_pattern_lint",
        }
    }

    pub fn short_label(self) -> &'static str {
        match self {
            Self::PetriNetModelCheck => "Formal PN",
            Self::StaticPatternLint => "Static Lint",
        }
    }

    pub fn is_formal(self) -> bool {
        matches!(self, Self::PetriNetModelCheck)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum FindingKind {
    GlobalDeadlock,
    CycleDeadlock,
    PartialDeadlock { blocked_units: Vec<ExecUnitId> },
    DoubleLock { unit: ExecUnitId, res: ResourceId },
    LostWakeup { unit: ExecUnitId, res: ResourceId },
    Starvation { unit: ExecUnitId, res: ResourceId },
    DataRace {
        res: ResourceId,
        unit1: ExecUnitId,
        unit2: ExecUnitId,
        access1_is_write: bool,
        access2_is_write: bool,
    },
    AtomicityViolation {
        pattern: String,
        res: ResourceId,
        victim: ExecUnitId,
        intruder: ExecUnitId,
    },
    OrderViolation {
        rule: String,
        res: Option<ResourceId>,
    },
    SyncLockAcrossAwait {
        unit: ExecUnitId,
        res: ResourceId,
    },
    ChannelClosedSendOrDeadlock {
        unit: ExecUnitId,
        res: ResourceId,
    },
    CancelSafetyViolation {
        unit: ExecUnitId,
        site: u32,
        #[serde(default)]
        effect_kind: UncommittedEffectKind,
    },
    BlockingInAsync {
        unit: ExecUnitId,
        api_name: String,
    },
    ChannelShutdownHang {
        unit: ExecUnitId,
        res: ResourceId,
    },
    SpecViolation {
        spec_name: String,
    },
}

impl FindingKind {
    pub fn category(&self) -> &'static str {
        match self {
            Self::GlobalDeadlock
            | Self::CycleDeadlock
            | Self::PartialDeadlock { .. }
            | Self::DoubleLock { .. } => "deadlock",
            Self::LostWakeup { .. } | Self::Starvation { .. } => "liveness",
            Self::DataRace { .. } => "datarace",
            Self::AtomicityViolation { .. } => "atomic",
            Self::OrderViolation { .. } => "order",
            Self::SyncLockAcrossAwait { .. }
            | Self::ChannelClosedSendOrDeadlock { .. }
            | Self::CancelSafetyViolation { .. }
            | Self::BlockingInAsync { .. }
            | Self::ChannelShutdownHang { .. } => "async",
            Self::SpecViolation { .. } => "spec",
        }
    }

    pub fn code(&self) -> &'static str {
        match self {
            Self::GlobalDeadlock => "PN001",
            Self::CycleDeadlock => "PN002",
            Self::PartialDeadlock { .. } => "PN003",
            Self::DoubleLock { .. } => "PN004",
            Self::LostWakeup { .. } => "PN005",
            Self::Starvation { .. } => "PN006",
            Self::DataRace { .. } => "PN010",
            Self::AtomicityViolation { .. } => "PN020",
            Self::OrderViolation { .. } => "PN030",
            Self::SyncLockAcrossAwait { .. } => "PN040",
            Self::ChannelClosedSendOrDeadlock { .. } => "PN041",
            Self::CancelSafetyViolation { .. } => "PN042",
            Self::BlockingInAsync { .. } => "PN043",
            Self::ChannelShutdownHang { .. } => "PN044",
            Self::SpecViolation { .. } => "PN050",
        }
    }

    pub fn verification_basis(&self) -> VerificationBasis {
        match self {
            Self::BlockingInAsync { .. } | Self::AtomicityViolation { .. } => {
                VerificationBasis::StaticPatternLint
            }
            Self::CancelSafetyViolation {
                effect_kind: UncommittedEffectKind::ModeledProtocol,
                ..
            } => VerificationBasis::PetriNetModelCheck,
            Self::CancelSafetyViolation {
                effect_kind:
                    UncommittedEffectKind::SyntacticApiMarker
                    | UncommittedEffectKind::HeuristicSideEffect,
                ..
            } => VerificationBasis::StaticPatternLint,
            Self::GlobalDeadlock
            | Self::CycleDeadlock
            | Self::PartialDeadlock { .. }
            | Self::DoubleLock { .. }
            | Self::LostWakeup { .. }
            | Self::Starvation { .. }
            | Self::DataRace { .. }
            | Self::OrderViolation { .. }
            | Self::SyncLockAcrossAwait { .. }
            | Self::ChannelClosedSendOrDeadlock { .. }
            | Self::ChannelShutdownHang { .. }
            | Self::SpecViolation { .. } => VerificationBasis::PetriNetModelCheck,
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SpanLabel {
    pub anchor: SourceAnchorId,
    pub label: String,
    pub primary: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BlockedUnitSnapshot {
    pub unit: ExecUnitId,
    pub waiting_on: Option<ResourceId>,
    pub holding: Vec<ResourceId>,
    pub anchor: SourceAnchorId,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CheckFinding {
    pub kind: FindingKind,
    pub severity: Severity,
    pub title: String,
    pub summary: String,
    pub hint: String,
    pub spans: Vec<SpanLabel>,
    pub blocked_units: Vec<BlockedUnitSnapshot>,
    pub trace: Option<WitnessTrace>,
}

#[derive(Debug, Clone, Default)]
pub struct CheckStats {
    pub p_invariants_found: usize,
    pub lp_pruned_targets: usize,
    pub detectors_run: Vec<String>,
    pub spec_vacuous_warnings: Vec<String>,
    pub symbolic_deadlock: Option<SymbolicDeadlockVerdict>,
    pub elapsed: Duration,
}

#[derive(Debug, Clone)]
pub struct CheckReport {
    pub findings: Vec<CheckFinding>,
    pub p_semiflows: Vec<PSemiflow>,
    pub stats: CheckStats,
}

impl CheckReport {
    pub fn count_category(&self, cat: &str) -> usize {
        self.findings
            .iter()
            .filter(|f| f.kind.category() == cat)
            .count()
    }
}

/// Runs all requested property checkers and concurrency bug detectors over `CsrStateGraph`.
pub fn run_checks(
    net: &CompiledNet,
    db: &DiagnosticDb,
    graph: &CsrStateGraph,
    cfg: &CheckConfig,
) -> CheckReport {
    let start = Instant::now();
    let ctx = EvalContext::new(net, db, graph);
    let pruner = if cfg.enable_state_eq_pruning {
        Some(StateEquationPruner::new(net))
    } else {
        None
    };

    let semiflows = if cfg.compute_p_invariants {
        p_semiflows(net)
    } else {
        Vec::new()
    };

    let wants_deadlock = cfg.modes.iter().any(|m| m.includes(CheckMode::Deadlock));
    let wants_datarace = cfg.modes.iter().any(|m| m.includes(CheckMode::DataRace));
    let wants_atomic = cfg.modes.iter().any(|m| m.includes(CheckMode::Atomic));
    let wants_async = cfg.modes.iter().any(|m| m.includes(CheckMode::Async));
    let wants_starvation = cfg.modes.iter().any(|m| m.includes(CheckMode::Starvation));
    let wants_order = cfg.modes.iter().any(|m| m.includes(CheckMode::Order));
    let wants_check =
        !cfg.specs.is_empty() || cfg.modes.iter().any(|m| m.includes(CheckMode::Check));

    // Run independent detector tasks in parallel using rayon::join / scope.
    let mut detector_names = Vec::new();
    let mut tasks: Vec<(&'static str, Box<dyn FnOnce() -> (Vec<CheckFinding>, usize, Vec<String>) + Send + Sync>)> =
        Vec::new();

    if wants_deadlock {
        detector_names.push("deadlock");
        tasks.push((
            "deadlock",
            Box::new(|| {
                let mut out = Vec::new();
                let mut pruned = 0;
                out.extend(detect_global_and_cycle_deadlocks(&ctx));
                out.extend(detect_double_locks(&ctx));
                let (partial, p_cnt) = detect_partial_deadlocks(&ctx, pruner.as_ref());
                pruned += p_cnt;
                out.extend(partial);
                let (lost, l_cnt) = detect_lost_wakeups(&ctx, pruner.as_ref());
                pruned += l_cnt;
                out.extend(lost);
                (out, pruned, Vec::new())
            }),
        ));
    }

    if wants_datarace {
        detector_names.push("datarace");
        tasks.push((
            "datarace",
            Box::new(|| (detect_data_races(&ctx), 0, Vec::new())),
        ));
    }

    if wants_atomic {
        detector_names.push("atomic");
        tasks.push((
            "atomic",
            Box::new(|| (detect_atomicity(&ctx), 0, Vec::new())),
        ));
    }

    if wants_async {
        detector_names.push("async");
        tasks.push((
            "async",
            Box::new(|| (detect_async_hazards(&ctx), 0, Vec::new())),
        ));
    }

    if wants_starvation {
        detector_names.push("starvation");
        tasks.push((
            "starvation",
            Box::new(|| {
                let (f, p) = detect_starvation(&ctx, pruner.as_ref());
                (f, p, Vec::new())
            }),
        ));
    }

    if wants_order {
        detector_names.push("order");
        tasks.push((
            "order",
            Box::new(|| (detect_order_violations(&ctx), 0, Vec::new())),
        ));
    }

    if wants_check && !cfg.specs.is_empty() {
        detector_names.push("specs");
        tasks.push((
            "specs",
            Box::new(|| check_custom_specs(&ctx, &cfg.specs)),
        ));
    }

    let results: Vec<_> = tasks.into_par_iter().map(|(_, f)| f()).collect();

    let mut findings = Vec::new();
    let mut lp_pruned_targets = 0;
    let mut spec_vacuous_warnings = Vec::new();
    for (fs, pruned, vacs) in results {
        findings.extend(fs);
        lp_pruned_targets += pruned;
        spec_vacuous_warnings.extend(vacs);
    }

    let symbolic_deadlock =
        if wants_deadlock
            && (cfg.enable_symbolic_check
                || (graph.truncated && graph.deadlock_states.is_empty()))
        {
            detector_names.push("symbolic_deadlock");
            Some(analyze_deadlock_structurally(net, db))
        } else {
            None
        };

    let stats = CheckStats {
        p_invariants_found: semiflows.len(),
        lp_pruned_targets,
        detectors_run: detector_names.into_iter().map(ToString::to_string).collect(),
        spec_vacuous_warnings,
        symbolic_deadlock,
        elapsed: start.elapsed(),
    };

    CheckReport {
        findings,
        p_semiflows: semiflows,
        stats,
    }
}

fn detect_global_and_cycle_deadlocks(ctx: &EvalContext<'_>) -> Vec<CheckFinding> {
    let mut out = Vec::new();
    if !ctx.graph.deadlock_states.is_empty() {
        // Group deadlocked states by their set of waiting (unit, res) signatures to avoid
        // repeating symmetric thread-interleaving variants of the exact same deadlock bug.
        let mut seen_signatures: FxHashSet<Vec<(ExecUnitId, Option<ResourceId>)>> =
            FxHashSet::default();

        for &s in &ctx.graph.deadlock_states {
            let blocked = collect_blocked_snapshot(ctx, s);
            let mut sig: Vec<(ExecUnitId, Option<ResourceId>)> =
                blocked.iter().map(|b| (b.unit, b.waiting_on)).collect();
            sig.sort_unstable();
            if !seen_signatures.insert(sig) {
                continue;
            }

            let raw = ctx.graph.shortest_trace_to(s);
            let trace = WitnessTrace::from_path(&raw, format!("Reachable deadlock state S{s}"));

            let mut spans = Vec::new();
            for (idx, b) in blocked.iter().enumerate() {
                if b.anchor.is_valid() {
                    let uname = unit_label(ctx.db, b.unit);
                    let rlabel = b
                        .waiting_on
                        .map(|r| res_label(ctx.db, r))
                        .unwrap_or_else(|| "blocked control point".to_string());
                    spans.push(SpanLabel {
                        anchor: b.anchor,
                        label: format!("{uname} blocked waiting for `{rlabel}`"),
                        primary: idx == 0,
                    });
                }
            }

            out.push(CheckFinding {
                kind: FindingKind::GlobalDeadlock,
                severity: Severity::Error,
                title: format!(
                    "Deadlock detected ({} execution unit(s) permanently blocked at S{s})",
                    blocked.len().max(1)
                ),
                summary: build_deadlock_summary(ctx.db, &blocked),
                hint: "Ensure locks are acquired in a consistent global order or drop guards before awaiting/re-acquiring.".to_string(),
                spans,
                blocked_units: blocked,
                trace: Some(trace),
            });
        }
        return out;
    }

    // Cycle deadlock fallback (`issue71`): look for a nontrivial SCC where at least one
    // `ContendWait` place remains >0 at every state in the SCC and cannot escape inside the SCC.
    let n = ctx.num_states;
    if n == 0 {
        return out;
    }

    let contend_places: Vec<(pn_ir::PlaceId, ExecUnitId, ResourceId)> = ctx
        .net
        .places
        .iter()
        .filter_map(|p| match p.role {
            PlaceRoleKind::ContendWait { unit, res } => Some((p.id, unit, res)),
            _ => None,
        })
        .collect();
    if contend_places.is_empty() {
        return out;
    }

    // Check `EF(!contends)` / `EG(contends)` per ContendWait place where another unit loops.
    for (p, unit, res) in contend_places {
        let mut contend_bs = FixedBitSet::with_capacity(n);
        for s in 0..n {
            if ctx.graph.states[s].tokens(&ctx.graph.layout, p) > 0 {
                contend_bs.insert(s);
            }
        }
        if contend_bs.count_ones(..) == 0 {
            continue;
        }
        // Check if there is a nontrivial cycle entirely inside `trapped_bs = contend_bs \ can_escape`.
        let mut can_escape = FixedBitSet::with_capacity(ctx.num_states);
        let mut esc_q = VecDeque::new();
        for s in contend_bs.ones() {
            let su = s as u32;
            if ctx
                .graph
                .out_edges(su)
                .any(|(d, _)| !contend_bs.contains(d as usize))
            {
                can_escape.insert(s);
                esc_q.push_back(su);
            }
        }
        while let Some(cur) = esc_q.pop_front() {
            for (pred, _) in ctx.graph.in_edges(cur) {
                let pu = pred as usize;
                if contend_bs.contains(pu) && !can_escape.contains(pu) {
                    can_escape.insert(pu);
                    esc_q.push_back(pred);
                }
            }
        }
        let mut trapped_bs = contend_bs.clone();
        trapped_bs.difference_with(&can_escape);

        let mut active_cycle = false;
        let mut witness_state = None;
        for s in trapped_bs.ones() {
            let su = s as u32;
            // Cycle probe inside `trapped_bs`: does BFS from successors return to `s`?
            let mut seen = FxHashSet::default();
            let mut q = VecDeque::new();
            for (d, _) in ctx.graph.out_edges(su) {
                if trapped_bs.contains(d as usize) && seen.insert(d) {
                    q.push_back(d);
                }
            }
            while let Some(cur) = q.pop_front() {
                if cur == su {
                    active_cycle = true;
                    witness_state = Some(su);
                    break;
                }
                for (d, _) in ctx.graph.out_edges(cur) {
                    if trapped_bs.contains(d as usize) && seen.insert(d) {
                        q.push_back(d);
                    }
                }
            }
            if active_cycle {
                break;
            }
        }

        if active_cycle && let Some(ws) = witness_state {
            // Confirm `unit` has no enabled AcquireEnter on any state reachable inside `contend_bs` from `ws`.
            let raw = ctx.graph.shortest_trace_to(ws);
            let trace = WitnessTrace::from_path(&raw, format!("Cycle livelock/deadlock at S{ws}"));
            let blocked = collect_blocked_snapshot(ctx, ws);
            let uname = unit_label(ctx.db, unit);
            let rname = res_label(ctx.db, res);
            out.push(CheckFinding {
                kind: FindingKind::CycleDeadlock,
                severity: Severity::Error,
                title: format!("Cycle deadlock/livelock: {uname} permanently stalled on `{rname}`"),
                summary: format!("{uname} remains trapped waiting on `{rname}` while sibling execution units loop in cycle from S{ws}."),
                hint: "Break spin/retry cycles or avoid blocking one unit inside an infinite loop holding shared resources.".to_string(),
                spans: vec![SpanLabel {
                    anchor: ctx.net.places[p.index()].anchor,
                    label: format!("{uname} spins/waits indefinitely for `{rname}`"),
                    primary: true,
                }],
                blocked_units: blocked,
                trace: Some(trace),
            });
            break;
        }
    }
    out
}

fn detect_double_locks(ctx: &EvalContext<'_>) -> Vec<CheckFinding> {
    let mut out = Vec::new();
    let mut seen: FxHashSet<(ExecUnitId, ResourceId, TransId)> = FxHashSet::default();
    for ev in &ctx.double_lock_events {
        if !seen.insert((ev.unit, ev.res, ev.trans)) {
            continue;
        }
        let raw = if !ev.witness_prefix.is_empty() || ev.state == ctx.graph.initial {
            ev.witness_prefix.clone()
        } else {
            ctx.graph.shortest_trace_to(ev.state)
        };
        let mut steps: Vec<crate::ast::TraceStep> = raw
            .into_iter()
            .map(|(f, t, to)| crate::ast::TraceStep {
                from_state: f,
                trans: t,
                to_state: to,
            })
            .collect();
        steps.push(crate::ast::TraceStep {
            from_state: ev.state,
            trans: ev.trans,
            to_state: ev.target_state,
        });
        let uname = unit_label(ctx.db, ev.unit);
        let rname = res_label(ctx.db, ev.res);
        let anchor = ctx.net.transitions[ev.trans.index()].anchor;
        out.push(CheckFinding {
            kind: FindingKind::DoubleLock {
                unit: ev.unit,
                res: ev.res,
            },
            severity: Severity::Error,
            title: format!("Double-lock on `{rname}` in {uname}"),
            summary: format!("{uname} attempts to re-acquire non-reentrant lock `{rname}` while already holding it."),
            hint: "Drop the existing guard or pass it down instead of calling `.lock()`/`.write()` twice on the same lock.".to_string(),
            spans: if anchor.is_valid() {
                vec![SpanLabel {
                    anchor,
                    label: format!("re-entrant lock attempt on `{rname}`"),
                    primary: true,
                }]
            } else {
                Vec::new()
            },
            blocked_units: Vec::new(),
            trace: Some(WitnessTrace::finite(steps, ev.target_state, "Double-lock trigger step")),
        });
    }
    out
}

/// Sound backward structural dependency cone check for `state_limit` truncation.
///
/// Returns `true` iff from `fail_s` the explored state graph can reach a truncated
/// frontier state where at least one transition in the backward causal cone of
/// `wait_places` is enabled in the net marking yet was dropped from `out_edges`.
///
/// Because transitions outside the cone can never add tokens to any `Input`/`Read`/
/// `BroadcastTo` source place of a cone transition nor remove tokens from any
/// `Inhibitor` place of a cone transition, if this returns `false` then NO omitted
/// path in the untruncated net can ever empty `wait_places`.
fn can_truncation_hide_escape(
    ctx: &EvalContext<'_>,
    fail_s: u32,
    wait_places: &[pn_ir::PlaceId],
) -> bool {
    if !ctx.graph.truncated || ctx.graph.truncated_states.is_empty() || wait_places.is_empty() {
        return false;
    }

    let n_places = ctx.net.places.len();
    let n_trans = ctx.net.transitions.len();

    // Precompute per-place producers (can increase tokens) and consumers (can decrease tokens).
    let mut increasers: Vec<Vec<TransId>> = vec![Vec::new(); n_places];
    let mut decreasers: Vec<Vec<TransId>> = vec![Vec::new(); n_places];
    for t in &ctx.net.transitions {
        for arc in ctx.net.arcs_of_trans(t.id) {
            match arc.kind {
                pn_ir::NetArcKind::Output(_) => {
                    increasers[arc.place.index()].push(t.id);
                }
                pn_ir::NetArcKind::Input(_) | pn_ir::NetArcKind::Reset => {
                    decreasers[arc.place.index()].push(t.id);
                }
                pn_ir::NetArcKind::BroadcastTo(dst) => {
                    decreasers[arc.place.index()].push(t.id);
                    increasers[dst.index()].push(t.id);
                }
                pn_ir::NetArcKind::Read(_) | pn_ir::NetArcKind::Inhibitor(_) => {}
            }
        }
    }

    // Backward fixpoint over transitions that can causally enable emptying `wait_places`.
    let mut cone_trans = FixedBitSet::with_capacity(n_trans);
    let mut worklist: VecDeque<TransId> = VecDeque::new();
    for &wp in wait_places {
        for &tid in &decreasers[wp.index()] {
            if !cone_trans.contains(tid.index()) {
                cone_trans.insert(tid.index());
                worklist.push_back(tid);
            }
        }
    }
    if worklist.is_empty() {
        // No transition in the entire net can ever empty `wait_places`.
        return false;
    }

    while let Some(tid) = worklist.pop_front() {
        for arc in ctx.net.arcs_of_trans(tid) {
            match arc.kind {
                pn_ir::NetArcKind::Input(_)
                | pn_ir::NetArcKind::Read(_)
                | pn_ir::NetArcKind::BroadcastTo(_) => {
                    for &dep in &increasers[arc.place.index()] {
                        if !cone_trans.contains(dep.index()) {
                            cone_trans.insert(dep.index());
                            worklist.push_back(dep);
                        }
                    }
                }
                pn_ir::NetArcKind::Inhibitor(_) => {
                    for &dep in &decreasers[arc.place.index()] {
                        if !cone_trans.contains(dep.index()) {
                            cone_trans.insert(dep.index());
                            worklist.push_back(dep);
                        }
                    }
                }
                pn_ir::NetArcKind::Output(_) | pn_ir::NetArcKind::Reset => {}
            }
        }
    }

    let cone_list: Vec<TransId> = cone_trans.ones().map(|i| TransId(i as u32)).collect();
    let mut seen = FixedBitSet::with_capacity(ctx.num_states);
    let mut q = VecDeque::new();
    if (fail_s as usize) < ctx.num_states {
        seen.insert(fail_s as usize);
        q.push_back(fail_s);
    }
    let mut buf = vec![0u16; ctx.graph.layout.num_places];

    while let Some(cur) = q.pop_front() {
        if ctx.graph.is_truncated_frontier(cur) {
            ctx.graph.states[cur as usize].unpack_into(&ctx.graph.layout, &mut buf);
            for &tid in &cone_list {
                if is_trans_enabled_at_marking(ctx.net, &buf, tid)
                    && !ctx.graph.out_edges(cur).any(|(_, out_t)| out_t == tid)
                {
                    return true;
                }
            }
        }
        for (d, _) in ctx.graph.out_edges(cur) {
            if (d as usize) < ctx.num_states && !seen.contains(d as usize) {
                seen.insert(d as usize);
                q.push_back(d);
            }
        }
    }
    false
}

fn is_trans_enabled_at_marking(net: &CompiledNet, marking: &[u16], tid: TransId) -> bool {
    for arc in net.arcs_of_trans(tid) {
        let tok = marking.get(arc.place.index()).copied().unwrap_or(0);
        match arc.kind {
            pn_ir::NetArcKind::Input(w) | pn_ir::NetArcKind::Read(w) => {
                if tok < w {
                    return false;
                }
            }
            pn_ir::NetArcKind::Inhibitor(w) => {
                if tok >= w {
                    return false;
                }
            }
            pn_ir::NetArcKind::Output(_)
            | pn_ir::NetArcKind::Reset
            | pn_ir::NetArcKind::BroadcastTo(_) => {}
        }
    }
    true
}

fn detect_partial_deadlocks(
    ctx: &EvalContext<'_>,
    pruner: Option<&StateEquationPruner<'_>>,
) -> (Vec<CheckFinding>, usize) {
    let mut out = Vec::new();
    let mut pruned = 0;
    let mut checked: FxHashSet<(ExecUnitId, ResourceId)> = FxHashSet::default();

    // Check each `ContendWait` place: if reachable state is NOT a global deadlock (out_degree > 0)
    // yet there exists NO path to release `ContendWait` (`AG(contends -> EF(!contends))` fails),
    // report PartialDeadlock.
    for p in &ctx.net.places {
        let PlaceRoleKind::ContendWait { unit, res } = p.role else {
            continue;
        };
        if checked.contains(&(unit, res)) {
            continue;
        }
        if let Some(pr) = pruner
            && matches!(
                pr.check_places_ge(&[(p.id, 1)]),
                PruneVerdict::VerifiedUnreachable { .. }
            )
        {
            pruned += 1;
            continue;
        }
        checked.insert((unit, res));
        let prop = CtlFormula::AG(Box::new(CtlFormula::Implies(
            Box::new(CtlFormula::Atom(AtomPred::Contends {
                unit: UnitRef::Id(unit.0),
                res: ResRef::Id(res.0),
            })),
            Box::new(CtlFormula::EF(Box::new(CtlFormula::Not(Box::new(
                CtlFormula::Atom(AtomPred::Contends {
                    unit: UnitRef::Id(unit.0),
                    res: ResRef::Id(res.0),
                }),
            ))))),
        )));
        let res_ctl = check_ctl(ctx, &prop, &[]);
        if !res_ctl.holds {
            // Check whether failing state is simply a global deadlock already reported or
            // whether truncation dropped a causally relevant escape transition.
            let fail_s = res_ctl.witness.as_ref().map(|w| w.terminal_state).unwrap_or(0);
            let wait_places: Vec<pn_ir::PlaceId> = ctx
                .net
                .places
                .iter()
                .filter(|cand| {
                    matches!(cand.role, PlaceRoleKind::ContendWait { unit: u, res: r } if u == unit && r == res)
                })
                .map(|cand| cand.id)
                .collect();
            if ctx.graph.deadlock_states.contains(&fail_s)
                || can_truncation_hide_escape(ctx, fail_s, &wait_places)
            {
                continue;
            }
            let anchor = ctx
                .net
                .places
                .iter()
                .find(|cand| {
                    matches!(cand.role, PlaceRoleKind::ContendWait { unit: u, res: r } if u == unit && r == res)
                        && ctx.graph.states[fail_s as usize].tokens(&ctx.graph.layout, cand.id) > 0
                })
                .map(|cand| cand.anchor)
                .unwrap_or(p.anchor);
            let uname = unit_label(ctx.db, unit);
            let rname = res_label(ctx.db, res);
            out.push(CheckFinding {
                kind: FindingKind::PartialDeadlock {
                    blocked_units: vec![unit],
                },
                severity: Severity::Error,
                title: format!("Partial deadlock: {uname} permanently blocked on `{rname}`"),
                summary: format!(
                    "From S{fail_s}, {uname} cannot ever acquire `{rname}` along any future execution path, even while other tasks continue."
                ),
                hint: "Check lock acquisition order or ensure another unit releases the resource rather than exiting/looping.".to_string(),
                spans: if anchor.is_valid() {
                    vec![SpanLabel {
                        anchor,
                        label: format!("{uname} becomes permanently stuck on `{rname}`"),
                        primary: true,
                    }]
                } else {
                    Vec::new()
                },
                blocked_units: collect_blocked_snapshot(ctx, fail_s),
                trace: res_ctl.witness,
            });
        }
    }
    (out, pruned)
}

fn detect_lost_wakeups(
    ctx: &EvalContext<'_>,
    pruner: Option<&StateEquationPruner<'_>>,
) -> (Vec<CheckFinding>, usize) {
    let mut out = Vec::new();
    let mut pruned = 0;
    let mut checked: FxHashSet<(ExecUnitId, ResourceId)> = FxHashSet::default();

    for p in &ctx.net.places {
        let PlaceRoleKind::ParkWait { unit, res } = p.role else {
            continue;
        };
        if matches!(
            ctx.db.resources().get(res.0 as usize).map(|r| &r.kind),
            Some(pn_ir::ResourceKind::Barrier { .. })
        ) {
            continue;
        }
        if checked.contains(&(unit, res)) {
            continue;
        }
        if let Some(pr) = pruner
            && matches!(
                pr.check_places_ge(&[(p.id, 1)]),
                PruneVerdict::VerifiedUnreachable { .. }
            )
        {
            pruned += 1;
            continue;
        }
        checked.insert((unit, res));

        // CTL formula: `AG(waiting(unit, res) -> EF(!waiting(unit, res)))`
        // Notice if another unit signals BEFORE `unit` reaches `ParkWait` (lost wakeup!),
        // `unit` reaches a state with `waiting(unit, res) == true` and NO path escapes it!
        let wait_atom = CtlFormula::Atom(AtomPred::Waiting {
            unit: UnitRef::Id(unit.0),
            res: ResRef::Id(res.0),
        });
        let prop = CtlFormula::AG(Box::new(CtlFormula::Implies(
            Box::new(wait_atom.clone()),
            Box::new(CtlFormula::EF(Box::new(CtlFormula::Not(Box::new(wait_atom))))),
        )));
        let r = check_ctl(ctx, &prop, &[]);
        if !r.holds {
            let fail_s = r.witness.as_ref().map(|w| w.terminal_state).unwrap_or(0);
            let wait_places: Vec<pn_ir::PlaceId> = ctx
                .net
                .places
                .iter()
                .filter(|cand| {
                    matches!(cand.role, PlaceRoleKind::ParkWait { unit: u, res: r } if u == unit && r == res)
                })
                .map(|cand| cand.id)
                .collect();
            if can_truncation_hide_escape(ctx, fail_s, &wait_places) {
                continue;
            }
            let anchor = ctx
                .net
                .places
                .iter()
                .find(|cand| {
                    matches!(cand.role, PlaceRoleKind::ParkWait { unit: u, res: r } if u == unit && r == res)
                        && ctx.graph.states[fail_s as usize].tokens(&ctx.graph.layout, cand.id) > 0
                })
                .map(|cand| cand.anchor)
                .unwrap_or(p.anchor);
            let uname = unit_label(ctx.db, unit);
            let rname = res_label(ctx.db, res);
            out.push(CheckFinding {
                kind: FindingKind::LostWakeup { unit, res },
                severity: Severity::Error,
                title: format!("Lost wakeup on `{rname}`: {uname} can park permanently"),
                summary: format!(
                    "Notification on `{rname}` can fire before {uname} enters wait, leaving {uname} parked forever with no remaining wakeup."
                ),
                hint: "Check condition state under a mutex before waiting, or call `.notified()` before releasing the state update / use `notify_one` carefully.".to_string(),
                spans: if anchor.is_valid() {
                    vec![SpanLabel {
                        anchor,
                        label: format!("{uname} waits on `{rname}` without guaranteed subsequent wakeup"),
                        primary: true,
                    }]
                } else {
                    Vec::new()
                },
                blocked_units: r
                    .witness
                    .as_ref()
                    .map(|w| collect_blocked_snapshot(ctx, w.terminal_state))
                    .unwrap_or_default(),
                trace: r.witness,
            });
        }
    }
    (out, pruned)
}

fn detect_starvation(
    ctx: &EvalContext<'_>,
    pruner: Option<&StateEquationPruner<'_>>,
) -> (Vec<CheckFinding>, usize) {
    let mut out = Vec::new();
    let mut pruned = 0;
    let mut checked: FxHashSet<(ExecUnitId, ResourceId)> = FxHashSet::default();

    for p in &ctx.net.places {
        let PlaceRoleKind::ContendWait { unit, res } = p.role else {
            continue;
        };
        if checked.contains(&(unit, res)) {
            continue;
        }
        if let Some(pr) = pruner
            && matches!(
                pr.check_places_ge(&[(p.id, 1)]),
                PruneVerdict::VerifiedUnreachable { .. }
            )
        {
            pruned += 1;
            continue;
        }
        checked.insert((unit, res));

        let contend_atom = CtlFormula::Atom(AtomPred::Contends {
            unit: UnitRef::Id(unit.0),
            res: ResRef::Id(res.0),
        });
        // Check `AG(contends -> EF(!contends))` first: if FALSE, that's a Deadlock, not Starvation.
        let ef_escape = CtlFormula::AG(Box::new(CtlFormula::Implies(
            Box::new(contend_atom.clone()),
            Box::new(CtlFormula::EF(Box::new(CtlFormula::Not(Box::new(
                contend_atom.clone(),
            ))))),
        )));
        if !check_ctl(ctx, &ef_escape, &[]).holds {
            continue;
        }
        // Check `AG(contends -> AF(!contends))` WITH weak fairness (Justice):
        // if `unit` stays continuously enabled on `res` along a sibling loop that never touches
        // `res`, weak fairness rules out that spurious schedule. Only cycles where `res` becomes
        // unavailable (contended/monopolized by sibling lock-reacquire loops) witness Starvation!
        let acq_filter = TransFilter::And(
            Box::new(TransFilter::Unit(UnitRef::Id(unit.0))),
            Box::new(TransFilter::Resource(ResRef::Id(res.0))),
        );
        let weak_fair = vec![FairnessConstraint::Justice(LtlFormula::Or(
            Box::new(LtlFormula::Not(Box::new(LtlFormula::Atom(
                AtomPred::Enabled(acq_filter),
            )))),
            Box::new(LtlFormula::Not(Box::new(LtlFormula::Atom(
                AtomPred::Contends {
                    unit: UnitRef::Id(unit.0),
                    res: ResRef::Id(res.0),
                },
            )))),
        ))];
        let af_escape = CtlFormula::AG(Box::new(CtlFormula::Implies(
            Box::new(contend_atom.clone()),
            Box::new(CtlFormula::AF(Box::new(CtlFormula::Not(Box::new(
                contend_atom,
            ))))),
        )));
        let r = check_ctl(ctx, &af_escape, &weak_fair);
        if !r.holds {
            let fail_s = r.witness.as_ref().map(|w| w.terminal_state).unwrap_or(0);
            let anchor = ctx
                .net
                .places
                .iter()
                .find(|cand| {
                    matches!(cand.role, PlaceRoleKind::ContendWait { unit: u, res: r } if u == unit && r == res)
                        && ctx.graph.states[fail_s as usize].tokens(&ctx.graph.layout, cand.id) > 0
                })
                .map(|cand| cand.anchor)
                .unwrap_or(p.anchor);
            let uname = unit_label(ctx.db, unit);
            let rname = res_label(ctx.db, res);
            out.push(CheckFinding {
                kind: FindingKind::Starvation { unit, res },
                severity: Severity::Warning,
                title: format!("Potential lock starvation on `{rname}` for {uname}"),
                summary: format!(
                    "An unfair execution cycle exists where {uname} keeps waiting for `{rname}` while sibling unit(s) repeatedly acquire and release it."
                ),
                hint: "Use a fair mutex/queue or avoid tight lock-reacquire loops in competing workers.".to_string(),
                spans: if anchor.is_valid() {
                    vec![SpanLabel {
                        anchor,
                        label: format!("{uname} may be starved acquiring `{rname}`"),
                        primary: true,
                    }]
                } else {
                    Vec::new()
                },
                blocked_units: Vec::new(),
                trace: r.witness,
            });
        }
    }
    (out, pruned)
}

fn detect_data_races(ctx: &EvalContext<'_>) -> Vec<CheckFinding> {
    let mut out = Vec::new();
    // Dedup by (resource, unordered anchor pair, unordered unit pair)
    let mut seen: FxHashSet<(ResourceId, SourceAnchorId, SourceAnchorId, ExecUnitId, ExecUnitId)> =
        FxHashSet::default();

    for ev in &ctx.race_events {
        let (a1, a2, u1, u2, w1, w2) = if ev.ev1.anchor.0 <= ev.ev2.anchor.0 {
            (
                ev.ev1.anchor,
                ev.ev2.anchor,
                ev.unit1,
                ev.unit2,
                ev.ev1.is_write,
                ev.ev2.is_write,
            )
        } else {
            (
                ev.ev2.anchor,
                ev.ev1.anchor,
                ev.unit2,
                ev.unit1,
                ev.ev2.is_write,
                ev.ev1.is_write,
            )
        };
        if !seen.insert((ev.ev1.res, a1, a2, u1, u2)) {
            continue;
        }
        let raw = ctx.graph.shortest_trace_to(ev.state);
        let trace = WitnessTrace::from_path(&raw, format!("Co-enabled memory accesses at S{}", ev.state));
        let rname = res_label(ctx.db, ev.ev1.res);
        let un1 = unit_label(ctx.db, u1);
        let un2 = unit_label(ctx.db, u2);
        let op1 = if w1 { "write" } else { "read" };
        let op2 = if w2 { "write" } else { "read" };

        let mut spans = Vec::new();
        if a1.is_valid() {
            spans.push(SpanLabel {
                anchor: a1,
                label: format!("concurrent {op1} to `{rname}` by {un1}"),
                primary: true,
            });
        }
        if a2.is_valid() && a2 != a1 {
            spans.push(SpanLabel {
                anchor: a2,
                label: format!("conflicting {op2} to `{rname}` by {un2}"),
                primary: false,
            });
        }

        out.push(CheckFinding {
            kind: FindingKind::DataRace {
                res: ev.ev1.res,
                unit1: u1,
                unit2: u2,
                access1_is_write: w1,
                access2_is_write: w2,
            },
            severity: Severity::Error,
            title: format!("Data race on `{rname}` ({op1} vs {op2})"),
            summary: format!(
                "{un1} ({op1}) and {un2} ({op2}) can concurrently access shared location `{rname}` without mutual exclusion in reachable state S{}.",
                ev.state
            ),
            hint: "Protect shared accesses with a `Mutex`/`RwLock` or replace raw shared mutation with atomic operations.".to_string(),
            spans,
            blocked_units: Vec::new(),
            trace: Some(trace),
        });
    }
    out
}

fn detect_atomicity(ctx: &EvalContext<'_>) -> Vec<CheckFinding> {
    let witnesses = find_atomicity_violations(ctx);
    witnesses
        .into_iter()
        .map(|w| {
            let rname = res_label(ctx.db, w.resource);
            let vname = unit_label(ctx.db, w.victim_unit);
            let iname = unit_label(ctx.db, w.intruder_unit);
            let mut spans = Vec::new();
            if w.op1_anchor.is_valid() {
                spans.push(SpanLabel {
                    anchor: w.op1_anchor,
                    label: format!("[1/3] {vname} starts atomic sequence on `{rname}`"),
                    primary: false,
                });
            }
            if w.op2_anchor.is_valid() {
                spans.push(SpanLabel {
                    anchor: w.op2_anchor,
                    label: format!("[2/3] {iname} interleaves store to `{rname}`"),
                    primary: true,
                });
            }
            if w.op3_anchor.is_valid() {
                spans.push(SpanLabel {
                    anchor: w.op3_anchor,
                    label: format!("[3/3] {vname} completes atomic sequence with stale state"),
                    primary: false,
                });
            }
            CheckFinding {
                kind: FindingKind::AtomicityViolation {
                    pattern: w.pattern.code().to_string(),
                    res: w.resource,
                    victim: w.victim_unit,
                    intruder: w.intruder_unit,
                },
                severity: Severity::Error,
                title: format!("Atomicity violation ({}) on `{rname}`", w.pattern.code()),
                summary: format!(
                    "{vname}'s non-atomic read/write pair on `{rname}` can be interleaved by {iname}'s write."
                ),
                hint: "Combine load+compute+store into an atomic `fetch_update` / `compare_exchange` loop or hold a mutex across both accesses.".to_string(),
                spans,
                blocked_units: Vec::new(),
                trace: Some(w.trace),
            }
        })
        .collect()
}

fn detect_async_hazards(ctx: &EvalContext<'_>) -> Vec<CheckFinding> {
    #[derive(Hash, PartialEq, Eq)]
    enum AsyncAwaitKey {
        AnchoredSpan(ExecUnitId, ResourceId, pn_ir::FileId, u32, u32, u32, u32),
        Unanchored(ExecUnitId, ResourceId, TransId),
    }

    let mut out = Vec::new();
    let mut seen: FxHashSet<AsyncAwaitKey> = FxHashSet::default();
    for ev in &ctx.sync_lock_await_events {
        let anchor = ctx.net.transitions[ev.trans.index()].anchor;
        let key = if let Some(a) = ctx.db.anchor(anchor) {
            AsyncAwaitKey::AnchoredSpan(
                ev.unit,
                ev.res,
                a.file,
                a.start_line,
                a.start_col,
                a.end_line,
                a.end_col,
            )
        } else {
            AsyncAwaitKey::Unanchored(ev.unit, ev.res, ev.trans)
        };
        if !seen.insert(key) {
            continue;
        }
        let raw = if !ev.witness_prefix.is_empty() || ev.state == ctx.graph.initial {
            ev.witness_prefix.clone()
        } else {
            ctx.graph.shortest_trace_to(ev.state)
        };
        let mut steps: Vec<crate::ast::TraceStep> = raw
            .into_iter()
            .map(|(f, t, to)| crate::ast::TraceStep {
                from_state: f,
                trans: t,
                to_state: to,
            })
            .collect();
        steps.push(crate::ast::TraceStep {
            from_state: ev.state,
            trans: ev.trans,
            to_state: ev.target_state,
        });
        let uname = unit_label(ctx.db, ev.unit);
        let rname = res_label(ctx.db, ev.res);
        out.push(CheckFinding {
            kind: FindingKind::SyncLockAcrossAwait {
                unit: ev.unit,
                res: ev.res,
            },
            severity: Severity::Error,
            title: format!("Blocking lock `{rname}` held across `.await` in {uname}"),
            summary: format!(
                "Async task {uname} suspends at `.await` while holding blocking synchronization lock `{rname}`, risking executor thread starvation or deadlock."
            ),
            hint: "Drop the `std::sync`/`parking_lot` guard before `.await`, or switch to `tokio::sync::Mutex`/`RwLock`.".to_string(),
            spans: if anchor.is_valid() {
                vec![SpanLabel {
                    anchor,
                    label: format!("`.await` point reached while holding sync lock `{rname}`"),
                    primary: true,
                }]
            } else {
                Vec::new()
            },
            blocked_units: Vec::new(),
            trace: Some(WitnessTrace::finite(steps, ev.target_state, "`.await` suspension with sync guard held")),
        });
    }

    let mut seen_cancel: FxHashSet<(ExecUnitId, u32, TransId)> = FxHashSet::default();
    for ev in &ctx.cancel_safety_events {
        if !seen_cancel.insert((ev.cancelled_unit, ev.site, ev.trans)) {
            continue;
        }
        let raw = ctx.graph.shortest_trace_to(ev.state);
        let mut steps: Vec<crate::ast::TraceStep> = raw
            .into_iter()
            .map(|(f, t, to)| crate::ast::TraceStep {
                from_state: f,
                trans: t,
                to_state: to,
            })
            .collect();
        steps.push(crate::ast::TraceStep {
            from_state: ev.state,
            trans: ev.trans,
            to_state: ev.target_state,
        });
        let uname = unit_label(ctx.db, ev.cancelled_unit);
        let win_anchor = ctx.net.transitions[ev.trans.index()].anchor;
        let eff_anchor = ctx.net.places[ev.effect_place.index()].anchor;
        let mut spans = Vec::new();
        if eff_anchor.is_valid() {
            spans.push(SpanLabel {
                anchor: eff_anchor,
                label: format!("{uname} performs uncommitted side-effect prior to suspension"),
                primary: false,
            });
        }
        if win_anchor.is_valid() {
            spans.push(SpanLabel {
                anchor: win_anchor,
                label: format!("sibling `tokio::select!` branch wins and cancels {uname}"),
                primary: true,
            });
        }
        out.push(CheckFinding {
            kind: FindingKind::CancelSafetyViolation {
                unit: ev.cancelled_unit,
                site: ev.site,
                effect_kind: ev.effect_kind,
            },
            severity: Severity::Error,
            title: format!("`tokio::select!` cancellation drops uncommitted effect in {uname}"),
            summary: format!(
                "Cancelled select! branch {uname} holds uncommitted side-effect at site {} across an `.await` point when dropped by a winning sibling branch.",
                ev.site
            ),
            hint: "Use cancel-safe primitives outside `select!`, hoist state mutations past `.await`, or pin/reuse the future across iterations.".to_string(),
            spans,
            blocked_units: Vec::new(),
            trace: Some(WitnessTrace::finite(
                steps,
                ev.target_state,
                "`tokio::select!` branch cancelled with uncommitted effect",
            )),
        });
    }

    let mut seen_blocking: FxHashSet<(ExecUnitId, TransId)> = FxHashSet::default();
    for ev in &ctx.blocking_in_async_events {
        if !seen_blocking.insert((ev.unit, ev.trans)) {
            continue;
        }
        let raw = ctx.graph.shortest_trace_to(ev.state);
        let mut steps: Vec<crate::ast::TraceStep> = raw
            .into_iter()
            .map(|(f, t, to)| crate::ast::TraceStep {
                from_state: f,
                trans: t,
                to_state: to,
            })
            .collect();
        steps.push(crate::ast::TraceStep {
            from_state: ev.state,
            trans: ev.trans,
            to_state: ev.target_state,
        });
        let uname = unit_label(ctx.db, ev.unit);
        let api_name = ctx.db.resolve(ev.api_name).to_string();
        let anchor = ctx.net.transitions[ev.trans.index()].anchor;
        out.push(CheckFinding {
            kind: FindingKind::BlockingInAsync {
                unit: ev.unit,
                api_name: api_name.clone(),
            },
            severity: Severity::Error,
            title: format!("Blocking call `{api_name}` inside async context {uname}"),
            summary: format!(
                "Async execution unit {uname} invokes synchronous blocking operation `{api_name}`, risking executor worker starvation or runtime deadlock."
            ),
            hint: "Move blocking I/O or `std::thread::sleep` into `tokio::task::spawn_blocking` or replace with an async equivalent (`tokio::time::sleep`, `tokio::fs`, `tokio::net`).".to_string(),
            spans: if anchor.is_valid() {
                vec![SpanLabel {
                    anchor,
                    label: format!("synchronous blocking call `{api_name}` inside async task"),
                    primary: true,
                }]
            } else {
                Vec::new()
            },
            blocked_units: Vec::new(),
            trace: Some(WitnessTrace::finite(
                steps,
                ev.target_state,
                "Blocking syscall inside async poll",
            )),
        });
    }

    let mut live_senders_place: FxHashMap<ResourceId, pn_ir::PlaceId> = FxHashMap::default();
    let mut items_ready_place: FxHashMap<ResourceId, pn_ir::PlaceId> = FxHashMap::default();
    let mut closed_flag_place: FxHashMap<ResourceId, pn_ir::PlaceId> = FxHashMap::default();
    for p in &ctx.net.places {
        match p.role {
            PlaceRoleKind::ChannelLiveSenders(res) => {
                live_senders_place.insert(res, p.id);
            }
            PlaceRoleKind::ChannelClosed(res) => {
                closed_flag_place.insert(res, p.id);
            }
            PlaceRoleKind::ResourcePool(res) => {
                if let Some(r) = ctx.db.resource(res)
                    && matches!(
                        r.kind,
                        pn_ir::ResourceKind::ChannelBounded { .. }
                            | pn_ir::ResourceKind::ChannelUnbounded
                            | pn_ir::ResourceKind::Oneshot
                    )
                {
                    items_ready_place.insert(res, p.id);
                }
            }
            _ => {}
        }
    }

    if !closed_flag_place.is_empty() {
        let mut seen_closed: FxHashSet<(ExecUnitId, ResourceId)> = FxHashSet::default();
        for s in 0..ctx.num_states {
            let su = s as u32;
            let toks = ctx.graph.state_tokens(su);
            for (d, tid) in ctx.graph.out_edges(su) {
                if let SemanticAction::ChannelSend { unit, res } = &ctx.net.transitions[tid.index()].action
                    && let Some(&cf_p) = closed_flag_place.get(res)
                    && toks.get(cf_p.index()).copied().unwrap_or(0) > 0
                    && seen_closed.insert((*unit, *res))
                {
                    let mut raw = ctx.graph.shortest_trace_to(su);
                    raw.push((su, tid, d));
                    let steps: Vec<crate::ast::TraceStep> = raw
                        .into_iter()
                        .map(|(f, t, to)| crate::ast::TraceStep {
                            from_state: f,
                            trans: t,
                            to_state: to,
                        })
                        .collect();
                    let uname = unit_label(ctx.db, *unit);
                    let rname = res_label(ctx.db, *res);
                    let anchor = ctx.net.transitions[tid.index()].anchor;
                    out.push(CheckFinding {
                        kind: FindingKind::ChannelClosedSendOrDeadlock {
                            unit: *unit,
                            res: *res,
                        },
                        severity: Severity::Warning,
                        title: format!("Send on closed channel `{rname}` in {uname}"),
                        summary: format!(
                            "{uname} executes `send` on `{rname}` after the receiver has already dropped or closed."
                        ),
                        hint: "Handle `SendError` gracefully or coordinate receiver shutdown before sending remaining messages.".to_string(),
                        spans: if anchor.is_valid() {
                            vec![SpanLabel {
                                anchor,
                                label: format!("{uname} sends into closed `{rname}`"),
                                primary: true,
                            }]
                        } else {
                            Vec::new()
                        },
                        blocked_units: Vec::new(),
                        trace: Some(WitnessTrace::finite(
                            steps,
                            d,
                            format!("Send on closed channel `{rname}` at S{su} -> S{d}"),
                        )),
                    });
                }
            }
        }
        for &s in &ctx.graph.deadlock_states {
            let toks = ctx.graph.state_tokens(s);
            for p in &ctx.net.places {
                if let PlaceRoleKind::ContendWait { unit, res } = p.role
                    && toks.get(p.id.index()).copied().unwrap_or(0) > 0
                    && let Some(&cf_p) = closed_flag_place.get(&res)
                    && toks.get(cf_p.index()).copied().unwrap_or(0) > 0
                    && seen_closed.insert((unit, res))
                {
                    let raw = ctx.graph.shortest_trace_to(s);
                    let steps: Vec<crate::ast::TraceStep> = raw
                        .into_iter()
                        .map(|(f, t, to)| crate::ast::TraceStep {
                            from_state: f,
                            trans: t,
                            to_state: to,
                        })
                        .collect();
                    let uname = unit_label(ctx.db, unit);
                    let rname = res_label(ctx.db, res);
                    out.push(CheckFinding {
                        kind: FindingKind::ChannelClosedSendOrDeadlock { unit, res },
                        severity: Severity::Error,
                        title: format!("Blocked send on closed channel `{rname}` in {uname}"),
                        summary: format!(
                            "{uname} stalls trying to reserve capacity on closed channel `{rname}`."
                        ),
                        hint: "Close or drop senders when receiver shuts down, or avoid blocking sends on closed bounded channels.".to_string(),
                        spans: if p.anchor.is_valid() {
                            vec![SpanLabel {
                                anchor: p.anchor,
                                label: format!("{uname} stalled sending on closed `{rname}`"),
                                primary: true,
                            }]
                        } else {
                            Vec::new()
                        },
                        blocked_units: collect_blocked_snapshot(ctx, s),
                        trace: Some(WitnessTrace::finite(
                            steps,
                            s,
                            format!("Blocked send on closed channel `{rname}` at S{s}"),
                        )),
                    });
                }
            }
        }
    }

    if !live_senders_place.is_empty() {
        let mut seen_hang: FxHashSet<(ExecUnitId, ResourceId)> = FxHashSet::default();
        for &s in &ctx.graph.deadlock_states {
            let toks = ctx.graph.state_tokens(s);
            for p in &ctx.net.places {
                if let PlaceRoleKind::ParkWait { unit, res } = p.role
                    && toks.get(p.id.index()).copied().unwrap_or(0) > 0
                    && let Some(&ls_p) = live_senders_place.get(&res)
                    && toks.get(ls_p.index()).copied().unwrap_or(0) > 0
                    && items_ready_place
                        .get(&res)
                        .is_none_or(|&ip| toks.get(ip.index()).copied().unwrap_or(0) == 0)
                    && seen_hang.insert((unit, res))
                {
                    let raw = ctx.graph.shortest_trace_to(s);
                    let steps: Vec<crate::ast::TraceStep> = raw
                        .into_iter()
                        .map(|(f, t, to)| crate::ast::TraceStep {
                            from_state: f,
                            trans: t,
                            to_state: to,
                        })
                        .collect();
                    let uname = unit_label(ctx.db, unit);
                    let rname = res_label(ctx.db, res);
                    out.push(CheckFinding {
                        kind: FindingKind::ChannelShutdownHang { unit, res },
                        severity: Severity::Error,
                        title: format!(
                            "Channel `{rname}` receiver hang in {uname} due to live `Sender`"
                        ),
                        summary: format!(
                            "{uname} waits indefinitely for `{rname}` EOF because at least one `Sender` clone remains alive in a blocked/parent scope."
                        ),
                        hint: "Drop all unused `Sender` handles before awaiting receiver loop termination (`while let Some(_) = rx.recv().await`).".to_string(),
                        spans: if p.anchor.is_valid() {
                            vec![SpanLabel {
                                anchor: p.anchor,
                                label: format!("{uname} parked awaiting `{rname}` while `Sender` ref-count > 0"),
                                primary: true,
                            }]
                        } else {
                            Vec::new()
                        },
                        blocked_units: collect_blocked_snapshot(ctx, s),
                        trace: Some(WitnessTrace::finite(
                            steps,
                            s,
                            format!("Channel `{rname}` shutdown hang at S{s}"),
                        )),
                    });
                }
            }
        }

        // Also detect partial channel shutdown hangs when an unrelated background loop keeps
        // `deadlock_states` empty (`AG(waiting(u, res) -> EF(!waiting(u, res)))` fails).
        for p in &ctx.net.places {
            let PlaceRoleKind::ParkWait { unit, res } = p.role else {
                continue;
            };
            if seen_hang.contains(&(unit, res)) || !live_senders_place.contains_key(&res) {
                continue;
            }
            let wait_atom = CtlFormula::Atom(AtomPred::Waiting {
                unit: UnitRef::Id(unit.0),
                res: ResRef::Id(res.0),
            });
            let prop = CtlFormula::AG(Box::new(CtlFormula::Implies(
                Box::new(wait_atom.clone()),
                Box::new(CtlFormula::EF(Box::new(CtlFormula::Not(Box::new(wait_atom))))),
            )));
            let r = check_ctl(ctx, &prop, &[]);
            if !r.holds {
                let fail_s = r.witness.as_ref().map(|w| w.terminal_state).unwrap_or(0);
                let wait_places: Vec<pn_ir::PlaceId> = ctx
                    .net
                    .places
                    .iter()
                    .filter(|cand| {
                        matches!(cand.role, PlaceRoleKind::ParkWait { unit: u, res: r } if u == unit && r == res)
                    })
                    .map(|cand| cand.id)
                    .collect();
                if can_truncation_hide_escape(ctx, fail_s, &wait_places) {
                    continue;
                }
                let toks = ctx.graph.state_tokens(fail_s);
                let ls_p = live_senders_place[&res];
                let items_empty = items_ready_place
                    .get(&res)
                    .is_none_or(|&ip| toks.get(ip.index()).copied().unwrap_or(0) == 0);
                if toks.get(ls_p.index()).copied().unwrap_or(0) > 0
                    && items_empty
                    && seen_hang.insert((unit, res))
                {
                    let uname = unit_label(ctx.db, unit);
                    let rname = res_label(ctx.db, res);
                    out.push(CheckFinding {
                        kind: FindingKind::ChannelShutdownHang { unit, res },
                        severity: Severity::Error,
                        title: format!(
                            "Channel `{rname}` receiver hang in {uname} due to live `Sender`"
                        ),
                        summary: format!(
                            "{uname} waits indefinitely for `{rname}` EOF because at least one `Sender` clone remains alive in a blocked/parent scope."
                        ),
                        hint: "Drop all unused `Sender` handles before awaiting receiver loop termination (`while let Some(_) = rx.recv().await`).".to_string(),
                        spans: if p.anchor.is_valid() {
                            vec![SpanLabel {
                                anchor: p.anchor,
                                label: format!("{uname} parked awaiting `{rname}` while `Sender` ref-count > 0"),
                                primary: true,
                            }]
                        } else {
                            Vec::new()
                        },
                        blocked_units: collect_blocked_snapshot(ctx, fail_s),
                        trace: r.witness,
                    });
                }
            }
        }
    }
    out
}

fn detect_order_violations(ctx: &EvalContext<'_>) -> Vec<CheckFinding> {
    let mut out = Vec::new();
    // Order Rule 1 (ptLTL): For every lock resource and every execution unit that
    // releases it, any `Release` (unlock) by that unit must be preceded historically
    // (`O(...)`) by an `AcquireEnter`/`AcquireTry` by the *same* unit on that same
    // resource (`unlock(u, r) -> O(lock(u, r))`). Binding per unit prevents another
    // thread's prior lock from masking an unmatched unlock in `u`.
    for r in ctx.db.resources() {
        if !r.kind.is_lock() {
            continue;
        }
        let mut releasing_units: Vec<ExecUnitId> = ctx
            .net
            .transitions
            .iter()
            .filter_map(|t| match t.action {
                SemanticAction::Release { unit, res, .. } if res == r.id => Some(unit),
                _ => None,
            })
            .collect();
        releasing_units.sort_unstable();
        releasing_units.dedup();

        for unit in releasing_units {
            let body = LtlFormula::Implies(
                Box::new(LtlFormula::Atom(AtomPred::Fired(TransFilter::And(
                    Box::new(TransFilter::Unit(UnitRef::Id(unit.0))),
                    Box::new(TransFilter::And(
                        Box::new(TransFilter::Resource(ResRef::Id(r.id.0))),
                        Box::new(TransFilter::Verb("unlock".to_string())),
                    )),
                )))),
                Box::new(LtlFormula::O(Box::new(LtlFormula::Atom(AtomPred::Fired(
                    TransFilter::And(
                        Box::new(TransFilter::Unit(UnitRef::Id(unit.0))),
                        Box::new(TransFilter::And(
                            Box::new(TransFilter::Resource(ResRef::Id(r.id.0))),
                            Box::new(TransFilter::Or(
                                Box::new(TransFilter::Verb("lock".to_string())),
                                Box::new(TransFilter::Verb("read_lock".to_string())),
                            )),
                        )),
                    ),
                ))))),
            );
            if let Ok(Some(trace)) = ptltl::check_globally_past(ctx, &body) {
                let anchor = trace
                    .steps
                    .last()
                    .map(|s| ctx.net.transitions[s.trans.index()].anchor)
                    .unwrap_or(r.decl_anchor);
                let uname = unit_label(ctx.db, unit);
                out.push(CheckFinding {
                    kind: FindingKind::OrderViolation {
                        rule: "unlock_before_lock".to_string(),
                        res: Some(r.id),
                    },
                    severity: Severity::Error,
                    title: format!(
                        "Order violation: `{}` released by {uname} without prior lock",
                        r.display_name
                    ),
                    summary: format!(
                        "{uname} reaches an unlock/release on `{}` along a path with no prior acquire by {uname}.",
                        r.display_name
                    ),
                    hint: "Ensure lock guards follow RAII scoping and aren't unlocked or transferred prematurely.".to_string(),
                    spans: if anchor.is_valid() {
                        vec![SpanLabel {
                            anchor,
                            label: format!("release of `{}` by {uname} without matching prior acquire", r.display_name),
                            primary: true,
                        }]
                    } else {
                        Vec::new()
                    },
                    blocked_units: Vec::new(),
                    trace: Some(trace),
                });
            }
        }
    }
    out
}

fn check_custom_specs(
    ctx: &EvalContext<'_>,
    specs: &[SpecFormula],
) -> (Vec<CheckFinding>, usize, Vec<String>) {
    let mut out = Vec::new();
    let mut vacuous_msgs = Vec::new();

    for spec in specs {
        match spec {
            SpecFormula::Invariant { name, pred } => {
                let ag = CtlFormula::AG(Box::new(pred.clone()));
                let r = check_ctl(ctx, &ag, &[]);
                if r.vacuous {
                    vacuous_msgs.push(format!("spec `{name}` may be vacuously true (antecedent never reached)"));
                }
                if !r.holds {
                    out.push(CheckFinding {
                        kind: FindingKind::SpecViolation {
                            spec_name: name.clone(),
                        },
                        severity: Severity::Error,
                        title: format!("Invariant specification `{name}` violated"),
                        summary: format!("Reachable state violates user invariant `{name}`."),
                        hint: "Inspect the counterexample trace to see how the invariant failed.".to_string(),
                        spans: r
                            .witness
                            .as_ref()
                            .and_then(|w| w.steps.last())
                            .map(|s| ctx.net.transitions[s.trans.index()].anchor)
                            .filter(|a| a.is_valid())
                            .map(|a| {
                                vec![SpanLabel {
                                    anchor: a,
                                    label: format!("step violating `{name}`"),
                                    primary: true,
                                }]
                            })
                            .unwrap_or_default(),
                        blocked_units: Vec::new(),
                        trace: r.witness,
                    });
                }
            }
            SpecFormula::Ctl {
                name,
                fairness,
                formula,
            } => {
                let r = check_ctl(ctx, formula, fairness);
                if r.vacuous {
                    vacuous_msgs.push(format!("CTL spec `{name}` may be vacuously true"));
                }
                if !r.holds {
                    out.push(CheckFinding {
                        kind: FindingKind::SpecViolation {
                            spec_name: name.clone(),
                        },
                        severity: Severity::Error,
                        title: format!("CTL specification `{name}` violated"),
                        summary: format!("Initial state does not satisfy CTL specification `{name}`."),
                        hint: "Check fairness assumptions or fix control flow violating the branching property.".to_string(),
                        spans: Vec::new(),
                        blocked_units: Vec::new(),
                        trace: r.witness,
                    });
                }
            }
            SpecFormula::Ltl {
                name,
                fairness,
                formula,
            } => match check_ltl(ctx, formula, fairness) {
                Ok(r) if !r.holds => {
                    out.push(CheckFinding {
                        kind: FindingKind::SpecViolation {
                            spec_name: name.clone(),
                        },
                        severity: Severity::Error,
                        title: format!("LTL specification `{name}` violated"),
                        summary: format!("System admits an execution trace violating `{name}`."),
                        hint: "Inspect the lasso counterexample trace to trace the cycle or bad prefix.".to_string(),
                        spans: Vec::new(),
                        blocked_units: Vec::new(),
                        trace: r.counterexample,
                    });
                }
                Err(e) => {
                    vacuous_msgs.push(format!("LTL spec `{name}` skipped: {e}"));
                }
                _ => {}
            },
        }
    }
    (out, 0, vacuous_msgs)
}

fn collect_blocked_snapshot(ctx: &EvalContext<'_>, state: u32) -> Vec<BlockedUnitSnapshot> {
    let mut snapshots: FxHashMap<ExecUnitId, BlockedUnitSnapshot> = FxHashMap::default();
    let held_slice = &ctx.held_locks[state as usize];

    for p in &ctx.net.places {
        let tokens = ctx.graph.states[state as usize].tokens(&ctx.graph.layout, p.id);
        if tokens == 0 {
            continue;
        }
        match p.role {
            PlaceRoleKind::ContendWait { unit, res } | PlaceRoleKind::ParkWait { unit, res } => {
                let entry = snapshots.entry(unit).or_insert_with(|| BlockedUnitSnapshot {
                    unit,
                    waiting_on: Some(res),
                    holding: Vec::new(),
                    anchor: p.anchor,
                });
                entry.waiting_on = Some(res);
                if p.anchor.is_valid() {
                    entry.anchor = p.anchor;
                }
            }
            PlaceRoleKind::Control(unit) => {
                snapshots.entry(unit).or_insert_with(|| BlockedUnitSnapshot {
                    unit,
                    waiting_on: None,
                    holding: Vec::new(),
                    anchor: p.anchor,
                });
            }
            _ => {}
        }
    }

    // Refine waiting resource by inspecting disabled transitions consuming each occupied Control place.
    for (_, snap) in &mut snapshots {
        if snap.waiting_on.is_none() {
            for t in &ctx.net.transitions {
                if t.unit == Some(snap.unit) && let Some(res) = t.action.resource() {
                    // Check if any Control place of `snap.unit` with >0 tokens feeds `t`.
                    let unit_ready = ctx.net.arcs_of_trans(t.id).any(|a| {
                        matches!(a.kind, pn_ir::NetArcKind::Input(_))
                            && ctx.net.places[a.place.index()].role.exec_unit() == Some(snap.unit)
                            && ctx.graph.states[state as usize].tokens(&ctx.graph.layout, a.place) > 0
                    });
                    if unit_ready {
                        snap.waiting_on = Some(res);
                        if t.anchor.is_valid() {
                            snap.anchor = t.anchor;
                        }
                        break;
                    }
                }
            }
        }
        snap.holding = held_slice
            .iter()
            .filter(|e| e.unit == snap.unit && e.count > 0)
            .map(|e| e.res)
            .collect();
    }

    let mut out: Vec<BlockedUnitSnapshot> = snapshots.into_values().collect();
    out.sort_unstable_by_key(|b| b.unit.0);
    out
}

fn unit_label(db: &DiagnosticDb, unit: ExecUnitId) -> String {
    db.exec_unit(unit)
        .map(|u| format!("{} (T{})", u.name, unit.0))
        .unwrap_or_else(|| format!("T{}", unit.0))
}

fn res_label(db: &DiagnosticDb, res: ResourceId) -> String {
    db.resource(res)
        .map(|r| r.display_name.clone())
        .unwrap_or_else(|| format!("Res#{}", res.0))
}

fn build_deadlock_summary(db: &DiagnosticDb, blocked: &[BlockedUnitSnapshot]) -> String {
    if blocked.is_empty() {
        return "System reached a state with no enabled transitions before all units finished."
            .to_string();
    }
    let parts: Vec<String> = blocked
        .iter()
        .map(|b| {
            let uname = unit_label(db, b.unit);
            let waits = b
                .waiting_on
                .map(|r| format!("waits for `{}`", res_label(db, r)))
                .unwrap_or_else(|| "blocked".to_string());
            if b.holding.is_empty() {
                format!("{uname} {waits}")
            } else {
                let held: Vec<String> = b.holding.iter().map(|&r| res_label(db, r)).collect();
                format!("{uname} holds [{}] and {waits}", held.join(", "))
            }
        })
        .collect();
    parts.join("; ")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dsl::parse_spec_named;
    use pn_engine::{ExploreConfig, explore};
    use pn_ir::{NetBuilder, PlaceRoleKind, ResourceKind, SourceAnchorId};

    #[test]
    fn all_nine_detectors_and_custom_spec_work() {
        let mut db = DiagnosticDb::new();
        let f_async = db.intern("async_worker");
        let f_other = db.intern("other");
        let u0 = db.add_exec_unit(pn_ir::ExecUnitKind::AsyncTask, "async_worker".into(), f_async, SourceAnchorId::NONE);
        let u1 = db.add_exec_unit(pn_ir::ExecUnitKind::OsThread, "other".into(), f_other, SourceAnchorId::NONE);
        let sync_res = db.add_resource("std_mtx".into(), None, ResourceKind::SyncMutex, SourceAnchorId::NONE, 1, 1);
        let shm_res = db.add_resource("SHARED".into(), None, ResourceKind::SharedMemLoc { is_static_mut: true }, SourceAnchorId::NONE, 0, 0);

        let mut b = NetBuilder::new();
        let p0_0 = b.add_place("p0_0".into(), PlaceRoleKind::Control(u0), 1, None, SourceAnchorId::NONE);
        let p0_1 = b.add_place("p0_1".into(), PlaceRoleKind::Control(u0), 0, None, SourceAnchorId::NONE);
        let p0_2 = b.add_place("p0_2".into(), PlaceRoleKind::Control(u0), 0, None, SourceAnchorId::NONE);
        let p0_end = b.add_place("p0_end".into(), PlaceRoleKind::FuncEnd(u0), 0, None, SourceAnchorId::NONE);
        let p1_0 = b.add_place("p1_0".into(), PlaceRoleKind::Control(u1), 1, None, SourceAnchorId::NONE);
        let p1_end = b.add_place("p1_end".into(), PlaceRoleKind::FuncEnd(u1), 0, None, SourceAnchorId::NONE);
        let p_mtx = b.add_place("std_mtx".into(), PlaceRoleKind::ResourcePool(sync_res), 1, Some(1), SourceAnchorId::NONE);

        // u0 acquires sync mutex, then hits SuspendAwait, then writes shared mem & releases
        let t_lock = b.add_transition("t_lock".into(), Some(u0), SemanticAction::AcquireEnter { unit: u0, res: sync_res, is_write: true }, SourceAnchorId::NONE);
        b.add_input(p0_0, t_lock, 1);
        b.add_input(p_mtx, t_lock, 1);
        b.add_output(t_lock, p0_1, 1);

        let t_await = b.add_transition("t_await".into(), Some(u0), SemanticAction::SuspendAwait { unit: u0 }, SourceAnchorId::NONE);
        b.add_input(p0_1, t_await, 1);
        b.add_output(t_await, p0_2, 1);

        let t_shm0 = b.add_transition("t_shm0".into(), Some(u0), SemanticAction::SharedMem(vec![pn_ir::SharedAccessEvent { res: shm_res, is_write: true, bb: 0, anchor: SourceAnchorId::NONE }]), SourceAnchorId::NONE);
        b.add_input(p0_2, t_shm0, 1);
        b.add_output(t_shm0, p0_end, 1);
        b.add_output(t_shm0, p_mtx, 1);

        let t_shm1 = b.add_transition("t_shm1".into(), Some(u1), SemanticAction::SharedMem(vec![pn_ir::SharedAccessEvent { res: shm_res, is_write: false, bb: 0, anchor: SourceAnchorId::NONE }]), SourceAnchorId::NONE);
        b.add_input(p1_0, t_shm1, 1);
        b.add_output(t_shm1, p1_end, 1);

        let net = b.build();
        let graph = explore(&net, &ExploreConfig::default(), &[]);

        let spec = parse_spec_named("no_sync_await", "INV: !sync_lock_at_await").unwrap();
        let cfg = CheckConfig {
            modes: vec![CheckMode::All],
            specs: vec![spec],
            enable_state_eq_pruning: true,
            compute_p_invariants: true,
            ..Default::default()
        };
        let report = run_checks(&net, &db, &graph, &cfg);
        assert!(report.findings.iter().any(|f| matches!(f.kind, FindingKind::SyncLockAcrossAwait { .. })));
        assert!(report.findings.iter().any(|f| matches!(f.kind, FindingKind::DataRace { .. })));
        assert!(report.findings.iter().any(|f| matches!(f.kind, FindingKind::SpecViolation { .. })));
        assert!(report.stats.p_invariants_found > 0);
    }

    #[test]
    fn summary_lock_resource_suppresses_spurious_double_lock() {
        let build_net_and_check = |mark_summary: bool| -> Vec<CheckFinding> {
            let mut db = DiagnosticDb::new();
            let f_main = db.intern("shard_worker");
            let u0 = db.add_exec_unit(
                pn_ir::ExecUnitKind::MainThread,
                "shard_worker".into(),
                f_main,
                SourceAnchorId::NONE,
            );
            let cap = if mark_summary { 2 } else { 1 };
            let res = db.add_resource(
                "shards#0".into(),
                None,
                ResourceKind::SyncMutex,
                SourceAnchorId::NONE,
                cap,
                cap,
            );
            if mark_summary {
                db.mark_summary_resource(res);
            }

            let mut b = NetBuilder::new();
            let p0 = b.add_place("p0".into(), PlaceRoleKind::Control(u0), 1, None, SourceAnchorId::NONE);
            let p1 = b.add_place("p1".into(), PlaceRoleKind::Control(u0), 0, None, SourceAnchorId::NONE);
            let p2_wait = b.add_place("p2_wait".into(), PlaceRoleKind::ContendWait { unit: u0, res }, 0, None, SourceAnchorId::NONE);
            let pend = b.add_place("pend".into(), PlaceRoleKind::FuncEnd(u0), 0, None, SourceAnchorId::NONE);
            let pool = b.add_place(
                "shards_pool".into(),
                PlaceRoleKind::ResourcePool(res),
                cap,
                Some(cap),
                SourceAnchorId::NONE,
            );

            let t1 = b.add_transition(
                "t_lock_0".into(),
                Some(u0),
                SemanticAction::AcquireEnter {
                    unit: u0,
                    res,
                    is_write: true,
                },
                SourceAnchorId::NONE,
            );
            b.add_input(p0, t1, 1);
            b.add_input(pool, t1, 1);
            b.add_output(t1, p1, 1);

            let t2_try = b.add_transition(
                "t_try_1".into(),
                Some(u0),
                SemanticAction::AcquireTry {
                    unit: u0,
                    res,
                    is_write: true,
                },
                SourceAnchorId::NONE,
            );
            b.add_input(p1, t2_try, 1);
            b.add_output(t2_try, p2_wait, 1);

            let t2 = b.add_transition(
                "t_lock_1".into(),
                Some(u0),
                SemanticAction::AcquireEnter {
                    unit: u0,
                    res,
                    is_write: true,
                },
                SourceAnchorId::NONE,
            );
            b.add_input(p2_wait, t2, 1);
            b.add_input(pool, t2, 1);
            b.add_output(t2, pend, 1);
            b.add_output(t2, pool, 2);

            let net = b.build();
            let graph = explore(&net, &ExploreConfig::default(), &[]);
            let cfg = CheckConfig {
                modes: vec![CheckMode::Deadlock],
                ..CheckConfig::default()
            };
            run_checks(&net, &db, &graph, &cfg).findings
        };

        let singleton_findings = build_net_and_check(false);
        assert!(
            singleton_findings
                .iter()
                .any(|f| matches!(f.kind, FindingKind::DoubleLock { .. })),
            "non-summary singleton mutex must report DoubleLock"
        );

        let summary_findings = build_net_and_check(true);
        assert!(
            !summary_findings
                .iter()
                .any(|f| matches!(f.kind, FindingKind::DoubleLock { .. })),
            "summary lock resource must suppress spurious DoubleLock, got {:?}",
            summary_findings
        );
    }

    #[test]
    fn detects_select_cancel_unsafe_partial_mutation() {
        let mut db = DiagnosticDb::new();
        let f_sel = db.intern("select_parent");
        let f_bad = db.intern("branch_unsafe");
        let f_win = db.intern("branch_win");
        let u_sel = db.add_exec_unit(
            pn_ir::ExecUnitKind::AsyncTask,
            "select_parent".into(),
            f_sel,
            SourceAnchorId::NONE,
        );
        let u_bad = db.add_exec_unit(
            pn_ir::ExecUnitKind::AsyncTask,
            "branch_unsafe".into(),
            f_bad,
            SourceAnchorId::NONE,
        );
        let u_win = db.add_exec_unit(
            pn_ir::ExecUnitKind::AsyncTask,
            "branch_win".into(),
            f_win,
            SourceAnchorId::NONE,
        );
        let atom = db.add_resource(
            "STATE".into(),
            None,
            ResourceKind::AtomicCell {
                default_ord: pn_ir::AtomicOrd::SeqCst,
            },
            SourceAnchorId::NONE,
            1,
            1,
        );

        let mut b = NetBuilder::new();
        let p_sel_wait = b.add_place(
            "sel_wait".into(),
            PlaceRoleKind::Control(u_sel),
            1,
            None,
            SourceAnchorId::NONE,
        );
        let p_sel_done = b.add_place(
            "sel_done".into(),
            PlaceRoleKind::FuncEnd(u_sel),
            0,
            None,
            SourceAnchorId::NONE,
        );
        let p_bad_0 = b.add_place(
            "bad_0".into(),
            PlaceRoleKind::Control(u_bad),
            1,
            None,
            SourceAnchorId::NONE,
        );
        let p_bad_1 = b.add_place(
            "bad_1".into(),
            PlaceRoleKind::Control(u_bad),
            0,
            None,
            SourceAnchorId::NONE,
        );
        let p_bad_end = b.add_place(
            "bad_end".into(),
            PlaceRoleKind::FuncEnd(u_bad),
            0,
            None,
            SourceAnchorId::NONE,
        );
        let p_win_0 = b.add_place(
            "win_0".into(),
            PlaceRoleKind::Control(u_win),
            1,
            None,
            SourceAnchorId::NONE,
        );
        let p_win_end = b.add_place(
            "win_end".into(),
            PlaceRoleKind::FuncEnd(u_win),
            0,
            None,
            SourceAnchorId::NONE,
        );
        let p_eff = b.add_place(
            "bad_eff".into(),
            PlaceRoleKind::UncommittedEffect {
                unit: u_bad,
                site: 1,
                kind: UncommittedEffectKind::HeuristicSideEffect,
            },
            0,
            Some(1),
            SourceAnchorId::NONE,
        );

        let t_store = b.add_transition(
            "bad_store".into(),
            Some(u_bad),
            SemanticAction::AtomicStore {
                unit: u_bad,
                res: atom,
                ord: pn_ir::AtomicOrd::SeqCst,
            },
            SourceAnchorId::NONE,
        );
        b.add_input(p_bad_0, t_store, 1);
        b.add_output(t_store, p_bad_1, 1);
        b.add_output(t_store, p_eff, 1);

        let t_ret = b.add_transition(
            "bad_ret".into(),
            Some(u_bad),
            SemanticAction::FuncReturn { unit: u_bad },
            SourceAnchorId::NONE,
        );
        b.add_input(p_bad_1, t_ret, 1);
        b.add_output(t_ret, p_bad_end, 1);
        b.add_arc(p_eff, t_ret, pn_ir::NetArcKind::Reset);

        let t_win = b.add_transition(
            "win_finish".into(),
            Some(u_win),
            SemanticAction::NoopControl,
            SourceAnchorId::NONE,
        );
        b.add_input(p_win_0, t_win, 1);
        b.add_output(t_win, p_win_end, 1);

        let t_sel_win = b.add_transition(
            "sel_win_cancel".into(),
            Some(u_sel),
            SemanticAction::SelectWinCancel {
                unit: u_win,
                cancelled_units: vec![u_bad],
            },
            SourceAnchorId::NONE,
        );
        b.add_input(p_sel_wait, t_sel_win, 1);
        b.add_input(p_win_end, t_sel_win, 1);
        b.add_output(t_sel_win, p_sel_done, 1);
        b.add_arc(p_eff, t_sel_win, pn_ir::NetArcKind::Reset);

        let net = b.build();
        let graph = explore(&net, &ExploreConfig::default(), &[]);
        let cfg = CheckConfig {
            modes: vec![CheckMode::Async],
            ..CheckConfig::default()
        };
        let report = run_checks(&net, &db, &graph, &cfg);
        assert!(
            report
                .findings
                .iter()
                .any(|f| matches!(f.kind, FindingKind::CancelSafetyViolation { .. })),
            "expected CancelSafetyViolation PN042 when select! cancels branch holding UncommittedEffect"
        );
    }

    #[test]
    fn detects_sync_blocking_call_inside_async_poll() {
        let run_case = |kind: pn_ir::ExecUnitKind| -> Vec<CheckFinding> {
            let mut db = DiagnosticDb::new();
            let fn_sym = db.intern("worker");
            let api_sym = db.intern("std::thread::sleep");
            let u0 = db.add_exec_unit(kind, "worker".into(), fn_sym, SourceAnchorId::NONE);

            let mut b = NetBuilder::new();
            let p0 = b.add_place("p0".into(), PlaceRoleKind::Control(u0), 1, None, SourceAnchorId::NONE);
            let pend = b.add_place("pend".into(), PlaceRoleKind::FuncEnd(u0), 0, None, SourceAnchorId::NONE);
            let t_blk = b.add_transition(
                "t_blocking".into(),
                Some(u0),
                SemanticAction::BlockingSyscall {
                    unit: u0,
                    api_name: api_sym,
                },
                SourceAnchorId::NONE,
            );
            b.add_input(p0, t_blk, 1);
            b.add_output(t_blk, pend, 1);

            let net = b.build();
            let graph = explore(&net, &ExploreConfig::default(), &[]);
            let cfg = CheckConfig {
                modes: vec![CheckMode::Async],
                ..CheckConfig::default()
            };
            run_checks(&net, &db, &graph, &cfg).findings
        };

        let async_findings = run_case(pn_ir::ExecUnitKind::AsyncTask);
        assert!(
            async_findings
                .iter()
                .any(|f| matches!(f.kind, FindingKind::BlockingInAsync { .. })),
            "AsyncTask calling std::thread::sleep must report BlockingInAsync PN043"
        );

        let os_findings = run_case(pn_ir::ExecUnitKind::OsThread);
        assert!(
            !os_findings
                .iter()
                .any(|f| matches!(f.kind, FindingKind::BlockingInAsync { .. })),
            "OsThread calling std::thread::sleep must not report BlockingInAsync"
        );
    }

    #[test]
    fn truncated_frontier_does_not_false_positive_pn001_pn003_or_pn005() {
        let mut db = DiagnosticDb::new();
        let fn_main = db.intern("main");
        let u0 = db.add_exec_unit(
            pn_ir::ExecUnitKind::MainThread,
            "main".into(),
            fn_main,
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
        let cv = db.add_resource(
            "cv".into(),
            None,
            pn_ir::ResourceKind::Condvar,
            SourceAnchorId::NONE,
            0,
            1,
        );

        let mut b = NetBuilder::new();
        let p_wait_mtx = b.add_place(
            "u0_contend".into(),
            PlaceRoleKind::ContendWait { unit: u0, res: mtx },
            1,
            Some(1),
            SourceAnchorId::NONE,
        );
        let p_park_cv = b.add_place(
            "u0_park".into(),
            PlaceRoleKind::ParkWait { unit: u0, res: cv },
            1,
            Some(1),
            SourceAnchorId::NONE,
        );
        let p_mtx = b.add_place(
            "mtx_pool".into(),
            PlaceRoleKind::ResourcePool(mtx),
            1,
            Some(1),
            SourceAnchorId::NONE,
        );
        let p_cv_sig = b.add_place(
            "cv_sig".into(),
            PlaceRoleKind::ResourcePool(cv),
            0,
            Some(1),
            SourceAnchorId::NONE,
        );
        let p_notifier = b.add_place(
            "notifier".into(),
            PlaceRoleKind::Control(u0),
            1,
            Some(1),
            SourceAnchorId::NONE,
        );
        let p_done = b.add_place(
            "u0_end".into(),
            PlaceRoleKind::FuncEnd(u0),
            0,
            Some(1),
            SourceAnchorId::NONE,
        );

        // Enabled transitions from initial state S0 (`t_acq` directly escapes `p_wait_mtx`;
        // `t_notify` produces `p_cv_sig` enabling `t_wake`), truncated at state_limit=1.
        let t_acq = b.add_transition(
            "acq_mtx".into(),
            Some(u0),
            SemanticAction::AcquireEnter {
                unit: u0,
                res: mtx,
                is_write: true,
            },
            SourceAnchorId::NONE,
        );
        b.add_input(p_wait_mtx, t_acq, 1);
        b.add_input(p_mtx, t_acq, 1);
        b.add_output(t_acq, p_done, 1);

        let t_notify = b.add_transition(
            "notify_cv".into(),
            Some(u0),
            SemanticAction::Notify {
                unit: u0,
                res: cv,
                notify_all: false,
            },
            SourceAnchorId::NONE,
        );
        b.add_input(p_notifier, t_notify, 1);
        b.add_output(t_notify, p_cv_sig, 1);

        let t_wake = b.add_transition(
            "wake_cv".into(),
            Some(u0),
            SemanticAction::WaitWake { unit: u0, res: cv },
            SourceAnchorId::NONE,
        );
        b.add_input(p_park_cv, t_wake, 1);
        b.add_input(p_cv_sig, t_wake, 1);
        b.add_output(t_wake, p_done, 1);

        let net = b.build();
        let graph = explore(
            &net,
            &ExploreConfig {
                state_limit: Some(1),
                ..ExploreConfig::default()
            },
            &[],
        );
        assert!(graph.truncated);
        assert_eq!(graph.truncated_states, vec![0]);

        let cfg = CheckConfig {
            modes: vec![CheckMode::Deadlock],
            ..CheckConfig::default()
        };
        let report = run_checks(&net, &db, &graph, &cfg);
        assert!(
            !report.findings.iter().any(|f| matches!(
                f.kind,
                FindingKind::GlobalDeadlock
                    | FindingKind::PartialDeadlock { .. }
                    | FindingKind::LostWakeup { .. }
            )),
            "truncated frontier must suppress PN001/PN003/PN005 when causal escapes are dropped, got {:?}",
            report.findings
        );
    }

    #[test]
    fn unrelated_truncated_loop_does_not_suppress_pn003_pn005_or_pn044() {
        let mut db = DiagnosticDb::new();
        let f_loop = db.intern("bg_loop");
        let f_mtx = db.intern("stuck_mtx");
        let f_cv = db.intern("stuck_cv");
        let f_rx = db.intern("stuck_rx");
        let u_loop = db.add_exec_unit(pn_ir::ExecUnitKind::OsThread, "bg_loop".into(), f_loop, SourceAnchorId::NONE);
        let u_mtx = db.add_exec_unit(pn_ir::ExecUnitKind::OsThread, "stuck_mtx".into(), f_mtx, SourceAnchorId::NONE);
        let u_cv = db.add_exec_unit(pn_ir::ExecUnitKind::OsThread, "stuck_cv".into(), f_cv, SourceAnchorId::NONE);
        let u_rx = db.add_exec_unit(pn_ir::ExecUnitKind::AsyncTask, "stuck_rx".into(), f_rx, SourceAnchorId::NONE);

        let mtx = db.add_resource("mtx".into(), None, pn_ir::ResourceKind::SyncMutex, SourceAnchorId::NONE, 1, 1);
        let cv = db.add_resource("cv".into(), None, pn_ir::ResourceKind::Condvar, SourceAnchorId::NONE, 0, 1);
        let ch = db.add_resource("ch".into(), None, pn_ir::ResourceKind::ChannelUnbounded, SourceAnchorId::NONE, 0, 16);

        let mut b = NetBuilder::new();
        // Unrelated looping counter that hits state_limit = 4.
        let p_loop_ctrl = b.add_place("loop_ctrl".into(), PlaceRoleKind::Control(u_loop), 1, Some(1), SourceAnchorId::NONE);
        let p_loop_cnt = b.add_place("loop_cnt".into(), PlaceRoleKind::Control(u_loop), 0, Some(10), SourceAnchorId::NONE);
        let t_inc = b.add_transition("loop_inc".into(), Some(u_loop), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p_loop_ctrl, t_inc, 1);
        b.add_output(t_inc, p_loop_ctrl, 1);
        b.add_output(t_inc, p_loop_cnt, 1);

        // Permanently stuck ContendWait (PN003): mutex pool is 0 with no releaser.
        let p_wait_mtx = b.add_place("wait_mtx".into(), PlaceRoleKind::ContendWait { unit: u_mtx, res: mtx }, 1, Some(1), SourceAnchorId::NONE);
        let p_mtx_pool = b.add_place("mtx_pool".into(), PlaceRoleKind::ResourcePool(mtx), 0, Some(1), SourceAnchorId::NONE);
        let p_mtx_end = b.add_place("mtx_end".into(), PlaceRoleKind::FuncEnd(u_mtx), 0, Some(1), SourceAnchorId::NONE);
        let t_acq = b.add_transition("acq".into(), Some(u_mtx), SemanticAction::AcquireEnter { unit: u_mtx, res: mtx, is_write: true }, SourceAnchorId::NONE);
        b.add_input(p_wait_mtx, t_acq, 1);
        b.add_input(p_mtx_pool, t_acq, 1);
        b.add_output(t_acq, p_mtx_end, 1);

        // Permanently stuck ParkWait on Condvar (PN005): signal is 0 with no notifier.
        let p_park_cv = b.add_place("park_cv".into(), PlaceRoleKind::ParkWait { unit: u_cv, res: cv }, 1, Some(1), SourceAnchorId::NONE);
        let p_cv_sig = b.add_place("cv_sig".into(), PlaceRoleKind::ResourcePool(cv), 0, Some(1), SourceAnchorId::NONE);
        let p_cv_end = b.add_place("cv_end".into(), PlaceRoleKind::FuncEnd(u_cv), 0, Some(1), SourceAnchorId::NONE);
        let t_wake = b.add_transition("wake_cv".into(), Some(u_cv), SemanticAction::WaitWake { unit: u_cv, res: cv }, SourceAnchorId::NONE);
        b.add_input(p_park_cv, t_wake, 1);
        b.add_input(p_cv_sig, t_wake, 1);
        b.add_output(t_wake, p_cv_end, 1);

        // Permanently stuck Channel receiver with live sender (PN044): no sender/closer transition.
        let p_park_rx = b.add_place("park_rx".into(), PlaceRoleKind::ParkWait { unit: u_rx, res: ch }, 1, Some(1), SourceAnchorId::NONE);
        let p_ch_items = b.add_place("ch_items".into(), PlaceRoleKind::ResourcePool(ch), 0, Some(16), SourceAnchorId::NONE);
        let p_ch_live = b.add_place("ch_live".into(), PlaceRoleKind::ChannelLiveSenders(ch), 1, Some(16), SourceAnchorId::NONE);
        let p_rx_end = b.add_place("rx_end".into(), PlaceRoleKind::FuncEnd(u_rx), 0, Some(1), SourceAnchorId::NONE);
        let t_recv = b.add_transition("recv_ch".into(), Some(u_rx), SemanticAction::ChannelRecv { unit: u_rx, res: ch }, SourceAnchorId::NONE);
        b.add_input(p_park_rx, t_recv, 1);
        b.add_input(p_ch_items, t_recv, 1);
        b.add_output(t_recv, p_rx_end, 1);
        let t_eof = b.add_transition("eof_ch".into(), Some(u_rx), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p_park_rx, t_eof, 1);
        b.add_arc(p_ch_live, t_eof, pn_ir::NetArcKind::Inhibitor(1));
        b.add_output(t_eof, p_rx_end, 1);

        let net = b.build();
        let graph = explore(
            &net,
            &ExploreConfig {
                state_limit: Some(4),
                ..ExploreConfig::default()
            },
            &[],
        );
        assert!(graph.truncated);
        assert!(graph.can_reach_truncated_frontier(0));

        let cfg = CheckConfig {
            modes: vec![CheckMode::Deadlock, CheckMode::Async],
            ..CheckConfig::default()
        };
        let report = run_checks(&net, &db, &graph, &cfg);
        assert!(
            report.findings.iter().any(|f| matches!(f.kind, FindingKind::PartialDeadlock { .. })),
            "unrelated truncated loop must NOT suppress genuine PN003 PartialDeadlock: {:?}",
            report.findings
        );
        assert!(
            report.findings.iter().any(|f| matches!(f.kind, FindingKind::LostWakeup { res, .. } if res == cv)),
            "unrelated truncated loop must NOT suppress genuine PN005 LostWakeup: {:?}",
            report.findings
        );
        assert!(
            report.findings.iter().any(|f| matches!(f.kind, FindingKind::ChannelShutdownHang { res, .. } if res == ch)),
            "unrelated truncated loop must NOT suppress genuine PN044 ChannelShutdownHang: {:?}",
            report.findings
        );
    }

    #[test]
    fn pn002_cycle_deadlock_requires_trapped_cycle_without_escape() {
        let build_case = |allow_escape: bool| -> Vec<CheckFinding> {
            let mut db = DiagnosticDb::new();
            let f0 = db.intern("waiter");
            let f1 = db.intern("spinner");
            let u0 = db.add_exec_unit(pn_ir::ExecUnitKind::OsThread, "waiter".into(), f0, SourceAnchorId::NONE);
            let u1 = db.add_exec_unit(pn_ir::ExecUnitKind::OsThread, "spinner".into(), f1, SourceAnchorId::NONE);
            let mtx = db.add_resource("mtx".into(), None, pn_ir::ResourceKind::SyncMutex, SourceAnchorId::NONE, 1, 1);

            let mut b = NetBuilder::new();
            let p_wait = b.add_place("u0_wait".into(), PlaceRoleKind::ContendWait { unit: u0, res: mtx }, 1, Some(1), SourceAnchorId::NONE);
            let p_u0_end = b.add_place("u0_end".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);
            let p_mtx = b.add_place("mtx_pool".into(), PlaceRoleKind::ResourcePool(mtx), if allow_escape { 1 } else { 0 }, Some(1), SourceAnchorId::NONE);

            let p_spin = b.add_place("u1_spin".into(), PlaceRoleKind::Control(u1), 1, Some(1), SourceAnchorId::NONE);
            let t_spin = b.add_transition("spin".into(), Some(u1), SemanticAction::NoopControl, SourceAnchorId::NONE);
            b.add_input(p_spin, t_spin, 1);
            b.add_output(t_spin, p_spin, 1);

            let t_acq = b.add_transition(
                "u0_acq".into(),
                Some(u0),
                SemanticAction::AcquireEnter { unit: u0, res: mtx, is_write: true },
                SourceAnchorId::NONE,
            );
            b.add_input(p_wait, t_acq, 1);
            b.add_input(p_mtx, t_acq, 1);
            b.add_output(t_acq, p_u0_end, 1);

            let net = b.build();
            let graph = explore(&net, &ExploreConfig::default(), &[]);
            let cfg = CheckConfig {
                modes: vec![CheckMode::Deadlock],
                enable_state_eq_pruning: false,
                ..CheckConfig::default()
            };
            run_checks(&net, &db, &graph, &cfg).findings
        };

        assert!(
            !build_case(true)
                .iter()
                .any(|f| matches!(f.kind, FindingKind::CycleDeadlock)),
            "transient contend cycle with an escape path must not fire PN002"
        );
        assert!(
            build_case(false)
                .iter()
                .any(|f| matches!(f.kind, FindingKind::CycleDeadlock)),
            "trapped contend cycle with zero escape path must fire PN002"
        );
    }

    #[test]
    fn pn006_starvation_ignores_unrelated_sibling_loop_under_weak_fairness() {
        let build_case = |sibling_touches_lock: bool| -> Vec<CheckFinding> {
            let mut db = DiagnosticDb::new();
            let f0 = db.intern("waiter");
            let f1 = db.intern("worker");
            let u0 = db.add_exec_unit(pn_ir::ExecUnitKind::OsThread, "waiter".into(), f0, SourceAnchorId::NONE);
            let u1 = db.add_exec_unit(pn_ir::ExecUnitKind::OsThread, "worker".into(), f1, SourceAnchorId::NONE);
            let mtx = db.add_resource("mtx".into(), None, pn_ir::ResourceKind::SyncMutex, SourceAnchorId::NONE, 1, 1);

            let mut b = NetBuilder::new();
            let p_u0_0 = b.add_place("u0_0".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
            let p_u0_wait = b.add_place("u0_wait".into(), PlaceRoleKind::ContendWait { unit: u0, res: mtx }, 0, Some(1), SourceAnchorId::NONE);
            let p_u0_end = b.add_place("u0_end".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);
            let p_mtx = b.add_place("mtx_pool".into(), PlaceRoleKind::ResourcePool(mtx), 1, Some(1), SourceAnchorId::NONE);

            let t0_try = b.add_transition("u0_try".into(), Some(u0), SemanticAction::AcquireTry { unit: u0, res: mtx, is_write: true }, SourceAnchorId::NONE);
            b.add_input(p_u0_0, t0_try, 1);
            b.add_output(t0_try, p_u0_wait, 1);

            let t0_enter = b.add_transition("u0_enter".into(), Some(u0), SemanticAction::AcquireEnter { unit: u0, res: mtx, is_write: true }, SourceAnchorId::NONE);
            b.add_input(p_u0_wait, t0_enter, 1);
            b.add_input(p_mtx, t0_enter, 1);
            b.add_output(t0_enter, p_mtx, 1);
            b.add_output(t0_enter, p_u0_end, 1);

            let p_u1_idle = b.add_place("u1_idle".into(), PlaceRoleKind::Control(u1), 1, Some(1), SourceAnchorId::NONE);
            if sibling_touches_lock {
                let p_u1_hold = b.add_place("u1_hold".into(), PlaceRoleKind::Control(u1), 0, Some(1), SourceAnchorId::NONE);
                let t1_lock = b.add_transition("u1_lock".into(), Some(u1), SemanticAction::AcquireEnter { unit: u1, res: mtx, is_write: true }, SourceAnchorId::NONE);
                b.add_input(p_u1_idle, t1_lock, 1);
                b.add_input(p_mtx, t1_lock, 1);
                b.add_output(t1_lock, p_u1_hold, 1);

                let t1_unlock = b.add_transition("u1_unlock".into(), Some(u1), SemanticAction::Release { unit: u1, res: mtx, is_write: true, is_cleanup: false }, SourceAnchorId::NONE);
                b.add_input(p_u1_hold, t1_unlock, 1);
                b.add_output(t1_unlock, p_u1_idle, 1);
                b.add_output(t1_unlock, p_mtx, 1);
            } else {
                let t1_loop = b.add_transition("u1_noop".into(), Some(u1), SemanticAction::NoopControl, SourceAnchorId::NONE);
                b.add_input(p_u1_idle, t1_loop, 1);
                b.add_output(t1_loop, p_u1_idle, 1);
            }

            let net = b.build();
            let graph = explore(&net, &ExploreConfig::default(), &[]);
            let cfg = CheckConfig {
                modes: vec![CheckMode::Starvation],
                enable_state_eq_pruning: false,
                ..CheckConfig::default()
            };
            run_checks(&net, &db, &graph, &cfg).findings
        };

        assert!(
            !build_case(false)
                .iter()
                .any(|f| matches!(f.kind, FindingKind::Starvation { .. })),
            "unrelated sibling loop must not cause false PN006 under weak fairness"
        );
        assert!(
            build_case(true)
                .iter()
                .any(|f| matches!(f.kind, FindingKind::Starvation { .. })),
            "competing lock-reacquire loop must still trigger PN006"
        );
    }

    #[test]
    fn pn041_detects_channel_send_after_receiver_close() {
        let run_case = |close_before_send: bool| -> Vec<CheckFinding> {
            let mut db = DiagnosticDb::new();
            let f_tx = db.intern("sender");
            let u_tx = db.add_exec_unit(pn_ir::ExecUnitKind::AsyncTask, "sender".into(), f_tx, SourceAnchorId::NONE);
            let ch = db.add_resource("mpsc_ch".into(), None, pn_ir::ResourceKind::ChannelUnbounded, SourceAnchorId::NONE, 0, 16);

            let mut b = NetBuilder::new();
            let p0 = b.add_place("tx_0".into(), PlaceRoleKind::Control(u_tx), 1, Some(1), SourceAnchorId::NONE);
            let p1 = b.add_place("tx_1".into(), PlaceRoleKind::Control(u_tx), 0, Some(1), SourceAnchorId::NONE);
            let pend = b.add_place("tx_end".into(), PlaceRoleKind::FuncEnd(u_tx), 0, Some(1), SourceAnchorId::NONE);
            let p_closed = b.add_place("ch_closed".into(), PlaceRoleKind::ChannelClosed(ch), 0, Some(1), SourceAnchorId::NONE);
            let p_items = b.add_place("ch_items".into(), PlaceRoleKind::ResourcePool(ch), 0, Some(16), SourceAnchorId::NONE);

            let t_close = b.add_transition("rx_close".into(), Some(u_tx), SemanticAction::ChannelClose { unit: u_tx, res: ch }, SourceAnchorId::NONE);
            let t_send = b.add_transition("tx_send".into(), Some(u_tx), SemanticAction::ChannelSend { unit: u_tx, res: ch }, SourceAnchorId::NONE);

            if close_before_send {
                b.add_input(p0, t_close, 1);
                b.add_output(t_close, p_closed, 1);
                b.add_output(t_close, p1, 1);

                b.add_input(p1, t_send, 1);
                b.add_output(t_send, p_items, 1);
                b.add_output(t_send, pend, 1);
            } else {
                b.add_input(p0, t_send, 1);
                b.add_output(t_send, p_items, 1);
                b.add_output(t_send, p1, 1);

                b.add_input(p1, t_close, 1);
                b.add_output(t_close, p_closed, 1);
                b.add_output(t_close, pend, 1);
            }

            let net = b.build();
            let graph = explore(&net, &ExploreConfig::default(), &[]);
            let cfg = CheckConfig {
                modes: vec![CheckMode::Async],
                ..CheckConfig::default()
            };
            run_checks(&net, &db, &graph, &cfg).findings
        };

        assert!(
            run_case(true)
                .iter()
                .any(|f| matches!(f.kind, FindingKind::ChannelClosedSendOrDeadlock { .. })),
            "ChannelSend while ChannelClosed==1 must fire PN041"
        );
        assert!(
            !run_case(false)
                .iter()
                .any(|f| matches!(f.kind, FindingKind::ChannelClosedSendOrDeadlock { .. })),
            "ChannelSend strictly before receiver close must not fire PN041"
        );
    }

    #[test]
    fn pn003_deduplicates_multiple_contend_wait_places_per_unit_res() {
        let mut db = DiagnosticDb::new();
        let file = db.register_file("src/main.rs", None);
        let f0 = db.intern("t0");
        let f1 = db.intern("t1");
        let a_unmarked = db.add_anchor(pn_ir::SourceAnchor {
            file,
            start_line: 10,
            start_col: 1,
            end_line: 10,
            end_col: 5,
            enclosing_fn: f0,
            ..Default::default()
        });
        let a_marked = db.add_anchor(pn_ir::SourceAnchor {
            file,
            start_line: 20,
            start_col: 1,
            end_line: 20,
            end_col: 5,
            enclosing_fn: f0,
            ..Default::default()
        });
        let u0 = db.add_exec_unit(pn_ir::ExecUnitKind::AsyncTask, "t0".into(), f0, SourceAnchorId::NONE);
        let u1 = db.add_exec_unit(pn_ir::ExecUnitKind::AsyncTask, "t1".into(), f1, SourceAnchorId::NONE);
        let mtx = db.add_resource("mtx".into(), None, pn_ir::ResourceKind::SyncMutex, SourceAnchorId::NONE, 1, 1);

        let mut b = NetBuilder::new();
        let p_mtx = b.add_place("mtx".into(), PlaceRoleKind::ResourcePool(mtx), 0, Some(1), SourceAnchorId::NONE);
        // u0 starts with a token in the second ContendWait place (a_marked); the first (a_unmarked) is never marked.
        let p_w0 = b.add_place("w0".into(), PlaceRoleKind::ContendWait { unit: u0, res: mtx }, 0, Some(1), a_unmarked);
        let p_w1 = b.add_place("w1".into(), PlaceRoleKind::ContendWait { unit: u0, res: mtx }, 1, Some(1), a_marked);
        let p_done = b.add_place("done".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);
        let t_acq0 = b.add_transition("acq0".into(), Some(u0), SemanticAction::AcquireEnter { unit: u0, res: mtx, is_write: true }, a_unmarked);
        let t_acq1 = b.add_transition("acq1".into(), Some(u0), SemanticAction::AcquireEnter { unit: u0, res: mtx, is_write: true }, a_marked);
        b.add_input(p_w0, t_acq0, 1);
        b.add_input(p_mtx, t_acq0, 1);
        b.add_output(t_acq0, p_done, 1);
        b.add_input(p_w1, t_acq1, 1);
        b.add_input(p_mtx, t_acq1, 1);
        b.add_output(t_acq1, p_done, 1);

        // Keep u1 looping so the failing state is a partial deadlock rather than a global deadlock.
        let p_u1 = b.add_place("u1".into(), PlaceRoleKind::Control(u1), 1, Some(1), SourceAnchorId::NONE);
        let t_u1 = b.add_transition("u1_loop".into(), Some(u1), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p_u1, t_u1, 1);
        b.add_output(t_u1, p_u1, 1);

        let net = b.build();
        let graph = explore(&net, &ExploreConfig::default(), &[]);
        let cfg = CheckConfig {
            modes: vec![CheckMode::Deadlock],
            enable_state_eq_pruning: false,
            ..CheckConfig::default()
        };
        let findings: Vec<_> = run_checks(&net, &db, &graph, &cfg)
            .findings
            .into_iter()
            .filter(|f| matches!(f.kind, FindingKind::PartialDeadlock { .. }))
            .collect();
        assert_eq!(findings.len(), 1, "expected 1 deduplicated PN003 finding, got {findings:?}");
        assert_eq!(findings[0].spans[0].anchor, a_marked, "should report the anchor marked at fail_s");
    }

    #[test]
    fn pn005_deduplicates_multiple_park_wait_places_per_unit_res() {
        let mut db = DiagnosticDb::new();
        let file = db.register_file("src/main.rs", None);
        let f0 = db.intern("t0");
        let a_unmarked = db.add_anchor(pn_ir::SourceAnchor {
            file,
            start_line: 10,
            start_col: 1,
            end_line: 10,
            end_col: 5,
            enclosing_fn: f0,
            ..Default::default()
        });
        let a_marked = db.add_anchor(pn_ir::SourceAnchor {
            file,
            start_line: 20,
            start_col: 1,
            end_line: 20,
            end_col: 5,
            enclosing_fn: f0,
            ..Default::default()
        });
        let u0 = db.add_exec_unit(pn_ir::ExecUnitKind::AsyncTask, "t0".into(), f0, SourceAnchorId::NONE);
        let cv = db.add_resource("cv".into(), None, pn_ir::ResourceKind::Condvar, SourceAnchorId::NONE, 0, 1);

        let mut b = NetBuilder::new();
        let p_sig = b.add_place("sig".into(), PlaceRoleKind::ResourcePool(cv), 0, Some(1), SourceAnchorId::NONE);
        let p_w0 = b.add_place("w0".into(), PlaceRoleKind::ParkWait { unit: u0, res: cv }, 0, Some(1), a_unmarked);
        let p_w1 = b.add_place("w1".into(), PlaceRoleKind::ParkWait { unit: u0, res: cv }, 1, Some(1), a_marked);
        let p_done = b.add_place("done".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);
        let t_w0 = b.add_transition("wake0".into(), Some(u0), SemanticAction::WaitWake { unit: u0, res: cv }, a_unmarked);
        let t_w1 = b.add_transition("wake1".into(), Some(u0), SemanticAction::WaitWake { unit: u0, res: cv }, a_marked);
        b.add_input(p_w0, t_w0, 1);
        b.add_input(p_sig, t_w0, 1);
        b.add_output(t_w0, p_done, 1);
        b.add_input(p_w1, t_w1, 1);
        b.add_input(p_sig, t_w1, 1);
        b.add_output(t_w1, p_done, 1);

        let net = b.build();
        let graph = explore(&net, &ExploreConfig::default(), &[]);
        let cfg = CheckConfig {
            modes: vec![CheckMode::Deadlock],
            enable_state_eq_pruning: false,
            ..CheckConfig::default()
        };
        let findings: Vec<_> = run_checks(&net, &db, &graph, &cfg)
            .findings
            .into_iter()
            .filter(|f| matches!(f.kind, FindingKind::LostWakeup { .. }))
            .collect();
        assert_eq!(findings.len(), 1, "expected 1 deduplicated PN005 finding, got {findings:?}");
        assert_eq!(findings[0].spans[0].anchor, a_marked, "should report the anchor marked at fail_s");
    }

    #[test]
    fn pn040_deduplicates_same_anchor_keeps_distinct_anchors() {
        let mut db = DiagnosticDb::new();
        let file = db.register_file("src/main.rs", None);
        let f0 = db.intern("task");
        let a_same = db.add_anchor(pn_ir::SourceAnchor {
            file,
            start_line: 13,
            start_col: 1,
            end_line: 13,
            end_col: 20,
            enclosing_fn: f0,
            ..Default::default()
        });
        let a_same_dup = db.add_anchor(pn_ir::SourceAnchor {
            file,
            start_line: 13,
            start_col: 1,
            end_line: 13,
            end_col: 20,
            enclosing_fn: f0,
            ..Default::default()
        });
        let a_other = db.add_anchor(pn_ir::SourceAnchor {
            file,
            start_line: 20,
            start_col: 1,
            end_line: 20,
            end_col: 20,
            enclosing_fn: f0,
            ..Default::default()
        });
        let u0 = db.add_exec_unit(pn_ir::ExecUnitKind::AsyncTask, "task".into(), f0, SourceAnchorId::NONE);
        let mtx = db.add_resource("mtx".into(), None, pn_ir::ResourceKind::SyncMutex, SourceAnchorId::NONE, 1, 1);

        let mut b = NetBuilder::new();
        let p0 = b.add_place("p0".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let p1 = b.add_place("p1".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let p2 = b.add_place("p2".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let p3 = b.add_place("p3".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let p_mtx = b.add_place("mtx".into(), PlaceRoleKind::ResourcePool(mtx), 1, Some(1), SourceAnchorId::NONE);

        let t_lock = b.add_transition("lock".into(), Some(u0), SemanticAction::AcquireEnter { unit: u0, res: mtx, is_write: true }, SourceAnchorId::NONE);
        let t_timer = b.add_transition("timer".into(), Some(u0), SemanticAction::TimerWait { unit: u0, duration_ns: Some(10), is_periodic: false }, a_same);
        let t_await1 = b.add_transition("await1".into(), Some(u0), SemanticAction::SuspendAwait { unit: u0 }, a_same_dup);
        let t_await2 = b.add_transition("await2".into(), Some(u0), SemanticAction::SuspendAwait { unit: u0 }, a_other);
        b.add_input(p0, t_lock, 1);
        b.add_input(p_mtx, t_lock, 1);
        b.add_output(t_lock, p1, 1);
        b.add_input(p1, t_timer, 1);
        b.add_output(t_timer, p2, 1);
        b.add_input(p2, t_await1, 1);
        b.add_output(t_await1, p3, 1);
        b.add_input(p3, t_await2, 1);
        b.add_output(t_await2, p3, 1);

        let net = b.build();
        let graph = explore(&net, &ExploreConfig::default(), &[]);
        let cfg = CheckConfig {
            modes: vec![CheckMode::Async],
            enable_state_eq_pruning: false,
            ..CheckConfig::default()
        };
        let findings: Vec<_> = run_checks(&net, &db, &graph, &cfg)
            .findings
            .into_iter()
            .filter(|f| matches!(f.kind, FindingKind::SyncLockAcrossAwait { .. }))
            .collect();
        assert_eq!(findings.len(), 2, "same anchor should dedup while distinct anchor remains, got {findings:?}");
    }

    #[test]
    fn pn030_detects_cross_thread_unlock_without_own_prior_lock() {
        let mut db = DiagnosticDb::new();
        let f0 = db.intern("holder");
        let f1 = db.intern("stranger");
        let u0 = db.add_exec_unit(pn_ir::ExecUnitKind::OsThread, "holder".into(), f0, SourceAnchorId::NONE);
        let u1 = db.add_exec_unit(pn_ir::ExecUnitKind::OsThread, "stranger".into(), f1, SourceAnchorId::NONE);
        let mtx = db.add_resource("mtx".into(), None, pn_ir::ResourceKind::SyncMutex, SourceAnchorId::NONE, 1, 1);

        let mut b = NetBuilder::new();
        let p0_0 = b.add_place("p0_0".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let p0_1 = b.add_place("p0_1".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let p0_end = b.add_place("p0_end".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);
        let p1_0 = b.add_place("p1_0".into(), PlaceRoleKind::Control(u1), 0, Some(1), SourceAnchorId::NONE);
        let p1_end = b.add_place("p1_end".into(), PlaceRoleKind::FuncEnd(u1), 0, Some(1), SourceAnchorId::NONE);
        let p_mtx = b.add_place("mtx".into(), PlaceRoleKind::ResourcePool(mtx), 1, Some(1), SourceAnchorId::NONE);

        // u0 locks mtx, then enables u1, which releases mtx without ever locking it itself!
        let t_lock = b.add_transition("u0_lock".into(), Some(u0), SemanticAction::AcquireEnter { unit: u0, res: mtx, is_write: true }, SourceAnchorId::NONE);
        b.add_input(p0_0, t_lock, 1);
        b.add_input(p_mtx, t_lock, 1);
        b.add_output(t_lock, p0_1, 1);
        b.add_output(t_lock, p1_0, 1);

        let t_stranger_unlock = b.add_transition("u1_unlock".into(), Some(u1), SemanticAction::Release { unit: u1, res: mtx, is_write: true, is_cleanup: false }, SourceAnchorId::NONE);
        b.add_input(p1_0, t_stranger_unlock, 1);
        b.add_output(t_stranger_unlock, p_mtx, 1);
        b.add_output(t_stranger_unlock, p1_end, 1);

        let t_u0_done = b.add_transition("u0_done".into(), Some(u0), SemanticAction::FuncReturn { unit: u0 }, SourceAnchorId::NONE);
        b.add_input(p0_1, t_u0_done, 1);
        b.add_output(t_u0_done, p0_end, 1);

        let net = b.build();
        let graph = explore(&net, &ExploreConfig::default(), &[]);
        let cfg = CheckConfig {
            modes: vec![CheckMode::Order],
            ..CheckConfig::default()
        };
        let report = run_checks(&net, &db, &graph, &cfg);
        assert!(
            report.findings.iter().any(|f| matches!(f.kind, FindingKind::OrderViolation { res: Some(r), .. } if r == mtx)),
            "u0's prior lock must NOT mask u1's unlock-without-lock PN030 violation: {:?}",
            report.findings
        );
    }

    #[test]
    fn verification_basis_separates_formal_model_checking_from_static_lints() {
        assert_eq!(
            FindingKind::GlobalDeadlock.verification_basis(),
            VerificationBasis::PetriNetModelCheck
        );
        assert_eq!(
            FindingKind::DataRace {
                res: ResourceId(0),
                unit1: ExecUnitId(0),
                unit2: ExecUnitId(1),
                access1_is_write: true,
                access2_is_write: false,
            }
            .verification_basis(),
            VerificationBasis::PetriNetModelCheck
        );
        assert_eq!(
            FindingKind::CancelSafetyViolation {
                unit: ExecUnitId(0),
                site: 1,
                effect_kind: UncommittedEffectKind::ModeledProtocol,
            }
            .verification_basis(),
            VerificationBasis::PetriNetModelCheck
        );
        assert_eq!(
            FindingKind::CancelSafetyViolation {
                unit: ExecUnitId(0),
                site: 2,
                effect_kind: UncommittedEffectKind::SyntacticApiMarker,
            }
            .verification_basis(),
            VerificationBasis::StaticPatternLint
        );
        assert_eq!(
            FindingKind::CancelSafetyViolation {
                unit: ExecUnitId(0),
                site: 3,
                effect_kind: UncommittedEffectKind::HeuristicSideEffect,
            }
            .verification_basis(),
            VerificationBasis::StaticPatternLint
        );
        assert_eq!(
            FindingKind::BlockingInAsync {
                unit: ExecUnitId(0),
                api_name: "std::thread::sleep".to_string(),
            }
            .verification_basis(),
            VerificationBasis::StaticPatternLint
        );
        assert_eq!(
            FindingKind::AtomicityViolation {
                pattern: "AV1".to_string(),
                res: ResourceId(0),
                victim: ExecUnitId(0),
                intruder: ExecUnitId(1),
            }
            .verification_basis(),
            VerificationBasis::StaticPatternLint
        );
    }
}
