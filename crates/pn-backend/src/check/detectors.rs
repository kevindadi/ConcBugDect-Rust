//! Built-in concurrency bug detectors (`PN001`–`PN050`) and custom-spec runner.
//!
//! # Detector Coverage & Verification Basis
//! Orchestrates parallel rule evaluation over an [`EvalContext`] and [`CsrStateGraph`]:
//! - **Deadlock (`PN001`–`PN005`)**: Global deadlocks (`PN001`), BSCC-partitioned cycle
//!   deadlocks (`PN002`, guarded against truncated escapes and synchronized with `PN007`),
//!   partial lock deadlocks (`PN003`), re-entrant double-locks (`PN004`), and lost wakeups
//!   (`PN005`). Multi-state CTL detectors (`PN003`, `PN005`, `PN044`) search all violating
//!   states in shortest-path order rather than stopping at a single filtered witness.
//! - **Liveness & Soundness (`PN006`–`PN009`)**: Fair lock starvation (`PN006`), BSCC
//!   livelocks (`PN007`, unioning active units across all BSCC states), workflow-net proper
//!   termination conservation (`PN008`, checking both `ResourcePool` deficits/surpluses and
//!   leaked `HeldGuard` places), and orphaned tasks on `main` exit (`PN009`, replaying exact
//!   lock ownership along each witness path).
//! - **Data Race, Atomicity, Order, Async, Boundedness, & Custom Specs (`PN010`–`PN050`)**:
//!   Co-enabled `SharedMem` races with algebraic P-invariant proofs (`PN010`), capacity
//!   overflows & token pumps (`PN011`), L0-dead sync transitions (`PN012`, excluding defensive
//!   cleanup releases and closed-channel error paths while including entry-blocked units),
//!   atomicity/WeakMP DFAs (`PN020`), ptLTL/path lock order (`PN030`/`PN031`), async hazards
//!   (`PN040`–`PN044`), and user INV/CTL/LTL specs (`PN050`).

use std::collections::VecDeque;
use std::time::{Duration, Instant};

use fixedbitset::FixedBitSet;
use crate::engine::{CsrStateGraph, SccSummary};
use crate::ir::{
    CompiledNet, DiagnosticDb, ExecUnitId, ExecUnitKind, NetArcKind, PlaceId, PlaceRoleKind,
    ResourceId, ResourceKind, SemanticAction, SourceAnchorId, TransId, UncommittedEffectKind,
};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};

use crate::check::algebraic::{
    PSemiflow, PruneVerdict, StateEquationPruner, TokenPump, detect_token_pumps, p_semiflows,
    prove_pair_unreachable, t_semiflows,
};
use crate::check::ast::{
    AtomPred, CtlFormula, FairnessConstraint, LtlFormula, ResRef, SpecFormula, TraceKind,
    TraceStep, TransFilter, UnitRef, WitnessTrace,
};
use crate::check::ctl::{check_ctl, try_check_ctl};
use crate::check::eval_ctx::EvalContext;
use crate::check::ltl::check_ltl;
use crate::check::ptltl;
use crate::check::symbolic::{SymbolicDeadlockVerdict, analyze_deadlock_structurally};
use crate::check::trace_automata::find_atomicity_violations;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum CheckMode {
    Deadlock,
    DataRace,
    Atomic,
    Async,
    Starvation,
    Order,
    Soundness,
    Boundedness,
    Check,
    All,
}

impl CheckMode {
    pub fn includes(self, target: CheckMode) -> bool {
        if self == target {
            return true;
        }
        if self == CheckMode::All {
            return !matches!(target, CheckMode::Boundedness);
        }
        false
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
    Livelock {
        active_units: Vec<ExecUnitId>,
        bscc_size: usize,
    },
    ResourceLeak {
        res: ResourceId,
        expected_tokens: u16,
        actual_tokens: u16,
    },
    OrphanedTask {
        unit: ExecUnitId,
        holding: Vec<ResourceId>,
    },
    DataRace {
        res: ResourceId,
        unit1: ExecUnitId,
        unit2: ExecUnitId,
        access1_is_write: bool,
        access2_is_write: bool,
    },
    CapacityOverflow {
        place_name: String,
        res: Option<ResourceId>,
        capacity: u16,
        kind: String,
    },
    DeadSyncTransition {
        trans_name: String,
        unit: Option<ExecUnitId>,
        res: Option<ResourceId>,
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
    OverRelease {
        unit: ExecUnitId,
        res: ResourceId,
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
            Self::LostWakeup { .. } | Self::Starvation { .. } | Self::Livelock { .. } => "liveness",
            Self::ResourceLeak { .. } | Self::OrphanedTask { .. } => "soundness",
            Self::DataRace { .. } => "datarace",
            Self::CapacityOverflow { .. } | Self::DeadSyncTransition { .. } => "boundedness",
            Self::AtomicityViolation { .. } => "atomic",
            Self::OrderViolation { .. } | Self::OverRelease { .. } => "order",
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
            Self::Livelock { .. } => "PN007",
            Self::ResourceLeak { .. } => "PN008",
            Self::OrphanedTask { .. } => "PN009",
            Self::DataRace { .. } => "PN010",
            Self::CapacityOverflow { .. } => "PN011",
            Self::DeadSyncTransition { .. } => "PN012",
            Self::AtomicityViolation { .. } => "PN020",
            Self::OrderViolation { .. } => "PN030",
            Self::OverRelease { .. } => "PN031",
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
            | Self::Livelock { .. }
            | Self::ResourceLeak { .. }
            | Self::OrphanedTask { .. }
            | Self::DataRace { .. }
            | Self::CapacityOverflow { .. }
            | Self::DeadSyncTransition { .. }
            | Self::OrderViolation { .. }
            | Self::OverRelease { .. }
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
    pub t_invariants_found: usize,
    pub p_invariant_mutex_proofs: usize,
    pub token_pumps_found: usize,
    pub bscc_count: usize,
    pub is_reversible: bool,
    pub has_home_state: bool,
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
    let t_invs = if cfg.compute_p_invariants {
        t_semiflows(net)
    } else {
        Vec::new()
    };

    let wants_deadlock = cfg.modes.iter().any(|m| m.includes(CheckMode::Deadlock));
    let wants_datarace = cfg.modes.iter().any(|m| m.includes(CheckMode::DataRace));
    let wants_atomic = cfg.modes.iter().any(|m| m.includes(CheckMode::Atomic));
    let wants_async = cfg.modes.iter().any(|m| m.includes(CheckMode::Async));
    let wants_starvation = cfg.modes.iter().any(|m| m.includes(CheckMode::Starvation));
    let wants_order = cfg.modes.iter().any(|m| m.includes(CheckMode::Order));
    let wants_soundness = cfg.modes.iter().any(|m| m.includes(CheckMode::Soundness));
    let wants_boundedness = cfg.modes.iter().any(|m| m.includes(CheckMode::Boundedness));
    let wants_check =
        !cfg.specs.is_empty() || cfg.modes.iter().any(|m| m.includes(CheckMode::Check));

    let scc_summary = if wants_soundness {
        Some(graph.compute_sccs())
    } else {
        None
    };
    let token_pumps = if wants_boundedness {
        detect_token_pumps(net)
    } else {
        Vec::new()
    };
    let p_invariant_mutex_proofs = if wants_datarace {
        count_algebraic_race_free_pairs(net, &semiflows, pruner.as_ref())
    } else {
        0
    };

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

    if wants_soundness {
        detector_names.push("soundness");
        let ctx_ref = &ctx;
        let scc_ref = scc_summary.as_ref();
        tasks.push((
            "soundness",
            Box::new(move || {
                let mut out = Vec::new();
                if let Some(scc) = scc_ref {
                    out.extend(detect_livelocks(ctx_ref, scc, wants_deadlock));
                }
                out.extend(detect_resource_leaks(ctx_ref));
                out.extend(detect_orphaned_tasks(ctx_ref));
                (out, 0, Vec::new())
            }),
        ));
    }

    if wants_boundedness {
        detector_names.push("boundedness");
        let ctx_ref = &ctx;
        let pumps_ref = &token_pumps;
        let pruner_ref = pruner.as_ref();
        tasks.push((
            "boundedness",
            Box::new(move || {
                let mut out = Vec::new();
                out.extend(detect_capacity_overflows(ctx_ref, pumps_ref));
                out.extend(detect_dead_sync_transitions(ctx_ref, pruner_ref));
                (out, 0, Vec::new())
            }),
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
        t_invariants_found: t_invs.len(),
        p_invariant_mutex_proofs,
        token_pumps_found: token_pumps.len(),
        bscc_count: scc_summary.as_ref().map_or(0, |s| s.bsccs.len()),
        is_reversible: scc_summary.as_ref().is_some_and(|s| s.is_reversible),
        has_home_state: scc_summary.as_ref().is_some_and(|s| s.has_home_state),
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

    // Cycle deadlock (`PN002`): inspect every nontrivial Bottom SCC (BSCC) where at least
    // one `ContendWait` place remains >0 on every state of the BSCC (exact partition with
    // `PN007`), guarded against truncated escapes and without an early `break;` so secondary
    // stuck BSCCs are also reported.
    let n = ctx.num_states;
    if n == 0 {
        return out;
    }

    let contend_places: Vec<(crate::ir::PlaceId, ExecUnitId, ResourceId)> = ctx
        .net
        .places()
        .iter()
        .filter_map(|p| match p.label.role {
            PlaceRoleKind::ContendWait { unit, res } => {
                Some((PlaceId(p.id.index() as u32), unit, res))
            }
            _ => None,
        })
        .collect();
    if contend_places.is_empty() {
        return out;
    }

    let scc_summary = ctx.graph.compute_sccs();
    let mut seen_cycle_sigs: FxHashSet<Vec<(ExecUnitId, Option<ResourceId>)>> = FxHashSet::default();
    let mut seen_cycle_sccs: FxHashSet<usize> = FxHashSet::default();

    for &ci in &scc_summary.nontrivial_bsccs {
        let comp = &scc_summary.sccs[ci];
        let ws = *comp
            .iter()
            .min_by_key(|&&s| ctx.graph.shortest_trace_to(s).len())
            .unwrap();
        let has_truncated = comp.iter().any(|&s| ctx.graph.is_truncated_frontier(s));

        // Find a ContendWait place permanently marked across the entire BSCC whose escape
        // cannot have been hidden by state-limit truncation.
        let stuck_entry = contend_places.iter().copied().find(|&(p, _, _)| {
            comp.iter()
                .all(|&s| ctx.graph.states[s as usize].tokens(&ctx.graph.layout, p) > 0)
                && (!has_truncated || !can_truncation_hide_escape(ctx, ws, &[p]))
        });
        let Some((p, unit, res)) = stuck_entry else {
            continue;
        };

        seen_cycle_sccs.insert(ci);
        let blocked = collect_blocked_snapshot(ctx, ws);
        let mut sig: Vec<(ExecUnitId, Option<ResourceId>)> =
            blocked.iter().map(|b| (b.unit, b.waiting_on)).collect();
        sig.sort_unstable();
        if !seen_cycle_sigs.insert(sig) {
            continue;
        }

        let raw = ctx.graph.shortest_trace_to(ws);
        let trace = WitnessTrace::from_path(&raw, format!("Cycle livelock/deadlock at S{ws}"));
        let uname = unit_label(ctx.db, unit);
        let rname = res_label(ctx.db, res);
        out.push(CheckFinding {
            kind: FindingKind::CycleDeadlock,
            severity: Severity::Error,
            title: format!("Cycle deadlock/livelock: {uname} permanently stalled on `{rname}`"),
            summary: format!("{uname} remains trapped waiting on `{rname}` while sibling execution units loop in cycle from S{ws}."),
            hint: "Break spin/retry cycles or avoid blocking one unit inside an infinite loop holding shared resources.".to_string(),
            spans: vec![SpanLabel {
                anchor: ctx.net.place_anchor(p),
                label: format!("{uname} spins/waits indefinitely for `{rname}`"),
                primary: true,
            }],
            blocked_units: blocked,
            trace: Some(trace),
        });
    }

    // Truncated-graph fallback: if truncation created a downstream dead-end frontier on an
    // unrelated thread, a genuinely trapped cycle inside `contend_bs \ can_escape` might sit
    // in a non-bottom nontrivial SCC; still check it while guarding against truncated escapes.
    if ctx.graph.truncated {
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
            let mut can_escape = FixedBitSet::with_capacity(n);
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
            let mut trapped_bs = contend_bs;
            trapped_bs.difference_with(&can_escape);

            for (ci, comp) in scc_summary.sccs.iter().enumerate() {
                if seen_cycle_sccs.contains(&ci) {
                    continue;
                }
                let is_nontrivial = comp.len() > 1
                    || ctx
                        .graph
                        .out_edges(comp[0])
                        .any(|(d, _)| d == comp[0]);
                if !is_nontrivial || !comp.iter().all(|&s| trapped_bs.contains(s as usize)) {
                    continue;
                }
                let ws = *comp
                    .iter()
                    .min_by_key(|&&s| ctx.graph.shortest_trace_to(s).len())
                    .unwrap();
                if ctx.graph.is_truncated_frontier(ws)
                    || can_truncation_hide_escape(ctx, ws, &[p])
                {
                    continue;
                }
                seen_cycle_sccs.insert(ci);
                let blocked = collect_blocked_snapshot(ctx, ws);
                let mut sig: Vec<(ExecUnitId, Option<ResourceId>)> =
                    blocked.iter().map(|b| (b.unit, b.waiting_on)).collect();
                sig.sort_unstable();
                if !seen_cycle_sigs.insert(sig) {
                    continue;
                }
                let raw = ctx.graph.shortest_trace_to(ws);
                let trace =
                    WitnessTrace::from_path(&raw, format!("Cycle livelock/deadlock at S{ws}"));
                let uname = unit_label(ctx.db, unit);
                let rname = res_label(ctx.db, res);
                out.push(CheckFinding {
                    kind: FindingKind::CycleDeadlock,
                    severity: Severity::Error,
                    title: format!("Cycle deadlock/livelock: {uname} permanently stalled on `{rname}`"),
                    summary: format!("{uname} remains trapped waiting on `{rname}` while sibling execution units loop in cycle from S{ws}."),
                    hint: "Break spin/retry cycles or avoid blocking one unit inside an infinite loop holding shared resources.".to_string(),
                    spans: vec![SpanLabel {
                        anchor: ctx.net.place_anchor(p),
                        label: format!("{uname} spins/waits indefinitely for `{rname}`"),
                        primary: true,
                    }],
                    blocked_units: blocked,
                    trace: Some(trace),
                });
            }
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
        let mut steps: Vec<crate::check::ast::TraceStep> = raw
            .into_iter()
            .map(|(f, t, to)| crate::check::ast::TraceStep {
                from_state: f,
                trans: t,
                to_state: to,
            })
            .collect();
        steps.push(crate::check::ast::TraceStep {
            from_state: ev.state,
            trans: ev.trans,
            to_state: ev.target_state,
        });
        let uname = unit_label(ctx.db, ev.unit);
        let rname = res_label(ctx.db, ev.res);
        let anchor = ctx.net.trans_anchor(ev.trans);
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
    wait_places: &[crate::ir::PlaceId],
) -> bool {
    if !ctx.graph.truncated || ctx.graph.truncated_states.is_empty() || wait_places.is_empty() {
        return false;
    }

    let n_places = ctx.net.num_places();
    let n_trans = ctx.net.num_transitions();

    // Precompute per-place producers (can increase tokens) and consumers (can decrease tokens).
    let mut increasers: Vec<Vec<TransId>> = vec![Vec::new(); n_places];
    let mut decreasers: Vec<Vec<TransId>> = vec![Vec::new(); n_places];
    for t in ctx.net.transitions() {
        let tid = TransId(t.id.index() as u32);
        for arc in ctx.net.arcs_of_trans(tid) {
            match arc.kind {
                crate::ir::NetArcKind::Output(_) => {
                    increasers[arc.place.index()].push(tid);
                }
                crate::ir::NetArcKind::Input(_) | crate::ir::NetArcKind::Reset => {
                    decreasers[arc.place.index()].push(tid);
                }
                crate::ir::NetArcKind::BroadcastTo(dst) => {
                    decreasers[arc.place.index()].push(tid);
                    increasers[dst.index()].push(tid);
                }
                crate::ir::NetArcKind::Read(_) | crate::ir::NetArcKind::Inhibitor(_) => {}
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
                crate::ir::NetArcKind::Input(_)
                | crate::ir::NetArcKind::Read(_)
                | crate::ir::NetArcKind::BroadcastTo(_) => {
                    for &dep in &increasers[arc.place.index()] {
                        if !cone_trans.contains(dep.index()) {
                            cone_trans.insert(dep.index());
                            worklist.push_back(dep);
                        }
                    }
                }
                crate::ir::NetArcKind::Inhibitor(_) => {
                    for &dep in &decreasers[arc.place.index()] {
                        if !cone_trans.contains(dep.index()) {
                            cone_trans.insert(dep.index());
                            worklist.push_back(dep);
                        }
                    }
                }
                crate::ir::NetArcKind::Output(_) | crate::ir::NetArcKind::Reset => {}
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
            crate::ir::NetArcKind::Input(w) | crate::ir::NetArcKind::Read(w) => {
                if tok < w {
                    return false;
                }
            }
            crate::ir::NetArcKind::Inhibitor(w) => {
                if tok >= w {
                    return false;
                }
            }
            crate::ir::NetArcKind::Output(_)
            | crate::ir::NetArcKind::Reset
            | crate::ir::NetArcKind::BroadcastTo(_) => {}
        }
    }
    true
}

/// Forward BFS from `ctx.graph.initial` returning the shortest witness path to the first
/// reachable state `s` present in `candidates` that satisfies `accept(s)`.
///
/// Used by `PN003`, `PN005`, and `PN044` so filtering out a single shallowest witness (e.g.,
/// a global deadlock or truncated frontier state) never hides a genuine deeper violating state.
fn find_shortest_matching_state(
    ctx: &EvalContext<'_>,
    candidates: &FixedBitSet,
    mut accept: impl FnMut(u32) -> bool,
    note: &str,
) -> Option<(u32, WitnessTrace)> {
    if ctx.num_states == 0 || candidates.count_ones(..) == 0 {
        return None;
    }
    let start = ctx.graph.initial;
    if candidates.contains(start as usize) && accept(start) {
        return Some((start, WitnessTrace::finite(Vec::new(), start, note)));
    }
    let mut visited = FixedBitSet::with_capacity(ctx.num_states);
    let mut parent: Vec<Option<(u32, TransId)>> = vec![None; ctx.num_states];
    let mut q = VecDeque::new();
    visited.insert(start as usize);
    q.push_back(start);

    while let Some(u) = q.pop_front() {
        for (v, tid) in ctx.graph.out_edges(u) {
            let vu = v as usize;
            if !visited.contains(vu) {
                visited.insert(vu);
                parent[vu] = Some((u, tid));
                if candidates.contains(vu) && accept(v) {
                    let mut steps = Vec::new();
                    let mut cur = v;
                    while let Some((p, t)) = parent[cur as usize] {
                        steps.push(TraceStep {
                            from_state: p,
                            trans: t,
                            to_state: cur,
                        });
                        if p == start {
                            break;
                        }
                        cur = p;
                    }
                    steps.reverse();
                    return Some((v, WitnessTrace::finite(steps, v, note)));
                }
                q.push_back(v);
            }
        }
    }
    None
}

fn detect_partial_deadlocks(
    ctx: &EvalContext<'_>,
    pruner: Option<&StateEquationPruner<'_>>,
) -> (Vec<CheckFinding>, usize) {
    let mut out = Vec::new();
    let mut pruned = 0;
    let mut checked: FxHashSet<(ExecUnitId, ResourceId)> = FxHashSet::default();

    // Check each `ContendWait` place: inspect ALL violating states of `contends -> EF(!contends)`
    // in shortest-path order, skipping global deadlocks and truncated escapes so a shallow
    // global deadlock or truncated state never masks a genuine partial deadlock elsewhere.
    for p in ctx.net.places() {
        let pid = PlaceId(p.id.index() as u32);
        let PlaceRoleKind::ContendWait { unit, res } = p.label.role else {
            continue;
        };
        if checked.contains(&(unit, res)) {
            continue;
        }
        if let Some(pr) = pruner
            && matches!(
                pr.check_places_ge(&[(pid, 1)]),
                PruneVerdict::VerifiedUnreachable { .. }
            )
        {
            pruned += 1;
            continue;
        }
        checked.insert((unit, res));
        let inner = CtlFormula::Implies(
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
        );
        let res_ctl = check_ctl(ctx, &inner, &[]);
        let mut bad = res_ctl.sat_states;
        bad.toggle_range(..);
        if bad.count_ones(..) == 0 {
            continue;
        }
        let wait_places: Vec<crate::ir::PlaceId> = ctx
            .net
            .places()
            .iter()
            .filter(|cand| {
                matches!(cand.label.role, PlaceRoleKind::ContendWait { unit: u, res: r } if u == unit && r == res)
            })
            .map(|cand| PlaceId(cand.id.index() as u32))
            .collect();
        let Some((fail_s, witness)) = find_shortest_matching_state(
            ctx,
            &bad,
            |s| {
                !ctx.graph.deadlock_states.contains(&s)
                    && !can_truncation_hide_escape(ctx, s, &wait_places)
            },
            "AG(phi) violated",
        ) else {
            continue;
        };
        let anchor = ctx
            .net
            .places()
            .iter()
            .find(|cand| {
                matches!(cand.label.role, PlaceRoleKind::ContendWait { unit: u, res: r } if u == unit && r == res)
                    && ctx.graph.states[fail_s as usize]
                        .tokens(&ctx.graph.layout, PlaceId(cand.id.index() as u32))
                        > 0
            })
            .map(|cand| cand.label.anchor)
            .unwrap_or(p.label.anchor);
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
            trace: Some(witness),
        });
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

    for p in ctx.net.places() {
        let pid = PlaceId(p.id.index() as u32);
        let PlaceRoleKind::ParkWait { unit, res } = p.label.role else {
            continue;
        };
        if matches!(
            ctx.db.resources().get(res.0 as usize).map(|r| &r.kind),
            Some(crate::ir::ResourceKind::Barrier { .. })
        ) {
            continue;
        }
        if checked.contains(&(unit, res)) {
            continue;
        }
        if let Some(pr) = pruner
            && matches!(
                pr.check_places_ge(&[(pid, 1)]),
                PruneVerdict::VerifiedUnreachable { .. }
            )
        {
            pruned += 1;
            continue;
        }
        checked.insert((unit, res));

        // Check ALL violating states of `waiting(unit, res) -> EF(!waiting(unit, res))`
        // so a shallow truncated state never masks a genuine untruncated lost wakeup.
        let wait_atom = CtlFormula::Atom(AtomPred::Waiting {
            unit: UnitRef::Id(unit.0),
            res: ResRef::Id(res.0),
        });
        let inner = CtlFormula::Implies(
            Box::new(wait_atom.clone()),
            Box::new(CtlFormula::EF(Box::new(CtlFormula::Not(Box::new(wait_atom))))),
        );
        let r = check_ctl(ctx, &inner, &[]);
        let mut bad = r.sat_states;
        bad.toggle_range(..);
        if bad.count_ones(..) == 0 {
            continue;
        }
        let wait_places: Vec<crate::ir::PlaceId> = ctx
            .net
            .places()
            .iter()
            .filter(|cand| {
                matches!(cand.label.role, PlaceRoleKind::ParkWait { unit: u, res: r } if u == unit && r == res)
            })
            .map(|cand| PlaceId(cand.id.index() as u32))
            .collect();
        let Some((fail_s, witness)) = find_shortest_matching_state(
            ctx,
            &bad,
            |s| !can_truncation_hide_escape(ctx, s, &wait_places),
            "AG(phi) violated",
        ) else {
            continue;
        };
        let anchor = ctx
            .net
            .places()
            .iter()
            .find(|cand| {
                matches!(cand.label.role, PlaceRoleKind::ParkWait { unit: u, res: r } if u == unit && r == res)
                    && ctx.graph.states[fail_s as usize]
                        .tokens(&ctx.graph.layout, PlaceId(cand.id.index() as u32))
                        > 0
            })
            .map(|cand| cand.label.anchor)
            .unwrap_or(p.label.anchor);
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
            blocked_units: collect_blocked_snapshot(ctx, fail_s),
            trace: Some(witness),
        });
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

    for p in ctx.net.places() {
        let pid = PlaceId(p.id.index() as u32);
        let PlaceRoleKind::ContendWait { unit, res } = p.label.role else {
            continue;
        };
        if checked.contains(&(unit, res)) {
            continue;
        }
        if let Some(pr) = pruner
            && matches!(
                pr.check_places_ge(&[(pid, 1)]),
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
                .places()
                .iter()
                .find(|cand| {
                    matches!(cand.label.role, PlaceRoleKind::ContendWait { unit: u, res: r } if u == unit && r == res)
                        && ctx.graph.states[fail_s as usize]
                            .tokens(&ctx.graph.layout, PlaceId(cand.id.index() as u32))
                            > 0
                })
                .map(|cand| cand.label.anchor)
                .unwrap_or(p.label.anchor);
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
        AnchoredSpan(ExecUnitId, ResourceId, crate::ir::FileId, u32, u32, u32, u32),
        Unanchored(ExecUnitId, ResourceId, TransId),
    }

    let mut out = Vec::new();
    let mut seen: FxHashSet<AsyncAwaitKey> = FxHashSet::default();
    for ev in &ctx.sync_lock_await_events {
        let anchor = ctx.net.trans_anchor(ev.trans);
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
        let mut steps: Vec<crate::check::ast::TraceStep> = raw
            .into_iter()
            .map(|(f, t, to)| crate::check::ast::TraceStep {
                from_state: f,
                trans: t,
                to_state: to,
            })
            .collect();
        steps.push(crate::check::ast::TraceStep {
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
        let mut steps: Vec<crate::check::ast::TraceStep> = raw
            .into_iter()
            .map(|(f, t, to)| crate::check::ast::TraceStep {
                from_state: f,
                trans: t,
                to_state: to,
            })
            .collect();
        steps.push(crate::check::ast::TraceStep {
            from_state: ev.state,
            trans: ev.trans,
            to_state: ev.target_state,
        });
        let uname = unit_label(ctx.db, ev.cancelled_unit);
        let win_anchor = ctx.net.trans_anchor(ev.trans);
        let eff_anchor = ctx.net.place_anchor(ev.effect_place);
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
        let mut steps: Vec<crate::check::ast::TraceStep> = raw
            .into_iter()
            .map(|(f, t, to)| crate::check::ast::TraceStep {
                from_state: f,
                trans: t,
                to_state: to,
            })
            .collect();
        steps.push(crate::check::ast::TraceStep {
            from_state: ev.state,
            trans: ev.trans,
            to_state: ev.target_state,
        });
        let uname = unit_label(ctx.db, ev.unit);
        let api_name = ctx.db.resolve(ev.api_name).to_string();
        let anchor = ctx.net.trans_anchor(ev.trans);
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

    let mut live_senders_place: FxHashMap<ResourceId, crate::ir::PlaceId> = FxHashMap::default();
    let mut items_ready_place: FxHashMap<ResourceId, crate::ir::PlaceId> = FxHashMap::default();
    let mut closed_flag_place: FxHashMap<ResourceId, crate::ir::PlaceId> = FxHashMap::default();
    for p in ctx.net.places() {
        let pid = PlaceId(p.id.index() as u32);
        match p.label.role {
            PlaceRoleKind::ChannelLiveSenders(res) => {
                live_senders_place.insert(res, pid);
            }
            PlaceRoleKind::ChannelClosed(res) => {
                closed_flag_place.insert(res, pid);
            }
            PlaceRoleKind::ResourcePool(res) => {
                if let Some(r) = ctx.db.resource(res)
                    && matches!(
                        r.kind,
                        crate::ir::ResourceKind::ChannelBounded { .. }
                            | crate::ir::ResourceKind::ChannelUnbounded
                            | crate::ir::ResourceKind::Oneshot
                    )
                {
                    items_ready_place.insert(res, pid);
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
                if let SemanticAction::ChannelSend { unit, res } = ctx.net.trans_action(tid)
                    && let Some(&cf_p) = closed_flag_place.get(res)
                    && toks.get(cf_p.index()).copied().unwrap_or(0) > 0
                    && seen_closed.insert((*unit, *res))
                {
                    let mut raw = ctx.graph.shortest_trace_to(su);
                    raw.push((su, tid, d));
                    let steps: Vec<crate::check::ast::TraceStep> = raw
                        .into_iter()
                        .map(|(f, t, to)| crate::check::ast::TraceStep {
                            from_state: f,
                            trans: t,
                            to_state: to,
                        })
                        .collect();
                    let uname = unit_label(ctx.db, *unit);
                    let rname = res_label(ctx.db, *res);
                    let anchor = ctx.net.trans_anchor(tid);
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
            for p in ctx.net.places() {
                let pid = PlaceId(p.id.index() as u32);
                if let PlaceRoleKind::ContendWait { unit, res } = p.label.role
                    && toks.get(pid.index()).copied().unwrap_or(0) > 0
                    && let Some(&cf_p) = closed_flag_place.get(&res)
                    && toks.get(cf_p.index()).copied().unwrap_or(0) > 0
                    && seen_closed.insert((unit, res))
                {
                    let raw = ctx.graph.shortest_trace_to(s);
                    let steps: Vec<crate::check::ast::TraceStep> = raw
                        .into_iter()
                        .map(|(f, t, to)| crate::check::ast::TraceStep {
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
                        spans: if p.label.anchor.is_valid() {
                            vec![SpanLabel {
                                anchor: p.label.anchor,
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
            for p in ctx.net.places() {
                let pid = PlaceId(p.id.index() as u32);
                if let PlaceRoleKind::ParkWait { unit, res } = p.label.role
                    && toks.get(pid.index()).copied().unwrap_or(0) > 0
                    && let Some(&ls_p) = live_senders_place.get(&res)
                    && toks.get(ls_p.index()).copied().unwrap_or(0) > 0
                    && items_ready_place
                        .get(&res)
                        .is_none_or(|&ip| toks.get(ip.index()).copied().unwrap_or(0) == 0)
                    && seen_hang.insert((unit, res))
                {
                    let raw = ctx.graph.shortest_trace_to(s);
                    let steps: Vec<crate::check::ast::TraceStep> = raw
                        .into_iter()
                        .map(|(f, t, to)| crate::check::ast::TraceStep {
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
                        spans: if p.label.anchor.is_valid() {
                            vec![SpanLabel {
                                anchor: p.label.anchor,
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
        // `deadlock_states` empty, inspecting ALL violating states of
        // `waiting(u, res) -> EF(!waiting(u, res))` so a shallow non-qualifying or truncated
        // state never hides a genuine shutdown hang elsewhere.
        for p in ctx.net.places() {
            let PlaceRoleKind::ParkWait { unit, res } = p.label.role else {
                continue;
            };
            if seen_hang.contains(&(unit, res)) || !live_senders_place.contains_key(&res) {
                continue;
            }
            let wait_atom = CtlFormula::Atom(AtomPred::Waiting {
                unit: UnitRef::Id(unit.0),
                res: ResRef::Id(res.0),
            });
            let inner = CtlFormula::Implies(
                Box::new(wait_atom.clone()),
                Box::new(CtlFormula::EF(Box::new(CtlFormula::Not(Box::new(wait_atom))))),
            );
            let r = check_ctl(ctx, &inner, &[]);
            let mut bad = r.sat_states;
            bad.toggle_range(..);
            if bad.count_ones(..) == 0 {
                continue;
            }
            let wait_places: Vec<crate::ir::PlaceId> = ctx
                .net
                .places()
                .iter()
                .filter(|cand| {
                    matches!(cand.label.role, PlaceRoleKind::ParkWait { unit: u, res: r } if u == unit && r == res)
                })
                .map(|cand| PlaceId(cand.id.index() as u32))
                .collect();
            let ls_p = live_senders_place[&res];
            let items_p = items_ready_place.get(&res).copied();
            let Some((fail_s, witness)) = find_shortest_matching_state(
                ctx,
                &bad,
                |s| {
                    let toks = ctx.graph.state_tokens(s);
                    let live = toks.get(ls_p.index()).copied().unwrap_or(0) > 0;
                    let items_empty = items_p
                        .is_none_or(|ip| toks.get(ip.index()).copied().unwrap_or(0) == 0);
                    live && items_empty && !can_truncation_hide_escape(ctx, s, &wait_places)
                },
                "AG(phi) violated",
            ) else {
                continue;
            };
            if seen_hang.insert((unit, res)) {
                let anchor = ctx
                    .net
                    .places()
                    .iter()
                    .find(|cand| {
                        matches!(cand.label.role, PlaceRoleKind::ParkWait { unit: u, res: r } if u == unit && r == res)
                            && ctx.graph.states[fail_s as usize]
                                .tokens(&ctx.graph.layout, PlaceId(cand.id.index() as u32))
                                > 0
                    })
                    .map(|cand| cand.label.anchor)
                    .unwrap_or(p.label.anchor);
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
                    spans: if anchor.is_valid() {
                        vec![SpanLabel {
                            anchor,
                            label: format!("{uname} parked awaiting `{rname}` while `Sender` ref-count > 0"),
                            primary: true,
                        }]
                    } else {
                        Vec::new()
                    },
                    blocked_units: collect_blocked_snapshot(ctx, fail_s),
                    trace: Some(witness),
                });
            }
        }
    }
    out
}

fn detect_order_violations(ctx: &EvalContext<'_>) -> Vec<CheckFinding> {
    let mut out = Vec::new();
    let mut unlock_before_lock_pairs: FxHashSet<(ExecUnitId, ResourceId)> = FxHashSet::default();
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
            .transitions()
            .iter()
            .filter_map(|t| match t.label.action {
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
                unlock_before_lock_pairs.insert((unit, r.id));
                let anchor = trace
                    .steps
                    .last()
                    .map(|s| ctx.net.trans_anchor(s.trans))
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

    // Order Rule 2 (PN031 OverRelease / Double-Unlock): catches `lock -> unlock -> unlock`
    // where `O(lock)` already held after the first acquire, yet `unit` releases `res` while
    // holding zero guards on `res` along an exact `(state, held_locks)` execution path.
    let mut seen_over_release: FxHashSet<(ExecUnitId, ResourceId)> = FxHashSet::default();
    for ev in &ctx.over_release_events {
        if unlock_before_lock_pairs.contains(&(ev.unit, ev.res))
            || !seen_over_release.insert((ev.unit, ev.res))
        {
            continue;
        }
        let mut raw = ev.witness_prefix.clone();
        raw.push((ev.state, ev.trans, ev.target_state));
        let trace = WitnessTrace::from_path(
            &raw,
            format!("Over-release / double-unlock at S{}", ev.state),
        );
        let rname = res_label(ctx.db, ev.res);
        let uname = unit_label(ctx.db, ev.unit);
        let anchor = ctx.net.trans_anchor(ev.trans);
        out.push(CheckFinding {
            kind: FindingKind::OverRelease {
                unit: ev.unit,
                res: ev.res,
            },
            severity: Severity::Error,
            title: format!("Double-unlock / over-release of `{rname}` by {uname}"),
            summary: format!(
                "{uname} releases lock `{rname}` at S{} while holding 0 guards on `{rname}` (double-unlock / unbalanced release).",
                ev.state
            ),
            hint: "Avoid manual `unsafe` unlocks or duplicate guard drops; rely on RAII lock guards.".to_string(),
            spans: if anchor.is_valid() {
                vec![SpanLabel {
                    anchor,
                    label: format!("duplicate release of `{rname}` by {uname}"),
                    primary: true,
                }]
            } else {
                Vec::new()
            },
            blocked_units: Vec::new(),
            trace: Some(trace),
        });
    }

    out
}

/// Counts cross-unit conflicting `SharedMem` transition pairs whose input control places are
/// algebraically proven mutually exclusive by P-semiflows or the relaxed LP state equation.
fn count_algebraic_race_free_pairs(
    net: &CompiledNet,
    semiflows: &[PSemiflow],
    pruner: Option<&StateEquationPruner<'_>>,
) -> usize {
    let lp_pruner = (net.num_places() <= 256).then_some(pruner).flatten();
    if semiflows.is_empty() && lp_pruner.is_none() {
        return 0;
    }
    let mut shm_trans: Vec<(TransId, ExecUnitId, PlaceId, ResourceId, bool)> = Vec::new();
    for t in net.transitions() {
        let tid = TransId(t.id.index() as u32);
        if let SemanticAction::SharedMem(ref events) = t.label.action {
            let Some(unit) = t.label.unit else {
                continue;
            };
            let Some(in_ctrl) = net.arcs_of_trans(tid).find_map(|a| {
                matches!(a.kind, NetArcKind::Input(w) if w >= 1).then_some(a.place)
            }) else {
                continue;
            };
            for ev in events {
                shm_trans.push((tid, unit, in_ctrl, ev.res, ev.is_write));
            }
        }
    }
    let mut pair_cache: FxHashMap<(PlaceId, PlaceId), bool> = FxHashMap::default();
    let mut proven = 0usize;
    for i in 0..shm_trans.len() {
        let (_, u1, p1, r1, w1) = shm_trans[i];
        for &(_, u2, p2, r2, w2) in &shm_trans[(i + 1)..] {
            if u1 != u2 && r1 == r2 && (w1 || w2) {
                let key = if p1.index() <= p2.index() {
                    (p1, p2)
                } else {
                    (p2, p1)
                };
                let ok = *pair_cache
                    .entry(key)
                    .or_insert_with(|| prove_pair_unreachable(semiflows, lp_pruner, p1, p2));
                if ok {
                    proven += 1;
                }
            }
        }
    }
    proven
}

/// `PN007`: Formal BSCC livelock / non-progress cycle detection.
///
/// Inspects every nontrivial Bottom SCC (BSCC) of `CsrStateGraph` that contains no
/// `all_finished` state and no `truncated_states` frontier. Flags a livelock whenever
/// at least one active unit in the BSCC has a structurally reachable `FuncEnd(u)` (i.e.
/// it is not an intentional infinite daemon loop without exit) yet is trapped forever
/// inside the BSCC.
fn detect_livelocks(
    ctx: &EvalContext<'_>,
    scc: &SccSummary,
    deadlock_mode_active: bool,
) -> Vec<CheckFinding> {
    let mut out = Vec::new();
    let net = ctx.net;

    // Precompute which ExecUnits have a structurally connected FuncEnd (incoming Output arc).
    let mut unit_has_exit: FxHashSet<ExecUnitId> = FxHashSet::default();
    for p in net.places() {
        let pid = PlaceId(p.id.index() as u32);
        if let PlaceRoleKind::FuncEnd(u) = p.label.role
            && net
                .arcs_of_place(pid)
                .any(|a| matches!(a.kind, NetArcKind::Output(_)))
        {
            unit_has_exit.insert(u);
        }
    }

    let contend_places: Vec<PlaceId> = net
        .places()
        .iter()
        .filter(|p| matches!(p.label.role, PlaceRoleKind::ContendWait { .. }))
        .map(|p| PlaceId(p.id.index() as u32))
        .collect();

    let mut buf = vec![0u16; net.num_places()];
    let mut reported_unit_sets: FxHashSet<Vec<ExecUnitId>> = FxHashSet::default();

    for &ci in &scc.nontrivial_bsccs {
        let comp = &scc.sccs[ci];
        if comp
            .iter()
            .any(|&s| ctx.graph.is_truncated_frontier(s) || ctx.all_finished.contains(s as usize))
        {
            continue;
        }

        // If `Deadlock` mode is active and `PN002` already catches a stuck `ContendWait`
        // cycle when `deadlock_states.is_empty()`, avoid duplicate findings for that exact BSCC.
        if deadlock_mode_active && ctx.graph.deadlock_states.is_empty() && !contend_places.is_empty()
        {
            let stuck_contend = contend_places.iter().any(|&cp| {
                comp.iter()
                    .all(|&s| ctx.graph.states[s as usize].tokens(&ctx.graph.layout, cp) > 0)
            });
            if stuck_contend {
                continue;
            }
        }

        // Identify all execution units active anywhere inside this BSCC (union over all states
        // in `comp`, not just the single `entry` state where a cyclic unit may transiently be at `FuncEnd`).
        let entry = *comp
            .iter()
            .min_by_key(|&&s| ctx.graph.shortest_trace_to(s).len())
            .unwrap();
        let mut active_set: FxHashSet<ExecUnitId> = FxHashSet::default();
        for &s in comp {
            ctx.graph.states[s as usize].unpack_into(&ctx.graph.layout, &mut buf);
            for u in ctx.db.exec_units() {
                if !active_set.contains(&u.id)
                    && ctx
                        .unit_active_places(u.id)
                        .iter()
                        .any(|&p| buf[p.index()] > 0)
                {
                    active_set.insert(u.id);
                }
            }
        }
        let mut active_units: Vec<ExecUnitId> = active_set.into_iter().collect();
        active_units.sort_unstable();
        if active_units.is_empty() {
            continue;
        }
        // Only flag if at least one active unit has a normal termination exit in its CFG.
        if !active_units.iter().any(|u| unit_has_exit.contains(u)) {
            continue;
        }
        if !reported_unit_sets.insert(active_units.clone()) {
            continue;
        }

        // Build lasso witness: BFS prefix `0 -> entry` + shortest non-empty cycle inside BSCC.
        let stem_raw = ctx.graph.shortest_trace_to(entry);
        let cycle_raw = find_cycle_in_bscc(ctx.graph, comp, entry);
        let mut steps: Vec<TraceStep> = stem_raw
            .into_iter()
            .map(|(from_state, trans, to_state)| TraceStep {
                from_state,
                trans,
                to_state,
            })
            .collect();
        let stem_len = steps.len();
        steps.extend(
            cycle_raw
                .into_iter()
                .map(|(from_state, trans, to_state)| TraceStep {
                    from_state,
                    trans,
                    to_state,
                }),
        );
        let trace = WitnessTrace {
            kind: TraceKind::Lasso { stem_len },
            steps,
            terminal_state: entry,
            note: format!(
                "Non-progress Bottom SCC of {} state(s) with no path to completion",
                comp.len()
            ),
        };

        let unit_names: Vec<String> = active_units
            .iter()
            .map(|&u| unit_label(ctx.db, u))
            .collect();
        let spans: Vec<SpanLabel> = trace
            .steps
            .iter()
            .skip(stem_len)
            .map(|st| ctx.net.trans_anchor(st.trans))
            .filter(|a| a.is_valid())
            .take(2)
            .enumerate()
            .map(|(i, anchor)| SpanLabel {
                anchor,
                label: "transition inside non-progress livelock cycle".to_string(),
                primary: i == 0,
            })
            .collect();

        out.push(CheckFinding {
            kind: FindingKind::Livelock {
                active_units,
                bscc_size: comp.len(),
            },
            severity: Severity::Error,
            title: format!(
                "Livelock / non-progress cycle trapping {} ({} state BSCC)",
                unit_names.join(", "),
                comp.len()
            ),
            summary: format!(
                "Execution enters a terminal Bottom SCC of {} state(s) where {} remain active forever and can never reach completion.",
                comp.len(),
                unit_names.join(", ")
            ),
            hint: "Ensure spin/retry loops have a guaranteed progress exit condition and cannot trap waiting/joining units indefinitely.".to_string(),
            spans,
            blocked_units: Vec::new(),
            trace: Some(trace),
        });
    }
    out
}

fn find_cycle_in_bscc(
    graph: &CsrStateGraph,
    comp: &[u32],
    entry: u32,
) -> Vec<(u32, TransId, u32)> {
    let comp_set: FxHashSet<u32> = comp.iter().copied().collect();
    // Self-loop fast path
    if let Some((_, tid)) = graph.out_edges(entry).find(|&(d, _)| d == entry) {
        return vec![(entry, tid, entry)];
    }
    let mut parent: FxHashMap<u32, (u32, TransId)> = FxHashMap::default();
    let mut q = VecDeque::new();
    for (d, tid) in graph.out_edges(entry) {
        if comp_set.contains(&d) && !parent.contains_key(&d) {
            parent.insert(d, (entry, tid));
            q.push_back(d);
        }
    }
    while let Some(cur) = q.pop_front() {
        for (d, tid) in graph.out_edges(cur) {
            if d == entry {
                let mut cycle = vec![(cur, tid, entry)];
                let mut back = cur;
                while back != entry {
                    let Some(&(p, pt)) = parent.get(&back) else {
                        break;
                    };
                    cycle.push((p, pt, back));
                    back = p;
                }
                cycle.reverse();
                return cycle;
            }
            if comp_set.contains(&d) && !parent.contains_key(&d) {
                parent.insert(d, (cur, tid));
                q.push_back(d);
            }
        }
    }
    Vec::new()
}

/// `PN008`: Workflow-net Proper Termination & Resource Conservation check.
///
/// At every clean normal-termination marking (`blocked_states \ deadlock_states`,
/// `all_finished == true`), every conservative lock or semaphore
/// `ResourcePool(r)` must have restored its initial token count (`M[p] == M_0[p]`) and
/// no `HeldGuard` place may remain marked.
fn detect_resource_leaks(ctx: &EvalContext<'_>) -> Vec<CheckFinding> {
    let mut out = Vec::new();
    let net = ctx.net;
    let mut buf = vec![0u16; net.num_places()];
    let mut reported_res: FxHashSet<ResourceId> = FxHashSet::default();

    for &s in &ctx.graph.blocked_states {
        if ctx.deadlocked.contains(s as usize)
            || ctx.graph.is_truncated_frontier(s)
            || !ctx.all_finished.contains(s as usize)
        {
            continue;
        }
        ctx.graph.states[s as usize].unpack_into(&ctx.graph.layout, &mut buf);

        for p in net.places() {
            let pid = PlaceId(p.id.index() as u32);
            let init = net.place_initial(pid);
            if let PlaceRoleKind::ResourcePool(rid) = p.label.role
                && let Some(rdecl) = ctx.db.resource(rid)
                && (rdecl.kind.is_lock() || matches!(rdecl.kind, ResourceKind::Semaphore { .. }))
                && !rdecl.is_summary_resource
                && buf[pid.index()] != init
                && reported_res.insert(rid)
            {
                let actual = buf[pid.index()];
                let raw = ctx.graph.shortest_trace_to(s);
                let is_surplus = actual > init;
                let trace = WitnessTrace::from_path(
                    &raw,
                    if is_surplus {
                        format!(
                            "Clean termination at S{} with {} excess token(s) on `{}`",
                            s,
                            actual - init,
                            rdecl.display_name
                        )
                    } else {
                        format!(
                            "Clean termination at S{} with {} token(s) missing from `{}`",
                            s,
                            init - actual,
                            rdecl.display_name
                        )
                    },
                );
                let anchor = if rdecl.decl_anchor.is_valid() {
                    rdecl.decl_anchor
                } else {
                    p.label.anchor
                };
                let (title, summary, hint, label) = if is_surplus {
                    (
                        format!(
                            "Resource surplus / over-release on `{}` ({} -> {} tokens at normal termination)",
                            rdecl.display_name, init, actual
                        ),
                        format!(
                            "All execution units terminate at S{}, yet `{}` ({}) holds {}/{} resource token(s) (excess tokens violating P/T proper-termination resource conservation).",
                            s,
                            rdecl.display_name,
                            rdecl.kind.short_label(),
                            actual,
                            init
                        ),
                        "Check for duplicate unlocks or unmatched `Semaphore::add_permits` calls along normal return paths.".to_string(),
                        format!("resource `{}` ends with excess tokens at termination", rdecl.display_name),
                    )
                } else {
                    (
                        format!(
                            "Resource leak on `{}` ({} -> {} tokens at normal termination)",
                            rdecl.display_name, init, actual
                        ),
                        format!(
                            "All execution units terminate at S{}, yet `{}` ({}) retains only {}/{} resource token(s) (violating P/T proper-termination resource conservation).",
                            s,
                            rdecl.display_name,
                            rdecl.kind.short_label(),
                            actual,
                            init
                        ),
                        "Ensure every acquired lock guard or semaphore permit is dropped along all normal return paths (avoid `mem::forget`).".to_string(),
                        format!("resource `{}` leaked before termination", rdecl.display_name),
                    )
                };
                out.push(CheckFinding {
                    kind: FindingKind::ResourceLeak {
                        res: rid,
                        expected_tokens: init,
                        actual_tokens: actual,
                    },
                    severity: Severity::Error,
                    title,
                    summary,
                    hint,
                    spans: if anchor.is_valid() {
                        vec![SpanLabel {
                            anchor,
                            label,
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

        // Also detect leaked `HeldGuard` tracker tokens remaining marked at clean termination.
        for p in net.places() {
            let pid = PlaceId(p.id.index() as u32);
            if let PlaceRoleKind::HeldGuard { unit, res: rid } = p.label.role
                && buf[pid.index()] > 0
                && !ctx.db.is_summary_resource(rid)
                && reported_res.insert(rid)
            {
                let actual = buf[pid.index()];
                let raw = ctx.graph.shortest_trace_to(s);
                let uname = unit_label(ctx.db, unit);
                let rname = res_label(ctx.db, rid);
                let trace = WitnessTrace::from_path(
                    &raw,
                    format!(
                        "Clean termination at S{s} with leaked HeldGuard ({actual}) for {uname} on `{rname}`"
                    ),
                );
                let anchor = if p.label.anchor.is_valid() {
                    p.label.anchor
                } else {
                    ctx.db
                        .resource(rid)
                        .map_or(SourceAnchorId::NONE, |r| r.decl_anchor)
                };
                out.push(CheckFinding {
                    kind: FindingKind::ResourceLeak {
                        res: rid,
                        expected_tokens: 0,
                        actual_tokens: actual,
                    },
                    severity: Severity::Error,
                    title: format!(
                        "Leaked lock/permit guard on `{rname}` in {uname} at normal termination"
                    ),
                    summary: format!(
                        "All execution units terminate at S{s}, yet guard tracker `{}` for {uname} on `{rname}` still holds {actual} token(s).",
                        p.name
                    ),
                    hint: "Ensure every acquired lock guard or semaphore permit is dropped before returning or terminating.".to_string(),
                    spans: if anchor.is_valid() {
                        vec![SpanLabel {
                            anchor,
                            label: format!("guard on `{rname}` still marked at termination"),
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

/// `PN009`: Orphaned / detached background task on `main` exit.
///
/// Detects reachable markings where `entry_end` (`FuncEnd(main)`) is marked while another
/// non-scoped execution unit remains active (never joined before `main` returns). Replays
/// exact lock ownership along each witness path (`EvalContext::held_locks_along_path`)
/// rather than relying on path-merged `ctx.held_locks[s]`.
fn detect_orphaned_tasks(ctx: &EvalContext<'_>) -> Vec<CheckFinding> {
    let Some(main_end) = ctx.net.entry_end else {
        return Vec::new();
    };
    let main_unit = ctx.net.place_role(main_end).exec_unit();
    let mut out = Vec::new();
    let mut buf = vec![0u16; ctx.net.num_places()];
    // Track best witness per orphaned unit: `(state, exact_holding, exact_raw_path)`,
    // preferring a witness where the orphaned unit holds locks, then shortest path.
    let mut best_by_unit: FxHashMap<ExecUnitId, (u32, Vec<ResourceId>, Vec<(u32, TransId, u32)>)> =
        FxHashMap::default();

    for s in 0..ctx.num_states {
        let su = s as u32;
        if ctx.graph.states[s].tokens(&ctx.graph.layout, main_end) == 0 {
            continue;
        }
        ctx.graph.states[s].unpack_into(&ctx.graph.layout, &mut buf);
        let mut active_orphans: Vec<ExecUnitId> = Vec::new();
        for u in ctx.db.exec_units() {
            if Some(u.id) == main_unit
                || matches!(u.kind, ExecUnitKind::ScopedThread | ExecUnitKind::RayonTask)
            {
                continue;
            }
            if ctx
                .unit_active_places(u.id)
                .iter()
                .any(|&p| buf[p.index()] > 0)
            {
                active_orphans.push(u.id);
            }
        }
        if active_orphans.is_empty() {
            continue;
        }
        let raw = ctx.graph.shortest_trace_to(su);
        let exact_held = ctx.held_locks_along_path(&raw);
        for uid in active_orphans {
            let holding: Vec<ResourceId> = exact_held
                .iter()
                .filter(|e| e.unit == uid && e.count > 0)
                .map(|e| e.res)
                .collect();
            let replace = match best_by_unit.get(&uid) {
                None => true,
                Some((_, prev_h, prev_raw)) => {
                    (prev_h.is_empty() && !holding.is_empty())
                        || (prev_h.is_empty() == holding.is_empty() && raw.len() < prev_raw.len())
                }
            };
            if replace {
                best_by_unit.insert(uid, (su, holding, raw.clone()));
            }
        }
    }

    let mut units: Vec<(ExecUnitId, u32, Vec<ResourceId>, Vec<(u32, TransId, u32)>)> = best_by_unit
        .into_iter()
        .map(|(u, (s, h, raw))| (u, s, h, raw))
        .collect();
    units.sort_unstable_by_key(|&(u, _, _, _)| u);

    for (unit, state, holding, raw) in units {
        let trace = WitnessTrace::from_path(
            &raw,
            format!("Main exits at S{} while {} is still active", state, unit_label(ctx.db, unit)),
        );
        let uname = unit_label(ctx.db, unit);
        let severity = if holding.is_empty() {
            Severity::Warning
        } else {
            Severity::Error
        };
        let hold_desc = if holding.is_empty() {
            String::new()
        } else {
            let names: Vec<String> = holding.iter().map(|&r| res_label(ctx.db, r)).collect();
            format!(" while still holding [{}]", names.join(", "))
        };
        let anchor = ctx
            .db
            .exec_unit(unit)
            .map_or(SourceAnchorId::NONE, |d| d.spawn_anchor);
        out.push(CheckFinding {
            kind: FindingKind::OrphanedTask { unit, holding },
            severity,
            title: format!("Orphaned background unit {uname} still active on `main` exit"),
            summary: format!(
                "The entry unit reaches completion at S{state} while {uname} is still active{hold_desc}; process/runtime shutdown will abruptly terminate it."
            ),
            hint: "Join spawned threads (`JoinHandle::join`) or await spawned async tasks before returning from `main`.".to_string(),
            spans: if anchor.is_valid() {
                vec![SpanLabel {
                    anchor,
                    label: format!("{uname} spawned here is not joined before `main` exits"),
                    primary: true,
                }]
            } else {
                Vec::new()
            },
            blocked_units: Vec::new(),
            trace: Some(trace),
        });
    }
    out
}

/// `PN011`: Capacity-overflow / contact detection (over-release, unbounded backlog, FuncStart(1) contact).
fn detect_capacity_overflows(
    ctx: &EvalContext<'_>,
    pumps: &[TokenPump],
) -> Vec<CheckFinding> {
    let mut out = Vec::new();
    let pump_places: FxHashSet<PlaceId> = pumps.iter().map(|p| p.place).collect();
    let mut seen_places: FxHashSet<PlaceId> = FxHashSet::default();

    for ev in &ctx.graph.capacity_overflows {
        if !seen_places.insert(ev.place) {
            continue;
        }
        let place = &ctx.net.places()[ev.place.index()];
        let (kind_tag, res_opt, severity, title, summary, hint) = match place.label.role {
            PlaceRoleKind::ResourcePool(rid) => {
                let Some(rdecl) = ctx.db.resource(rid) else {
                    continue;
                };
                if rdecl.kind.is_lock() || matches!(rdecl.kind, ResourceKind::Semaphore { .. }) {
                    (
                        "over_release_capacity".to_string(),
                        Some(rid),
                        Severity::Error,
                        format!(
                            "Capacity overflow (over-release) on `{}` (cap={})",
                            rdecl.display_name, ev.capacity
                        ),
                        format!(
                            "Firing `{}` at S{} produces {} + {} > {} tokens into `{}` (violating resource pool conservation).",
                            ctx.net.trans_name(ev.trans),
                            ev.state,
                            ev.pre_tokens,
                            ev.added,
                            ev.capacity,
                            rdecl.display_name
                        ),
                        "Check for duplicate unlock / excess `Semaphore::add_permits` calls."
                            .to_string(),
                    )
                } else if matches!(rdecl.kind, ResourceKind::ChannelUnbounded) {
                    let pump_note = if pump_places.contains(&ev.place) {
                        " (confirmed by structural token-pump LP: Cx >= 0, (Cx)_p >= 1)"
                    } else {
                        ""
                    };
                    (
                        "unbounded_backlog".to_string(),
                        Some(rid),
                        Severity::Warning,
                        format!(
                            "Unbounded channel backlog overflow on `{}` (reached cap={})",
                            rdecl.display_name, ev.capacity
                        ),
                        format!(
                            "Producer firing `{}` at S{} exceeds the modeled channel bound ({} + {} > {}) on `{}`{pump_note}.",
                            ctx.net.trans_name(ev.trans),
                            ev.state,
                            ev.pre_tokens,
                            ev.added,
                            ev.capacity,
                            rdecl.display_name
                        ),
                        "Switch to a bounded channel with backpressure or ensure consumers keep pace with producers.".to_string(),
                    )
                } else {
                    // TokioNotify permit & Condvar signal/woke_all saturate intentionally by design.
                    continue;
                }
            }
            PlaceRoleKind::ChannelLiveSenders(rid) => {
                let rname = res_label(ctx.db, rid);
                (
                    "unbounded_sender_clones".to_string(),
                    Some(rid),
                    Severity::Warning,
                    format!("Channel live-sender count overflow on `{rname}` (cap={})", ev.capacity),
                    format!(
                        "Repeated `Sender::clone` at S{} overflows `ChannelLiveSenders` ({} + {} > {}) on `{rname}`.",
                        ev.state, ev.pre_tokens, ev.added, ev.capacity
                    ),
                    "Ensure cloned `Sender` handles are dropped and not leaked inside loops.".to_string(),
                )
            }
            PlaceRoleKind::FuncStart(u) => {
                let uname = unit_label(ctx.db, u);
                (
                    "reentrant_func_start_contact".to_string(),
                    None,
                    Severity::Warning,
                    format!("Concurrent re-entry contact on 1-safe `FuncStart` of {uname}"),
                    format!(
                        "Firing `{}` at S{} puts a second token onto 1-safe `FuncStart` `{}` (modeling boundary: static MIR-faithful net uses 1 token per function).",
                        ctx.net.trans_name(ev.trans), ev.state, place.name
                    ),
                    "Concurrent multi-instance invocations share one static MIR subnet; verify whether re-entrant calls to this function can race or contend.".to_string(),
                )
            }
            // Intentionally saturating or control-auxiliary places are excluded.
            _ => continue,
        };

        let mut raw = ctx.graph.shortest_trace_to(ev.state);
        if let Some((dst, _)) = ctx
            .graph
            .out_edges(ev.state)
            .find(|&(_, t)| t == ev.trans)
        {
            raw.push((ev.state, ev.trans, dst));
        }
        let trace = WitnessTrace::from_path(&raw, format!("Capacity overflow at S{}", ev.state));
        let anchor = ctx.net.trans_anchor(ev.trans);
        out.push(CheckFinding {
            kind: FindingKind::CapacityOverflow {
                place_name: place.name.clone(),
                res: res_opt,
                capacity: ev.capacity,
                kind: kind_tag,
            },
            severity,
            title,
            summary,
            hint,
            spans: if anchor.is_valid() {
                vec![SpanLabel {
                    anchor,
                    label: format!("capacity overflow on `{}`", place.name),
                    primary: true,
                }]
            } else {
                Vec::new()
            },
            blocked_units: Vec::new(),
            trace: Some(trace),
        });
    }
    out
}

/// `PN012`: $L_0$-dead synchronization transition detection.
///
/// Reports observable synchronization transitions belonging to reachable units that never
/// fire anywhere in a non-truncated reachability graph (or are algebraically proven
/// unfireable by `StateEquationPruner` on truncated graphs).
///
/// Defensive error/cleanup transitions (`Release { is_cleanup: true }` and `ChannelSend`
/// guarded by `Read(ChannelClosed, _)`) are excluded because healthy executions never take
/// them. Unit reachability checks marked unit places (`FuncStart`, `Control`, `ContendWait`,
/// `ParkWait`, `FuncEnd`) in addition to fired transitions so entry-blocked units are checked.
fn detect_dead_sync_transitions(
    ctx: &EvalContext<'_>,
    pruner: Option<&StateEquationPruner<'_>>,
) -> Vec<CheckFinding> {
    let mut out = Vec::new();
    let fired = ctx.graph.fired_transitions(ctx.net.num_transitions());

    let mut reachable_units: FxHashSet<ExecUnitId> = FxHashSet::default();
    for ti in fired.ones() {
        let tm = &ctx.net.transitions()[ti];
        if let Some(u) = tm.label.unit.or_else(|| tm.label.action.unit()) {
            reachable_units.insert(u);
        }
    }
    // Include units whose control/entry/wait places ever hold a token so units that block on
    // their very first synchronization transition (zero fired transitions) are still checked.
    let unit_place_entries: Vec<(PlaceId, ExecUnitId)> = ctx
        .net
        .places()
        .iter()
        .filter_map(|p| match p.label.role {
            PlaceRoleKind::FuncStart(u)
            | PlaceRoleKind::Control(u)
            | PlaceRoleKind::ContendWait { unit: u, .. }
            | PlaceRoleKind::ParkWait { unit: u, .. }
            | PlaceRoleKind::FuncEnd(u) => Some((PlaceId(p.id.index() as u32), u)),
            _ => None,
        })
        .collect();
    if !unit_place_entries.is_empty() {
        let total_known_units = ctx.db.exec_units().len();
        let mut buf = vec![0u16; ctx.graph.layout.num_places];
        for s in 0..ctx.num_states {
            if total_known_units > 0 && reachable_units.len() >= total_known_units {
                break;
            }
            ctx.graph.states[s].unpack_into(&ctx.graph.layout, &mut buf);
            for &(pid, u) in &unit_place_entries {
                if buf[pid.index()] > 0 {
                    reachable_units.insert(u);
                }
            }
        }
    }

    for t in ctx.net.transitions() {
        let tid = TransId(t.id.index() as u32);
        if fired.contains(tid.index()) {
            continue;
        }
        let is_sync_action = matches!(
            t.label.action,
            SemanticAction::AcquireEnter { .. }
                | SemanticAction::Release {
                    is_cleanup: false,
                    ..
                }
                | SemanticAction::WaitWake { .. }
                | SemanticAction::ChannelSend { .. }
                | SemanticAction::ChannelRecv { .. }
                | SemanticAction::BarrierArrive { .. }
                | SemanticAction::SelectWinCancel { .. }
        );
        if !is_sync_action {
            continue;
        }
        // Exclude defensive `*_send_closed` error-unblock transitions guarded by `Read(ChannelClosed)`.
        if matches!(t.label.action, SemanticAction::ChannelSend { .. })
            && ctx.net.arcs_of_trans(tid).any(|a| {
                matches!(a.kind, NetArcKind::Read(_))
                    && matches!(
                        ctx.net.place_role(a.place),
                        PlaceRoleKind::ChannelClosed(_)
                    )
            })
        {
            continue;
        }
        let unit = t.label.unit.or_else(|| t.label.action.unit());
        if let Some(u) = unit
            && !reachable_units.contains(&u)
        {
            continue;
        }

        let structural_proof = if ctx.graph.truncated {
            let pre: Vec<(PlaceId, u16)> = ctx
                .net
                .arcs_of_trans(tid)
                .filter_map(|a| match a.kind {
                    NetArcKind::Input(w) | NetArcKind::Read(w) => Some((a.place, w)),
                    _ => None,
                })
                .collect();
            let Some(p) = pruner else {
                continue;
            };
            if !matches!(
                p.check_places_ge(&pre),
                PruneVerdict::VerifiedUnreachable { .. }
            ) {
                continue;
            }
            true
        } else {
            false
        };

        let res = t.label.action.resource();
        let proof_desc = if structural_proof {
            "algebraically proven unfireable by the Petri-net state equation"
        } else {
            "never enabled in any reachable marking of the full state graph (L0-dead transition)"
        };
        out.push(CheckFinding {
            kind: FindingKind::DeadSyncTransition {
                trans_name: t.name.clone(),
                unit,
                res,
            },
            severity: Severity::Info,
            title: format!("Dead synchronization transition `{}` (L0-dead)", t.name),
            summary: format!("Transition `{}` is {proof_desc}.", t.name),
            hint: "Verify whether this critical section, wait wakeup, or select branch is permanently unreachable due to a deadlock or infeasible protocol state.".to_string(),
            spans: if t.label.anchor.is_valid() {
                vec![SpanLabel {
                    anchor: t.label.anchor,
                    label: format!("L0-dead synchronization transition `{}`", t.name),
                    primary: true,
                }]
            } else {
                Vec::new()
            },
            blocked_units: Vec::new(),
            trace: None,
        });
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
                            .map(|s| ctx.net.trans_anchor(s.trans))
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
            } => match try_check_ctl(ctx, formula, fairness) {
                Ok(r) => {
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
                Err(e) => {
                    vacuous_msgs.push(format!("CTL spec `{name}` skipped: {e}"));
                }
            },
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

    for p in ctx.net.places() {
        let pid = PlaceId(p.id.index() as u32);
        let tokens = ctx.graph.states[state as usize].tokens(&ctx.graph.layout, pid);
        if tokens == 0 {
            continue;
        }
        match p.label.role {
            PlaceRoleKind::ContendWait { unit, res } | PlaceRoleKind::ParkWait { unit, res } => {
                let entry = snapshots.entry(unit).or_insert_with(|| BlockedUnitSnapshot {
                    unit,
                    waiting_on: Some(res),
                    holding: Vec::new(),
                    anchor: p.label.anchor,
                });
                entry.waiting_on = Some(res);
                if p.label.anchor.is_valid() {
                    entry.anchor = p.label.anchor;
                }
            }
            PlaceRoleKind::FuncStart(unit) | PlaceRoleKind::Control(unit) => {
                snapshots.entry(unit).or_insert_with(|| BlockedUnitSnapshot {
                    unit,
                    waiting_on: None,
                    holding: Vec::new(),
                    anchor: p.label.anchor,
                });
            }
            _ => {}
        }
    }

    // Refine waiting resource by inspecting disabled transitions consuming each occupied Control place.
    for (_, snap) in &mut snapshots {
        if snap.waiting_on.is_none() {
            for t in ctx.net.transitions() {
                let tid = TransId(t.id.index() as u32);
                if t.label.unit == Some(snap.unit) && let Some(res) = t.label.action.resource() {
                    // Check if any Control place of `snap.unit` with >0 tokens feeds `t`.
                    let unit_ready = ctx.net.arcs_of_trans(tid).any(|a| {
                        matches!(a.kind, crate::ir::NetArcKind::Input(_))
                            && ctx.net.place_role(a.place).exec_unit() == Some(snap.unit)
                            && ctx.graph.states[state as usize].tokens(&ctx.graph.layout, a.place) > 0
                    });
                    if unit_ready {
                        snap.waiting_on = Some(res);
                        if t.label.anchor.is_valid() {
                            snap.anchor = t.label.anchor;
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
    use crate::check::dsl::parse_spec_named;
    use crate::engine::{ExploreConfig, explore};
    use crate::ir::{NetBuilder, PlaceRoleKind, ResourceKind, SourceAnchorId};

    #[test]
    fn all_nine_detectors_and_custom_spec_work() {
        let mut db = DiagnosticDb::new();
        let f_async = db.intern("async_worker");
        let f_other = db.intern("other");
        let u0 = db.add_exec_unit(crate::ir::ExecUnitKind::AsyncTask, "async_worker".into(), f_async, SourceAnchorId::NONE);
        let u1 = db.add_exec_unit(crate::ir::ExecUnitKind::OsThread, "other".into(), f_other, SourceAnchorId::NONE);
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

        let t_shm0 = b.add_transition("t_shm0".into(), Some(u0), SemanticAction::SharedMem(vec![crate::ir::SharedAccessEvent { res: shm_res, is_write: true, bb: 0, anchor: SourceAnchorId::NONE }]), SourceAnchorId::NONE);
        b.add_input(p0_2, t_shm0, 1);
        b.add_output(t_shm0, p0_end, 1);
        b.add_output(t_shm0, p_mtx, 1);

        let t_shm1 = b.add_transition("t_shm1".into(), Some(u1), SemanticAction::SharedMem(vec![crate::ir::SharedAccessEvent { res: shm_res, is_write: false, bb: 0, anchor: SourceAnchorId::NONE }]), SourceAnchorId::NONE);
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
                crate::ir::ExecUnitKind::MainThread,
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
            crate::ir::ExecUnitKind::AsyncTask,
            "select_parent".into(),
            f_sel,
            SourceAnchorId::NONE,
        );
        let u_bad = db.add_exec_unit(
            crate::ir::ExecUnitKind::AsyncTask,
            "branch_unsafe".into(),
            f_bad,
            SourceAnchorId::NONE,
        );
        let u_win = db.add_exec_unit(
            crate::ir::ExecUnitKind::AsyncTask,
            "branch_win".into(),
            f_win,
            SourceAnchorId::NONE,
        );
        let atom = db.add_resource(
            "STATE".into(),
            None,
            ResourceKind::AtomicCell {
                default_ord: crate::ir::AtomicOrd::SeqCst,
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
                ord: crate::ir::AtomicOrd::SeqCst,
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
        b.add_arc(p_eff, t_ret, crate::ir::NetArcKind::Reset);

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
        b.add_arc(p_eff, t_sel_win, crate::ir::NetArcKind::Reset);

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
        let run_case = |kind: crate::ir::ExecUnitKind| -> Vec<CheckFinding> {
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

        let async_findings = run_case(crate::ir::ExecUnitKind::AsyncTask);
        assert!(
            async_findings
                .iter()
                .any(|f| matches!(f.kind, FindingKind::BlockingInAsync { .. })),
            "AsyncTask calling std::thread::sleep must report BlockingInAsync PN043"
        );

        let os_findings = run_case(crate::ir::ExecUnitKind::OsThread);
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
            crate::ir::ExecUnitKind::MainThread,
            "main".into(),
            fn_main,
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
        let cv = db.add_resource(
            "cv".into(),
            None,
            crate::ir::ResourceKind::Condvar,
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
        let u_loop = db.add_exec_unit(crate::ir::ExecUnitKind::OsThread, "bg_loop".into(), f_loop, SourceAnchorId::NONE);
        let u_mtx = db.add_exec_unit(crate::ir::ExecUnitKind::OsThread, "stuck_mtx".into(), f_mtx, SourceAnchorId::NONE);
        let u_cv = db.add_exec_unit(crate::ir::ExecUnitKind::OsThread, "stuck_cv".into(), f_cv, SourceAnchorId::NONE);
        let u_rx = db.add_exec_unit(crate::ir::ExecUnitKind::AsyncTask, "stuck_rx".into(), f_rx, SourceAnchorId::NONE);

        let mtx = db.add_resource("mtx".into(), None, crate::ir::ResourceKind::SyncMutex, SourceAnchorId::NONE, 1, 1);
        let cv = db.add_resource("cv".into(), None, crate::ir::ResourceKind::Condvar, SourceAnchorId::NONE, 0, 1);
        let ch = db.add_resource("ch".into(), None, crate::ir::ResourceKind::ChannelUnbounded, SourceAnchorId::NONE, 0, 16);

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
        b.add_arc(p_ch_live, t_eof, crate::ir::NetArcKind::Inhibitor(1));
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
            let u0 = db.add_exec_unit(crate::ir::ExecUnitKind::OsThread, "waiter".into(), f0, SourceAnchorId::NONE);
            let u1 = db.add_exec_unit(crate::ir::ExecUnitKind::OsThread, "spinner".into(), f1, SourceAnchorId::NONE);
            let mtx = db.add_resource("mtx".into(), None, crate::ir::ResourceKind::SyncMutex, SourceAnchorId::NONE, 1, 1);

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
            let u0 = db.add_exec_unit(crate::ir::ExecUnitKind::OsThread, "waiter".into(), f0, SourceAnchorId::NONE);
            let u1 = db.add_exec_unit(crate::ir::ExecUnitKind::OsThread, "worker".into(), f1, SourceAnchorId::NONE);
            let mtx = db.add_resource("mtx".into(), None, crate::ir::ResourceKind::SyncMutex, SourceAnchorId::NONE, 1, 1);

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
            let u_tx = db.add_exec_unit(crate::ir::ExecUnitKind::AsyncTask, "sender".into(), f_tx, SourceAnchorId::NONE);
            let ch = db.add_resource("mpsc_ch".into(), None, crate::ir::ResourceKind::ChannelUnbounded, SourceAnchorId::NONE, 0, 16);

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
        let a_unmarked = db.add_anchor(crate::ir::SourceAnchor {
            file,
            start_line: 10,
            start_col: 1,
            end_line: 10,
            end_col: 5,
            enclosing_fn: f0,
            ..Default::default()
        });
        let a_marked = db.add_anchor(crate::ir::SourceAnchor {
            file,
            start_line: 20,
            start_col: 1,
            end_line: 20,
            end_col: 5,
            enclosing_fn: f0,
            ..Default::default()
        });
        let u0 = db.add_exec_unit(crate::ir::ExecUnitKind::AsyncTask, "t0".into(), f0, SourceAnchorId::NONE);
        let u1 = db.add_exec_unit(crate::ir::ExecUnitKind::AsyncTask, "t1".into(), f1, SourceAnchorId::NONE);
        let mtx = db.add_resource("mtx".into(), None, crate::ir::ResourceKind::SyncMutex, SourceAnchorId::NONE, 1, 1);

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
        let a_unmarked = db.add_anchor(crate::ir::SourceAnchor {
            file,
            start_line: 10,
            start_col: 1,
            end_line: 10,
            end_col: 5,
            enclosing_fn: f0,
            ..Default::default()
        });
        let a_marked = db.add_anchor(crate::ir::SourceAnchor {
            file,
            start_line: 20,
            start_col: 1,
            end_line: 20,
            end_col: 5,
            enclosing_fn: f0,
            ..Default::default()
        });
        let u0 = db.add_exec_unit(crate::ir::ExecUnitKind::AsyncTask, "t0".into(), f0, SourceAnchorId::NONE);
        let cv = db.add_resource("cv".into(), None, crate::ir::ResourceKind::Condvar, SourceAnchorId::NONE, 0, 1);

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
        let a_same = db.add_anchor(crate::ir::SourceAnchor {
            file,
            start_line: 13,
            start_col: 1,
            end_line: 13,
            end_col: 20,
            enclosing_fn: f0,
            ..Default::default()
        });
        let a_same_dup = db.add_anchor(crate::ir::SourceAnchor {
            file,
            start_line: 13,
            start_col: 1,
            end_line: 13,
            end_col: 20,
            enclosing_fn: f0,
            ..Default::default()
        });
        let a_other = db.add_anchor(crate::ir::SourceAnchor {
            file,
            start_line: 20,
            start_col: 1,
            end_line: 20,
            end_col: 20,
            enclosing_fn: f0,
            ..Default::default()
        });
        let u0 = db.add_exec_unit(crate::ir::ExecUnitKind::AsyncTask, "task".into(), f0, SourceAnchorId::NONE);
        let mtx = db.add_resource("mtx".into(), None, crate::ir::ResourceKind::SyncMutex, SourceAnchorId::NONE, 1, 1);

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
        let u0 = db.add_exec_unit(crate::ir::ExecUnitKind::OsThread, "holder".into(), f0, SourceAnchorId::NONE);
        let u1 = db.add_exec_unit(crate::ir::ExecUnitKind::OsThread, "stranger".into(), f1, SourceAnchorId::NONE);
        let mtx = db.add_resource("mtx".into(), None, crate::ir::ResourceKind::SyncMutex, SourceAnchorId::NONE, 1, 1);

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
        for formal in [
            FindingKind::Livelock {
                active_units: vec![ExecUnitId(0)],
                bscc_size: 2,
            },
            FindingKind::ResourceLeak {
                res: ResourceId(0),
                expected_tokens: 1,
                actual_tokens: 0,
            },
            FindingKind::OrphanedTask {
                unit: ExecUnitId(1),
                holding: Vec::new(),
            },
            FindingKind::CapacityOverflow {
                place_name: "p".into(),
                res: None,
                capacity: 1,
                kind: "over_release_capacity".into(),
            },
            FindingKind::DeadSyncTransition {
                trans_name: "t".into(),
                unit: None,
                res: None,
            },
            FindingKind::OverRelease {
                unit: ExecUnitId(0),
                res: ResourceId(0),
            },
        ] {
            assert_eq!(
                formal.verification_basis(),
                VerificationBasis::PetriNetModelCheck
            );
        }
    }

    #[test]
    fn pn007_detects_spin_livelock_bscc_with_lasso_and_ignores_exitless_daemon() {
        // Case A: Unit has an exit path to FuncEnd (guarded by unavailable token) and falls into
        // an inescapable 2-state spin BSCC -> PN007 Livelock with Lasso trace.
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let u0 = db.add_exec_unit(
            ExecUnitKind::MainThread,
            "main".into(),
            f_main,
            SourceAnchorId::NONE,
        );
        let mut nb = NetBuilder::new();
        let p_start = nb.add_place("start".into(), PlaceRoleKind::FuncStart(u0), 1, Some(1), SourceAnchorId::NONE);
        let p_s1 = nb.add_place("spin1".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let p_s2 = nb.add_place("spin2".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let p_never = nb.add_place("never".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let p_end = nb.add_place("end".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);
        nb.entry_start = Some(p_start);
        nb.entry_end = Some(p_end);

        let t_enter = nb.add_transition("enter".into(), Some(u0), SemanticAction::FuncStart { unit: u0 }, SourceAnchorId::NONE);
        nb.add_input(p_start, t_enter, 1);
        nb.add_output(t_enter, p_s1, 1);

        let t_spin_a = nb.add_transition("spin_a".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        nb.add_input(p_s1, t_spin_a, 1);
        nb.add_output(t_spin_a, p_s2, 1);

        let t_spin_b = nb.add_transition("spin_b".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        nb.add_input(p_s2, t_spin_b, 1);
        nb.add_output(t_spin_b, p_s1, 1);

        // Connected FuncEnd exit guarded by unreachable `p_never` -> unit is intended to terminate.
        let t_exit = nb.add_transition("exit".into(), Some(u0), SemanticAction::FuncReturn { unit: u0 }, SourceAnchorId::NONE);
        nb.add_input(p_s1, t_exit, 1);
        nb.add_input(p_never, t_exit, 1);
        nb.add_output(t_exit, p_end, 1);

        let net = nb.build();
        let g = explore(&net, &ExploreConfig::default(), &[]);
        let rep = run_checks(
            &net,
            &db,
            &g,
            &CheckConfig {
                modes: vec![CheckMode::Soundness],
                ..CheckConfig::default()
            },
        );
        let ll = rep
            .findings
            .iter()
            .find(|f| matches!(f.kind, FindingKind::Livelock { bscc_size: 2, .. }))
            .expect("expected PN007 Livelock for inescapable 2-state BSCC");
        assert!(matches!(
            ll.trace.as_ref().map(|t| t.kind),
            Some(TraceKind::Lasso { .. })
        ));

        // Case B: Intentional daemon with NO incoming transition to FuncEnd -> must NOT flag PN007.
        let mut nb2 = NetBuilder::new();
        let d0 = nb2.add_place("d_loop".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let _d_end = nb2.add_place("d_end".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);
        let t_d = nb2.add_transition("daemon_tick".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        nb2.add_input(d0, t_d, 1);
        nb2.add_output(t_d, d0, 1);
        let net2 = nb2.build();
        let g2 = explore(&net2, &ExploreConfig::default(), &[]);
        let rep2 = run_checks(
            &net2,
            &db,
            &g2,
            &CheckConfig {
                modes: vec![CheckMode::Soundness],
                ..CheckConfig::default()
            },
        );
        assert!(
            !rep2
                .findings
                .iter()
                .any(|f| matches!(f.kind, FindingKind::Livelock { .. })),
            "exit-less daemon loop must not false-positive PN007: {:?}",
            rep2.findings
        );
    }

    #[test]
    fn pn008_detects_resource_leak_at_clean_termination() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let u0 = db.add_exec_unit(ExecUnitKind::MainThread, "main".into(), f_main, SourceAnchorId::NONE);
        let mtx = db.add_resource("mtx".into(), None, ResourceKind::SyncMutex, SourceAnchorId::NONE, 1, 1);

        let mut nb = NetBuilder::new();
        let p0 = nb.add_place("s0".into(), PlaceRoleKind::FuncStart(u0), 1, Some(1), SourceAnchorId::NONE);
        let p1 = nb.add_place("s1".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let pend = nb.add_place("end".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);
        let pmtx = nb.add_place("mtx".into(), PlaceRoleKind::ResourcePool(mtx), 1, Some(1), SourceAnchorId::NONE);
        nb.entry_start = Some(p0);
        nb.entry_end = Some(pend);

        let t_acq = nb.add_transition(
            "acq".into(),
            Some(u0),
            SemanticAction::AcquireEnter { unit: u0, res: mtx, is_write: true },
            SourceAnchorId::NONE,
        );
        nb.add_input(p0, t_acq, 1);
        nb.add_input(pmtx, t_acq, 1);
        nb.add_output(t_acq, p1, 1);

        // Return without releasing `pmtx` (models `mem::forget(guard)`).
        let t_ret = nb.add_transition("ret".into(), Some(u0), SemanticAction::FuncReturn { unit: u0 }, SourceAnchorId::NONE);
        nb.add_input(p1, t_ret, 1);
        nb.add_output(t_ret, pend, 1);

        let net = nb.build();
        let g = explore(&net, &ExploreConfig::default(), &[]);
        let rep = run_checks(
            &net,
            &db,
            &g,
            &CheckConfig {
                modes: vec![CheckMode::Soundness],
                ..CheckConfig::default()
            },
        );
        assert!(
            rep.findings.iter().any(|f| matches!(
                f.kind,
                FindingKind::ResourceLeak {
                    res,
                    expected_tokens: 1,
                    actual_tokens: 0
                } if res == mtx
            )),
            "expected PN008 ResourceLeak on leaked mutex, got {:?}",
            rep.findings
        );
    }

    #[test]
    fn pn009_detects_orphaned_background_task_on_main_exit() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let f_bg = db.intern("bg");
        let u0 = db.add_exec_unit(ExecUnitKind::MainThread, "main".into(), f_main, SourceAnchorId::NONE);
        let u1 = db.add_exec_unit(ExecUnitKind::OsThread, "bg".into(), f_bg, SourceAnchorId::NONE);

        let mut nb = NetBuilder::new();
        let m0 = nb.add_place("m0".into(), PlaceRoleKind::FuncStart(u0), 1, Some(1), SourceAnchorId::NONE);
        let mend = nb.add_place("m_end".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);
        let c0 = nb.add_place("c0".into(), PlaceRoleKind::FuncStart(u1), 0, Some(1), SourceAnchorId::NONE);
        let cend = nb.add_place("c_end".into(), PlaceRoleKind::FuncEnd(u1), 0, Some(1), SourceAnchorId::NONE);
        nb.entry_start = Some(m0);
        nb.entry_end = Some(mend);

        // main spawns u1 and returns immediately without joining!
        let t_spawn = nb.add_transition(
            "spawn_and_exit".into(),
            Some(u0),
            SemanticAction::Spawn { parent: u0, child: u1 },
            SourceAnchorId::NONE,
        );
        nb.add_input(m0, t_spawn, 1);
        nb.add_output(t_spawn, mend, 1);
        nb.add_output(t_spawn, c0, 1);

        let t_cdone = nb.add_transition("c_done".into(), Some(u1), SemanticAction::FuncReturn { unit: u1 }, SourceAnchorId::NONE);
        nb.add_input(c0, t_cdone, 1);
        nb.add_output(t_cdone, cend, 1);

        let net = nb.build();
        let g = explore(&net, &ExploreConfig::default(), &[]);
        let rep = run_checks(
            &net,
            &db,
            &g,
            &CheckConfig {
                modes: vec![CheckMode::Soundness],
                ..CheckConfig::default()
            },
        );
        assert!(
            rep.findings
                .iter()
                .any(|f| matches!(f.kind, FindingKind::OrphanedTask { unit, .. } if unit == u1)),
            "expected PN009 OrphanedTask for unjoined background unit, got {:?}",
            rep.findings
        );
    }

    #[test]
    fn pn011_and_pn012_detect_capacity_overflow_and_l0_dead_sync_transition() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let u0 = db.add_exec_unit(ExecUnitKind::MainThread, "main".into(), f_main, SourceAnchorId::NONE);
        let chan = db.add_resource("ch".into(), None, ResourceKind::ChannelUnbounded, SourceAnchorId::NONE, 0, 2);
        let mtx = db.add_resource("mtx".into(), None, ResourceKind::SyncMutex, SourceAnchorId::NONE, 1, 1);

        let mut nb = NetBuilder::new();
        let p_loop = nb.add_place("loop".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let p_unreach = nb.add_place("unreach".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let p_end = nb.add_place("end".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);
        let p_ch = nb.add_place("ch_items".into(), PlaceRoleKind::ResourcePool(chan), 0, Some(2), SourceAnchorId::NONE);
        let p_mtx = nb.add_place("mtx".into(), PlaceRoleKind::ResourcePool(mtx), 1, Some(1), SourceAnchorId::NONE);

        let t_send = nb.add_transition(
            "send_loop".into(),
            Some(u0),
            SemanticAction::ChannelSend { unit: u0, res: chan },
            SourceAnchorId::NONE,
        );
        nb.add_input(p_loop, t_send, 1);
        nb.add_output(t_send, p_loop, 1);
        nb.add_output(t_send, p_ch, 1);

        // L0-dead synchronization transition (p_unreach is never marked).
        let t_dead_acq = nb.add_transition(
            "dead_lock_acquire".into(),
            Some(u0),
            SemanticAction::AcquireEnter { unit: u0, res: mtx, is_write: true },
            SourceAnchorId::NONE,
        );
        nb.add_input(p_unreach, t_dead_acq, 1);
        nb.add_input(p_mtx, t_dead_acq, 1);
        nb.add_output(t_dead_acq, p_end, 1);

        let net = nb.build();
        let g = explore(&net, &ExploreConfig::default(), &[]);
        let rep = run_checks(
            &net,
            &db,
            &g,
            &CheckConfig {
                modes: vec![CheckMode::Boundedness],
                ..CheckConfig::default()
            },
        );
        assert!(
            rep.findings.iter().any(|f| matches!(
                &f.kind,
                FindingKind::CapacityOverflow { kind, capacity: 2, .. } if kind == "unbounded_backlog"
            )),
            "expected PN011 unbounded_backlog overflow, got {:?}",
            rep.findings
        );
        assert!(
            rep.findings.iter().any(|f| matches!(
                &f.kind,
                FindingKind::DeadSyncTransition { trans_name, .. } if trans_name == "dead_lock_acquire"
            )),
            "expected PN012 DeadSyncTransition, got {:?}",
            rep.findings
        );
        assert!(rep.stats.token_pumps_found >= 1);
    }

    #[test]
    fn pn031_detects_double_unlock_after_valid_lock_without_duplicating_pn030() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let u0 = db.add_exec_unit(ExecUnitKind::MainThread, "main".into(), f_main, SourceAnchorId::NONE);
        let mtx = db.add_resource("mtx".into(), None, ResourceKind::SyncMutex, SourceAnchorId::NONE, 1, 1);

        let mut nb = NetBuilder::new();
        let p0 = nb.add_place("p0".into(), PlaceRoleKind::FuncStart(u0), 1, Some(1), SourceAnchorId::NONE);
        let p1 = nb.add_place("p1".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let p2 = nb.add_place("p2".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let pend = nb.add_place("pend".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);
        let pmtx = nb.add_place("mtx".into(), PlaceRoleKind::ResourcePool(mtx), 1, Some(1), SourceAnchorId::NONE);

        let t_lock = nb.add_transition(
            "lock".into(),
            Some(u0),
            SemanticAction::AcquireEnter { unit: u0, res: mtx, is_write: true },
            SourceAnchorId::NONE,
        );
        nb.add_input(p0, t_lock, 1);
        nb.add_input(pmtx, t_lock, 1);
        nb.add_output(t_lock, p1, 1);

        let t_rel1 = nb.add_transition(
            "unlock1".into(),
            Some(u0),
            SemanticAction::Release { unit: u0, res: mtx, is_write: true, is_cleanup: false },
            SourceAnchorId::NONE,
        );
        nb.add_input(p1, t_rel1, 1);
        nb.add_output(t_rel1, pmtx, 1);
        nb.add_output(t_rel1, p2, 1);

        let t_rel2 = nb.add_transition(
            "unlock2".into(),
            Some(u0),
            SemanticAction::Release { unit: u0, res: mtx, is_write: true, is_cleanup: false },
            SourceAnchorId::NONE,
        );
        nb.add_input(p2, t_rel2, 1);
        nb.add_output(t_rel2, pmtx, 1);
        nb.add_output(t_rel2, pend, 1);

        let net = nb.build();
        let g = explore(&net, &ExploreConfig::default(), &[]);
        let rep = run_checks(
            &net,
            &db,
            &g,
            &CheckConfig {
                modes: vec![CheckMode::Order, CheckMode::Boundedness],
                ..CheckConfig::default()
            },
        );
        assert!(
            rep.findings.iter().any(|f| matches!(f.kind, FindingKind::OverRelease { unit, res } if unit == u0 && res == mtx)),
            "expected PN031 OverRelease for lock -> unlock -> unlock, got {:?}",
            rep.findings
        );
        assert!(
            !rep.findings.iter().any(|f| matches!(f.kind, FindingKind::OrderViolation { .. })),
            "PN030 unlock_before_lock must not fire when a prior lock existed"
        );
        assert!(
            rep.findings.iter().any(|f| matches!(
                &f.kind,
                FindingKind::CapacityOverflow { kind, .. } if kind == "over_release_capacity"
            )),
            "expected PN011 over_release_capacity from second unlock saturating Mutex pool"
        );
    }

    #[test]
    fn p_invariant_mutex_proofs_certifies_mutex_protected_shared_mem_race_free() {
        let mut db = DiagnosticDb::new();
        let f0 = db.intern("t0");
        let f1 = db.intern("t1");
        let u0 = db.add_exec_unit(ExecUnitKind::MainThread, "t0".into(), f0, SourceAnchorId::NONE);
        let u1 = db.add_exec_unit(ExecUnitKind::OsThread, "t1".into(), f1, SourceAnchorId::NONE);
        let mtx = db.add_resource("mtx".into(), None, ResourceKind::SyncMutex, SourceAnchorId::NONE, 1, 1);
        let loc = db.add_resource(
            "shared".into(),
            None,
            ResourceKind::SharedMemLoc { is_static_mut: false },
            SourceAnchorId::NONE,
            0,
            0,
        );

        let mut nb = NetBuilder::new();
        let pmtx = nb.add_place("mtx".into(), PlaceRoleKind::ResourcePool(mtx), 1, Some(1), SourceAnchorId::NONE);
        for (u, name) in [(u0, "u0"), (u1, "u1")] {
            let p_s = nb.add_place(format!("{name}_s"), PlaceRoleKind::FuncStart(u), 1, Some(1), SourceAnchorId::NONE);
            let p_c = nb.add_place(format!("{name}_c"), PlaceRoleKind::Control(u), 0, Some(1), SourceAnchorId::NONE);
            let p_a = nb.add_place(format!("{name}_a"), PlaceRoleKind::Control(u), 0, Some(1), SourceAnchorId::NONE);
            let p_e = nb.add_place(format!("{name}_e"), PlaceRoleKind::FuncEnd(u), 0, Some(1), SourceAnchorId::NONE);

            let t_acq = nb.add_transition(
                format!("{name}_acq"),
                Some(u),
                SemanticAction::AcquireEnter { unit: u, res: mtx, is_write: true },
                SourceAnchorId::NONE,
            );
            nb.add_input(p_s, t_acq, 1);
            nb.add_input(pmtx, t_acq, 1);
            nb.add_output(t_acq, p_c, 1);

            let t_wr = nb.add_transition(
                format!("{name}_wr"),
                Some(u),
                SemanticAction::SharedMem(vec![crate::ir::SharedAccessEvent {
                    res: loc,
                    is_write: true,
                    bb: 1,
                    anchor: SourceAnchorId::NONE,
                }]),
                SourceAnchorId::NONE,
            );
            nb.add_input(p_c, t_wr, 1);
            nb.add_output(t_wr, p_a, 1);

            let t_rel = nb.add_transition(
                format!("{name}_rel"),
                Some(u),
                SemanticAction::Release { unit: u, res: mtx, is_write: true, is_cleanup: false },
                SourceAnchorId::NONE,
            );
            nb.add_input(p_a, t_rel, 1);
            nb.add_output(t_rel, pmtx, 1);
            nb.add_output(t_rel, p_e, 1);
        }

        let net = nb.build();
        let g = explore(&net, &ExploreConfig::default(), &[]);
        let rep = run_checks(
            &net,
            &db,
            &g,
            &CheckConfig {
                modes: vec![CheckMode::DataRace],
                ..CheckConfig::default()
            },
        );
        assert!(rep.findings.is_empty(), "mutex-protected accesses have no race");
        assert!(
            rep.stats.p_invariant_mutex_proofs >= 1,
            "expected P-invariant to algebraically certify race-freedom of the mutex-protected pair"
        );
    }

    #[test]
    fn pn002_guards_truncated_escapes_and_reports_secondary_stuck_bsccs_without_pn007_dup() {
        // 1. Truncated escape on a spinning ContendWait (`state_limit = 1` drops `t_acq` while
        //    `t_spin` self-loops) must NOT false-positive PN002.
        {
            let mut db = DiagnosticDb::new();
            let f0 = db.intern("waiter");
            let f1 = db.intern("spinner");
            let u0 = db.add_exec_unit(ExecUnitKind::OsThread, "waiter".into(), f0, SourceAnchorId::NONE);
            let u1 = db.add_exec_unit(ExecUnitKind::OsThread, "spinner".into(), f1, SourceAnchorId::NONE);
            let mtx = db.add_resource("mtx".into(), None, ResourceKind::SyncMutex, SourceAnchorId::NONE, 1, 1);

            let mut nb = NetBuilder::new();
            let p_wait = nb.add_place("u0_wait".into(), PlaceRoleKind::ContendWait { unit: u0, res: mtx }, 1, Some(1), SourceAnchorId::NONE);
            let p_end = nb.add_place("u0_end".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);
            let p_mtx = nb.add_place("mtx_pool".into(), PlaceRoleKind::ResourcePool(mtx), 1, Some(1), SourceAnchorId::NONE);
            let p_spin = nb.add_place("u1_spin".into(), PlaceRoleKind::Control(u1), 1, Some(1), SourceAnchorId::NONE);

            // Spin self-loop listed first; escape acquire listed second so state_limit=1 keeps
            // S0->S0 and drops S0->S_escaped!
            let t_spin = nb.add_transition("spin".into(), Some(u1), SemanticAction::NoopControl, SourceAnchorId::NONE);
            nb.add_input(p_spin, t_spin, 1);
            nb.add_output(t_spin, p_spin, 1);

            let t_acq = nb.add_transition("acq".into(), Some(u0), SemanticAction::AcquireEnter { unit: u0, res: mtx, is_write: true }, SourceAnchorId::NONE);
            nb.add_input(p_wait, t_acq, 1);
            nb.add_input(p_mtx, t_acq, 1);
            nb.add_output(t_acq, p_end, 1);

            let net = nb.build();
            let g = explore(
                &net,
                &ExploreConfig {
                    state_limit: Some(1),
                    ..ExploreConfig::default()
                },
                &[],
            );
            assert!(g.truncated);
            let rep = run_checks(
                &net,
                &db,
                &g,
                &CheckConfig {
                    modes: vec![CheckMode::Deadlock],
                    enable_state_eq_pruning: false,
                    ..CheckConfig::default()
                },
            );
            assert!(
                !rep.findings.iter().any(|f| matches!(f.kind, FindingKind::CycleDeadlock)),
                "truncated escape must suppress false PN002 CycleDeadlock: {:?}",
                rep.findings
            );
        }

        // 2. Two distinct stuck BSCCs (branch A traps u1 on m1; branch B traps u2 on m2; u_spin loops)
        //    must BOTH be reported as PN002 without duplicating PN007.
        {
            let mut db = DiagnosticDb::new();
            let f_main = db.intern("main");
            let f_u1 = db.intern("u1");
            let f_u2 = db.intern("u2");
            let f_spin = db.intern("spin");
            let u0 = db.add_exec_unit(ExecUnitKind::MainThread, "main".into(), f_main, SourceAnchorId::NONE);
            let u1 = db.add_exec_unit(ExecUnitKind::OsThread, "u1".into(), f_u1, SourceAnchorId::NONE);
            let u2 = db.add_exec_unit(ExecUnitKind::OsThread, "u2".into(), f_u2, SourceAnchorId::NONE);
            let u_spin = db.add_exec_unit(ExecUnitKind::OsThread, "spin".into(), f_spin, SourceAnchorId::NONE);
            let m1 = db.add_resource("m1".into(), None, ResourceKind::SyncMutex, SourceAnchorId::NONE, 0, 1);
            let m2 = db.add_resource("m2".into(), None, ResourceKind::SyncMutex, SourceAnchorId::NONE, 0, 1);

            let mut nb = NetBuilder::new();
            let p_init = nb.add_place("init".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
            let p_u0_end = nb.add_place("u0_end".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);
            let p_w1 = nb.add_place("w1".into(), PlaceRoleKind::ContendWait { unit: u1, res: m1 }, 0, Some(1), SourceAnchorId::NONE);
            let p_u1_end = nb.add_place("u1_end".into(), PlaceRoleKind::FuncEnd(u1), 0, Some(1), SourceAnchorId::NONE);
            let p_w2 = nb.add_place("w2".into(), PlaceRoleKind::ContendWait { unit: u2, res: m2 }, 0, Some(1), SourceAnchorId::NONE);
            let p_u2_end = nb.add_place("u2_end".into(), PlaceRoleKind::FuncEnd(u2), 0, Some(1), SourceAnchorId::NONE);
            let p_m1 = nb.add_place("m1_pool".into(), PlaceRoleKind::ResourcePool(m1), 0, Some(1), SourceAnchorId::NONE);
            let p_m2 = nb.add_place("m2_pool".into(), PlaceRoleKind::ResourcePool(m2), 0, Some(1), SourceAnchorId::NONE);
            let p_spin = nb.add_place("spin".into(), PlaceRoleKind::Control(u_spin), 0, Some(1), SourceAnchorId::NONE);

            let t_branch_a = nb.add_transition("branch_a".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
            nb.add_input(p_init, t_branch_a, 1);
            nb.add_output(t_branch_a, p_u0_end, 1);
            nb.add_output(t_branch_a, p_w1, 1);
            nb.add_output(t_branch_a, p_spin, 1);

            let t_branch_b = nb.add_transition("branch_b".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
            nb.add_input(p_init, t_branch_b, 1);
            nb.add_output(t_branch_b, p_u0_end, 1);
            nb.add_output(t_branch_b, p_w2, 1);
            nb.add_output(t_branch_b, p_spin, 1);

            let t_spin = nb.add_transition("spin_tick".into(), Some(u_spin), SemanticAction::NoopControl, SourceAnchorId::NONE);
            nb.add_input(p_spin, t_spin, 1);
            nb.add_output(t_spin, p_spin, 1);

            let t_acq1 = nb.add_transition("acq1".into(), Some(u1), SemanticAction::AcquireEnter { unit: u1, res: m1, is_write: true }, SourceAnchorId::NONE);
            nb.add_input(p_w1, t_acq1, 1);
            nb.add_input(p_m1, t_acq1, 1);
            nb.add_output(t_acq1, p_u1_end, 1);

            let t_acq2 = nb.add_transition("acq2".into(), Some(u2), SemanticAction::AcquireEnter { unit: u2, res: m2, is_write: true }, SourceAnchorId::NONE);
            nb.add_input(p_w2, t_acq2, 1);
            nb.add_input(p_m2, t_acq2, 1);
            nb.add_output(t_acq2, p_u2_end, 1);

            let net = nb.build();
            let g = explore(&net, &ExploreConfig::default(), &[]);
            let rep = run_checks(
                &net,
                &db,
                &g,
                &CheckConfig {
                    modes: vec![CheckMode::Deadlock, CheckMode::Soundness],
                    enable_state_eq_pruning: false,
                    ..CheckConfig::default()
                },
            );
            let pn002_count = rep
                .findings
                .iter()
                .filter(|f| matches!(f.kind, FindingKind::CycleDeadlock))
                .count();
            let pn007_count = rep
                .findings
                .iter()
                .filter(|f| matches!(f.kind, FindingKind::Livelock { .. }))
                .count();
            assert_eq!(pn002_count, 2, "both distinct stuck BSCCs must be reported as PN002: {:?}", rep.findings);
            assert_eq!(pn007_count, 0, "PN007 must not duplicate stuck-ContendWait BSCCs handled by PN002: {:?}", rep.findings);
        }
    }

    #[test]
    fn pn003_and_pn044_search_all_violating_states_beyond_first_filtered_witness() {
        // 1. PN003: branch A (1 step) hits a global deadlock (filtered out from PN003 because it
        //    is in `deadlock_states`), while branch B (2 steps) hits a genuine partial deadlock
        //    (spinner keeps looping). PN003 must still report branch B!
        {
            let mut db = DiagnosticDb::new();
            let f0 = db.intern("waiter");
            let f1 = db.intern("spinner");
            let u0 = db.add_exec_unit(ExecUnitKind::OsThread, "waiter".into(), f0, SourceAnchorId::NONE);
            let u1 = db.add_exec_unit(ExecUnitKind::OsThread, "spinner".into(), f1, SourceAnchorId::NONE);
            let mtx = db.add_resource("mtx".into(), None, ResourceKind::SyncMutex, SourceAnchorId::NONE, 0, 1);

            let mut nb = NetBuilder::new();
            let p0 = nb.add_place("p0".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
            let p_mid = nb.add_place("p_mid".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
            let p_wait = nb.add_place("p_wait".into(), PlaceRoleKind::ContendWait { unit: u0, res: mtx }, 0, Some(1), SourceAnchorId::NONE);
            let p_end = nb.add_place("p_end".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);
            let p_mtx = nb.add_place("mtx".into(), PlaceRoleKind::ResourcePool(mtx), 0, Some(1), SourceAnchorId::NONE);
            let p_spin = nb.add_place("spin".into(), PlaceRoleKind::Control(u1), 0, Some(1), SourceAnchorId::NONE);

            // Shallow 1-step global deadlock: p0 -> p_wait (no spinner).
            let t_global_dl = nb.add_transition("to_global_dl".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
            nb.add_input(p0, t_global_dl, 1);
            nb.add_output(t_global_dl, p_wait, 1);

            // Deeper 2-step partial deadlock: p0 -> p_mid -> p_wait + p_spin.
            let t_step1 = nb.add_transition("to_mid".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
            nb.add_input(p0, t_step1, 1);
            nb.add_output(t_step1, p_mid, 1);
            let t_step2 = nb.add_transition("to_partial_dl".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
            nb.add_input(p_mid, t_step2, 1);
            nb.add_output(t_step2, p_wait, 1);
            nb.add_output(t_step2, p_spin, 1);

            let t_spin = nb.add_transition("spin_loop".into(), Some(u1), SemanticAction::NoopControl, SourceAnchorId::NONE);
            nb.add_input(p_spin, t_spin, 1);
            nb.add_output(t_spin, p_spin, 1);

            let t_acq = nb.add_transition("acq".into(), Some(u0), SemanticAction::AcquireEnter { unit: u0, res: mtx, is_write: true }, SourceAnchorId::NONE);
            nb.add_input(p_wait, t_acq, 1);
            nb.add_input(p_mtx, t_acq, 1);
            nb.add_output(t_acq, p_end, 1);

            let net = nb.build();
            let g = explore(&net, &ExploreConfig::default(), &[]);
            let rep = run_checks(
                &net,
                &db,
                &g,
                &CheckConfig {
                    modes: vec![CheckMode::Deadlock],
                    enable_state_eq_pruning: false,
                    ..CheckConfig::default()
                },
            );
            assert!(
                rep.findings.iter().any(|f| matches!(f.kind, FindingKind::PartialDeadlock { .. })),
                "shallow global deadlock must NOT mask deeper genuine PN003 PartialDeadlock: {:?}",
                rep.findings
            );
        }

        // 2. PN044: shallow violating state (1 step) has items_ready==1 (not an empty-channel
        //    shutdown hang), while deeper violating state (2 steps) has live_senders==1 and
        //    items_ready==0 with spinner active. PN044 must still find the deeper shutdown hang!
        {
            let mut db = DiagnosticDb::new();
            let f_rx = db.intern("rx");
            let f_spin = db.intern("spin");
            let u_rx = db.add_exec_unit(ExecUnitKind::AsyncTask, "rx".into(), f_rx, SourceAnchorId::NONE);
            let u_spin = db.add_exec_unit(ExecUnitKind::OsThread, "spin".into(), f_spin, SourceAnchorId::NONE);
            let ch = db.add_resource("ch".into(), None, ResourceKind::ChannelUnbounded, SourceAnchorId::NONE, 0, 16);

            let mut nb = NetBuilder::new();
            let p0 = nb.add_place("rx0".into(), PlaceRoleKind::Control(u_rx), 1, Some(1), SourceAnchorId::NONE);
            let p_mid = nb.add_place("rx_mid".into(), PlaceRoleKind::Control(u_rx), 0, Some(1), SourceAnchorId::NONE);
            let p_park = nb.add_place("rx_park".into(), PlaceRoleKind::ParkWait { unit: u_rx, res: ch }, 0, Some(1), SourceAnchorId::NONE);
            let p_items = nb.add_place("ch_items".into(), PlaceRoleKind::ResourcePool(ch), 0, Some(16), SourceAnchorId::NONE);
            let p_live = nb.add_place("ch_live".into(), PlaceRoleKind::ChannelLiveSenders(ch), 1, Some(16), SourceAnchorId::NONE);
            let p_spin = nb.add_place("spin".into(), PlaceRoleKind::Control(u_spin), 1, Some(1), SourceAnchorId::NONE);
            let p_never = nb.add_place("never".into(), PlaceRoleKind::Control(u_rx), 0, Some(1), SourceAnchorId::NONE);
            let p_end = nb.add_place("rx_end".into(), PlaceRoleKind::FuncEnd(u_rx), 0, Some(1), SourceAnchorId::NONE);

            let t_spin = nb.add_transition("spin_loop".into(), Some(u_spin), SemanticAction::NoopControl, SourceAnchorId::NONE);
            nb.add_input(p_spin, t_spin, 1);
            nb.add_output(t_spin, p_spin, 1);

            // Shallow 1-step branch: enters p_park WITH items_ready == 1 (fails items_empty filter).
            let t_nonempty = nb.add_transition("to_nonempty_park".into(), Some(u_rx), SemanticAction::NoopControl, SourceAnchorId::NONE);
            nb.add_input(p0, t_nonempty, 1);
            nb.add_output(t_nonempty, p_park, 1);
            nb.add_output(t_nonempty, p_items, 1);

            // Deeper 2-step branch: enters p_park WITH items_ready == 0 and live_senders == 1!
            let t_s1 = nb.add_transition("to_mid".into(), Some(u_rx), SemanticAction::NoopControl, SourceAnchorId::NONE);
            nb.add_input(p0, t_s1, 1);
            nb.add_output(t_s1, p_mid, 1);
            let t_s2 = nb.add_transition("to_hang".into(), Some(u_rx), SemanticAction::NoopControl, SourceAnchorId::NONE);
            nb.add_input(p_mid, t_s2, 1);
            nb.add_output(t_s2, p_park, 1);

            let t_recv = nb.add_transition("recv".into(), Some(u_rx), SemanticAction::ChannelRecv { unit: u_rx, res: ch }, SourceAnchorId::NONE);
            nb.add_input(p_park, t_recv, 1);
            nb.add_input(p_items, t_recv, 1);
            nb.add_input(p_never, t_recv, 1);
            nb.add_output(t_recv, p_end, 1);

            let t_eof = nb.add_transition("eof".into(), Some(u_rx), SemanticAction::NoopControl, SourceAnchorId::NONE);
            nb.add_input(p_park, t_eof, 1);
            nb.add_arc(p_live, t_eof, NetArcKind::Inhibitor(1));
            nb.add_output(t_eof, p_end, 1);

            let net = nb.build();
            let g = explore(&net, &ExploreConfig::default(), &[]);
            let rep = run_checks(
                &net,
                &db,
                &g,
                &CheckConfig {
                    modes: vec![CheckMode::Async],
                    ..CheckConfig::default()
                },
            );
            assert!(
                rep.findings.iter().any(|f| matches!(f.kind, FindingKind::ChannelShutdownHang { res, .. } if res == ch)),
                "shallow non-empty park state must NOT mask deeper genuine PN044 ChannelShutdownHang: {:?}",
                rep.findings
            );
        }

        // 3. PN005: S1 (truncated frontier where `t_wake` was dropped) is visited BEFORE S2
        //    (genuine lost wakeup with `p_sig == 0`). PN005 must skip S1 and report S2!
        {
            let mut db = DiagnosticDb::new();
            let f0 = db.intern("waiter");
            let u0 = db.add_exec_unit(ExecUnitKind::OsThread, "waiter".into(), f0, SourceAnchorId::NONE);
            let cv = db.add_resource("cv".into(), None, ResourceKind::Condvar, SourceAnchorId::NONE, 0, 1);

            let mut nb = NetBuilder::new();
            let p0 = nb.add_place("p0".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
            let p_park = nb.add_place("p_park".into(), PlaceRoleKind::ParkWait { unit: u0, res: cv }, 0, Some(1), SourceAnchorId::NONE);
            let p_sig = nb.add_place("p_sig".into(), PlaceRoleKind::ResourcePool(cv), 0, Some(1), SourceAnchorId::NONE);
            let p_end = nb.add_place("p_end".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);

            // Listed first -> S1 = {p_park=1, p_sig=1} (wakeable, truncated at state_limit=3!).
            let t_wakeable = nb.add_transition("to_wakeable".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
            nb.add_input(p0, t_wakeable, 1);
            nb.add_output(t_wakeable, p_park, 1);
            nb.add_output(t_wakeable, p_sig, 1);

            // Listed second -> S2 = {p_park=1, p_sig=0} (genuine lost wakeup, zero enabled transitions!).
            let t_lost = nb.add_transition("to_lost".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
            nb.add_input(p0, t_lost, 1);
            nb.add_output(t_lost, p_park, 1);

            let t_wake = nb.add_transition("wake".into(), Some(u0), SemanticAction::WaitWake { unit: u0, res: cv }, SourceAnchorId::NONE);
            nb.add_input(p_park, t_wake, 1);
            nb.add_input(p_sig, t_wake, 1);
            nb.add_output(t_wake, p_end, 1);

            let net = nb.build();
            let g = explore(
                &net,
                &ExploreConfig {
                    state_limit: Some(3),
                    ..ExploreConfig::default()
                },
                &[],
            );
            assert!(g.truncated);
            assert!(g.is_truncated_frontier(1));
            let rep = run_checks(
                &net,
                &db,
                &g,
                &CheckConfig {
                    modes: vec![CheckMode::Deadlock],
                    enable_state_eq_pruning: false,
                    ..CheckConfig::default()
                },
            );
            assert!(
                rep.findings.iter().any(|f| matches!(f.kind, FindingKind::LostWakeup { res, .. } if res == cv)),
                "earlier truncated wakeable state S1 must NOT mask genuine lost wakeup S2 in PN005: {:?}",
                rep.findings
            );
        }
    }

    #[test]
    fn pn012_excludes_cleanup_and_send_closed_while_catching_entry_blocked_units() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let f_blk = db.intern("entry_blocked");
        let f_dead_u = db.intern("never_spawned");
        let u0 = db.add_exec_unit(ExecUnitKind::MainThread, "main".into(), f_main, SourceAnchorId::NONE);
        let u_blk = db.add_exec_unit(ExecUnitKind::OsThread, "entry_blocked".into(), f_blk, SourceAnchorId::NONE);
        let u_unspawned = db.add_exec_unit(ExecUnitKind::OsThread, "never_spawned".into(), f_dead_u, SourceAnchorId::NONE);
        let mtx = db.add_resource("mtx".into(), None, ResourceKind::SyncMutex, SourceAnchorId::NONE, 0, 1);
        let ch = db.add_resource("ch".into(), None, ResourceKind::ChannelBounded { cap: 1 }, SourceAnchorId::NONE, 0, 1);

        let mut nb = NetBuilder::new();
        let m0 = nb.add_place("m0".into(), PlaceRoleKind::FuncStart(u0), 1, Some(1), SourceAnchorId::NONE);
        let m_end = nb.add_place("m_end".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);
        let p_mtx = nb.add_place("mtx".into(), PlaceRoleKind::ResourcePool(mtx), 0, Some(1), SourceAnchorId::NONE);
        let p_ch_closed = nb.add_place("ch_closed".into(), PlaceRoleKind::ChannelClosed(ch), 0, Some(1), SourceAnchorId::NONE);
        let p_unreach = nb.add_place("unreach".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);

        // u_blk is spawned onto FuncStart(u_blk), then immediately blocked on unavailable mtx!
        let b_start = nb.add_place("blk_start".into(), PlaceRoleKind::FuncStart(u_blk), 0, Some(1), SourceAnchorId::NONE);
        let b_end = nb.add_place("blk_end".into(), PlaceRoleKind::FuncEnd(u_blk), 0, Some(1), SourceAnchorId::NONE);

        // u_unspawned is NEVER marked anywhere.
        let ns_start = nb.add_place("ns_start".into(), PlaceRoleKind::FuncStart(u_unspawned), 0, Some(1), SourceAnchorId::NONE);
        let ns_end = nb.add_place("ns_end".into(), PlaceRoleKind::FuncEnd(u_unspawned), 0, Some(1), SourceAnchorId::NONE);

        let t_spawn = nb.add_transition("spawn_blk".into(), Some(u0), SemanticAction::Spawn { parent: u0, child: u_blk }, SourceAnchorId::NONE);
        nb.add_input(m0, t_spawn, 1);
        nb.add_output(t_spawn, b_start, 1);
        nb.add_output(t_spawn, m_end, 1);

        // Defensive cleanup release (must NOT fire PN012).
        let t_cleanup_rel = nb.add_transition(
            "cleanup_rel".into(),
            Some(u0),
            SemanticAction::Release { unit: u0, res: mtx, is_write: true, is_cleanup: true },
            SourceAnchorId::NONE,
        );
        nb.add_input(p_unreach, t_cleanup_rel, 1);
        nb.add_output(t_cleanup_rel, m_end, 1);

        // Defensive closed-channel send (Read(ChannelClosed, 1) -> must NOT fire PN012).
        let t_send_closed = nb.add_transition(
            "main_bb0_send_closed".into(),
            Some(u0),
            SemanticAction::ChannelSend { unit: u0, res: ch },
            SourceAnchorId::NONE,
        );
        nb.add_input(m0, t_send_closed, 1);
        nb.add_arc(p_ch_closed, t_send_closed, NetArcKind::Read(1));
        nb.add_output(t_send_closed, m_end, 1);

        // Entry-blocked unit's first sync transition (zero fired transitions in u_blk, yet MUST fire PN012!).
        let t_blk_acq = nb.add_transition(
            "blk_first_acq".into(),
            Some(u_blk),
            SemanticAction::AcquireEnter { unit: u_blk, res: mtx, is_write: true },
            SourceAnchorId::NONE,
        );
        nb.add_input(b_start, t_blk_acq, 1);
        nb.add_input(p_mtx, t_blk_acq, 1);
        nb.add_output(t_blk_acq, b_end, 1);

        // Unspawned unit's transition (must NOT fire PN012).
        let t_ns_acq = nb.add_transition(
            "ns_acq".into(),
            Some(u_unspawned),
            SemanticAction::AcquireEnter { unit: u_unspawned, res: mtx, is_write: true },
            SourceAnchorId::NONE,
        );
        nb.add_input(ns_start, t_ns_acq, 1);
        nb.add_input(p_mtx, t_ns_acq, 1);
        nb.add_output(t_ns_acq, ns_end, 1);

        let net = nb.build();
        let g = explore(&net, &ExploreConfig::default(), &[]);
        let rep = run_checks(
            &net,
            &db,
            &g,
            &CheckConfig {
                modes: vec![CheckMode::Deadlock, CheckMode::Boundedness],
                ..CheckConfig::default()
            },
        );

        let dead_names: Vec<&str> = rep
            .findings
            .iter()
            .filter_map(|f| match &f.kind {
                FindingKind::DeadSyncTransition { trans_name, .. } => Some(trans_name.as_str()),
                _ => None,
            })
            .collect();
        assert!(
            dead_names.contains(&"blk_first_acq"),
            "entry-blocked unit must be reported by PN012: {dead_names:?}"
        );
        assert!(
            !dead_names.contains(&"cleanup_rel"),
            "defensive Release(is_cleanup=true) must be excluded from PN012: {dead_names:?}"
        );
        assert!(
            !dead_names.contains(&"main_bb0_send_closed"),
            "ChannelSend guarded by Read(ChannelClosed) must be excluded from PN012: {dead_names:?}"
        );
        assert!(
            !dead_names.contains(&"ns_acq"),
            "never-spawned unit must remain excluded from PN012: {dead_names:?}"
        );

        // Also confirm `collect_blocked_snapshot` includes `u_blk` blocked at `FuncStart(u_blk)`!
        let dl = rep
            .findings
            .iter()
            .find(|f| matches!(f.kind, FindingKind::GlobalDeadlock))
            .expect("expected GlobalDeadlock for entry-blocked u_blk");
        assert!(
            dl.blocked_units
                .iter()
                .any(|b| b.unit == u_blk && b.waiting_on == Some(mtx)),
            "collect_blocked_snapshot must include FuncStart-blocked unit u_blk waiting on mtx: {:?}",
            dl.blocked_units
        );
    }

    #[test]
    fn pn009_replays_exact_witness_path_locks_instead_of_path_merged_held_locks() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let f_bg = db.intern("bg");
        let u_main = db.add_exec_unit(ExecUnitKind::MainThread, "main".into(), f_main, SourceAnchorId::NONE);
        let u_bg = db.add_exec_unit(ExecUnitKind::OsThread, "bg".into(), f_bg, SourceAnchorId::NONE);
        let mtx = db.add_resource("mtx".into(), None, ResourceKind::SyncMutex, SourceAnchorId::NONE, 1, 1);

        // Two branches reach the SAME orphaned state `{main_end=1, bg_merge=1}`:
        // - Short path (1 step): `main` returns & moves `bg` straight to `bg_merge` WITHOUT locking `mtx`.
        // - Long path (2 steps): `bg` acquires `mtx` (leaving markings merged at `bg_merge`), so
        //   path-merged `ctx.held_locks[s]` includes `(u_bg, mtx)` even though `shortest_trace_to(s)`
        //   NEVER acquired `mtx`!
        let mut nb = NetBuilder::new();
        let m0 = nb.add_place("m0".into(), PlaceRoleKind::FuncStart(u_main), 1, Some(1), SourceAnchorId::NONE);
        let m_end = nb.add_place("m_end".into(), PlaceRoleKind::FuncEnd(u_main), 0, Some(1), SourceAnchorId::NONE);
        let bg_mid = nb.add_place("bg_mid".into(), PlaceRoleKind::Control(u_bg), 0, Some(1), SourceAnchorId::NONE);
        let bg_merge = nb.add_place("bg_merge".into(), PlaceRoleKind::Control(u_bg), 0, Some(1), SourceAnchorId::NONE);
        nb.entry_start = Some(m0);
        nb.entry_end = Some(m_end);

        // Short lock-free path (1 step): m0 -> m_end + bg_merge
        let t_fast = nb.add_transition("fast_orphan".into(), Some(u_main), SemanticAction::Spawn { parent: u_main, child: u_bg }, SourceAnchorId::NONE);
        nb.add_input(m0, t_fast, 1);
        nb.add_output(t_fast, m_end, 1);
        nb.add_output(t_fast, bg_merge, 1);

        // Longer lock-holding path (2 steps): m0 -> m_end + bg_mid -> (AcquireEnter mtx) -> m_end + bg_merge
        let t_slow1 = nb.add_transition("slow_spawn".into(), Some(u_main), SemanticAction::Spawn { parent: u_main, child: u_bg }, SourceAnchorId::NONE);
        nb.add_input(m0, t_slow1, 1);
        nb.add_output(t_slow1, m_end, 1);
        nb.add_output(t_slow1, bg_mid, 1);

        let t_slow_acq = nb.add_transition(
            "bg_acq".into(),
            Some(u_bg),
            SemanticAction::AcquireEnter { unit: u_bg, res: mtx, is_write: true },
            SourceAnchorId::NONE,
        );
        nb.add_input(bg_mid, t_slow_acq, 1);
        nb.add_output(t_slow_acq, bg_merge, 1);

        let net = nb.build();
        let g = explore(&net, &ExploreConfig::default(), &[]);
        let rep = run_checks(
            &net,
            &db,
            &g,
            &CheckConfig {
                modes: vec![CheckMode::Soundness],
                ..CheckConfig::default()
            },
        );
        let orphan = rep
            .findings
            .iter()
            .find(|f| matches!(f.kind, FindingKind::OrphanedTask { unit, .. } if unit == u_bg))
            .expect("expected PN009 OrphanedTask");
        if let FindingKind::OrphanedTask { holding, .. } = &orphan.kind {
            let trace = orphan.trace.as_ref().expect("expected witness trace");
            let acquired_on_trace = trace.steps.iter().any(|st| st.trans == t_slow_acq);
            assert_eq!(
                !holding.is_empty(),
                acquired_on_trace,
                "PN009 holding={holding:?} must match exact locks acquired along emitted trace {trace:?}"
            );
            assert!(
                holding.is_empty(),
                "shortest path to merged state never acquired mtx, so path-replayed holding must be empty"
            );
        }
    }

    #[test]
    fn pn007_unions_active_units_across_all_bscc_states_and_pn008_catches_surplus_and_held_guard() {
        // 1. PN007: exit-less daemon `u_daemon` toggles between S_a and S_b; `u_worker` (which
        //    HAS a connected `FuncEnd`) is at `FuncEnd` at entry S_a and active at S_b inside the
        //    2-state BSCC -> union across comp must include `u_worker` and flag PN007!
        {
            let mut db = DiagnosticDb::new();
            let f_d = db.intern("daemon");
            let f_w = db.intern("worker");
            let u_d = db.add_exec_unit(ExecUnitKind::OsThread, "daemon".into(), f_d, SourceAnchorId::NONE);
            let u_w = db.add_exec_unit(ExecUnitKind::OsThread, "worker".into(), f_w, SourceAnchorId::NONE);

            let mut nb = NetBuilder::new();
            let d0 = nb.add_place("d0".into(), PlaceRoleKind::Control(u_d), 1, Some(1), SourceAnchorId::NONE);
            let d1 = nb.add_place("d1".into(), PlaceRoleKind::Control(u_d), 0, Some(1), SourceAnchorId::NONE);
            let w_act = nb.add_place("w_act".into(), PlaceRoleKind::Control(u_w), 0, Some(1), SourceAnchorId::NONE);
            let w_end = nb.add_place("w_end".into(), PlaceRoleKind::FuncEnd(u_w), 1, Some(1), SourceAnchorId::NONE);

            // At initial/entry state S_a: d0=1, w_end=1 (only daemon is active at S_a!).
            // t_ab moves to S_b: d1=1, w_act=1 (worker becomes active inside BSCC!).
            let t_ab = nb.add_transition("t_ab".into(), Some(u_d), SemanticAction::NoopControl, SourceAnchorId::NONE);
            nb.add_input(d0, t_ab, 1);
            nb.add_input(w_end, t_ab, 1);
            nb.add_output(t_ab, d1, 1);
            nb.add_output(t_ab, w_act, 1);

            // t_ba returns to S_a: d0=1, w_end=1 (giving u_w a connected FuncEnd).
            let t_ba = nb.add_transition("t_ba".into(), Some(u_w), SemanticAction::FuncReturn { unit: u_w }, SourceAnchorId::NONE);
            nb.add_input(d1, t_ba, 1);
            nb.add_input(w_act, t_ba, 1);
            nb.add_output(t_ba, d0, 1);
            nb.add_output(t_ba, w_end, 1);

            let net = nb.build();
            let g = explore(&net, &ExploreConfig::default(), &[]);
            let rep = run_checks(
                &net,
                &db,
                &g,
                &CheckConfig {
                    modes: vec![CheckMode::Soundness],
                    ..CheckConfig::default()
                },
            );
            let ll = rep
                .findings
                .iter()
                .find(|f| matches!(f.kind, FindingKind::Livelock { .. }))
                .expect("PN007 must union active units across all BSCC states and detect worker in S_b");
            if let FindingKind::Livelock { active_units, .. } = &ll.kind {
                assert!(
                    active_units.contains(&u_w) && active_units.contains(&u_d),
                    "active_units must include both daemon and worker: {active_units:?}"
                );
            }
        }

        // 2. PN008: catches BOTH excess ResourcePool tokens (`actual > initial`) AND leaked `HeldGuard > 0`.
        {
            let mut db = DiagnosticDb::new();
            let f_main = db.intern("main");
            let u0 = db.add_exec_unit(ExecUnitKind::MainThread, "main".into(), f_main, SourceAnchorId::NONE);
            let sem = db.add_resource("sem".into(), None, ResourceKind::Semaphore { permits: 1 }, SourceAnchorId::NONE, 1, 4);
            let mtx = db.add_resource("mtx".into(), None, ResourceKind::SyncMutex, SourceAnchorId::NONE, 1, 1);

            let mut nb = NetBuilder::new();
            let p0 = nb.add_place("s0".into(), PlaceRoleKind::FuncStart(u0), 1, Some(1), SourceAnchorId::NONE);
            let pend = nb.add_place("end".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);
            let p_sem = nb.add_place("sem_pool".into(), PlaceRoleKind::ResourcePool(sem), 1, Some(4), SourceAnchorId::NONE);
            let p_mtx = nb.add_place("mtx_pool".into(), PlaceRoleKind::ResourcePool(mtx), 1, Some(1), SourceAnchorId::NONE);
            let p_guard = nb.add_place("mtx_guard".into(), PlaceRoleKind::HeldGuard { unit: u0, res: mtx }, 0, Some(1), SourceAnchorId::NONE);
            nb.entry_start = Some(p0);
            nb.entry_end = Some(pend);

            // Clean termination produces an extra semaphore permit (1 -> 2) AND leaves HeldGuard(mtx) == 1
            // while keeping ResourcePool(mtx) == 1.
            let t_fin = nb.add_transition("finish_bad".into(), Some(u0), SemanticAction::FuncReturn { unit: u0 }, SourceAnchorId::NONE);
            nb.add_input(p0, t_fin, 1);
            nb.add_output(t_fin, pend, 1);
            nb.add_output(t_fin, p_sem, 1);
            nb.add_output(t_fin, p_guard, 1);
            let _ = p_mtx;

            let net = nb.build();
            let g = explore(&net, &ExploreConfig::default(), &[]);
            let rep = run_checks(
                &net,
                &db,
                &g,
                &CheckConfig {
                    modes: vec![CheckMode::Soundness],
                    ..CheckConfig::default()
                },
            );
            assert!(
                rep.findings.iter().any(|f| matches!(
                    f.kind,
                    FindingKind::ResourceLeak {
                        res,
                        expected_tokens: 1,
                        actual_tokens: 2
                    } if res == sem
                )),
                "PN008 must catch excess tokens (buf[p] > p.initial) on ResourcePool: {:?}",
                rep.findings
            );
            assert!(
                rep.findings.iter().any(|f| matches!(
                    f.kind,
                    FindingKind::ResourceLeak {
                        res,
                        expected_tokens: 0,
                        actual_tokens: 1
                    } if res == mtx
                )),
                "PN008 must catch leaked HeldGuard > 0 at clean termination: {:?}",
                rep.findings
            );
        }
    }
}
