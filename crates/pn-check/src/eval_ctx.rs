//! Precomputed evaluation context and atomic-proposition oracle over `CsrStateGraph`.
//!
//! # Responsibilities
//! - Precomputes global state bitsets (`deadlocked`, `all_finished`, `co_enabled_race`,
//!   `sync_lock_at_await`, `double_lock_state`) and event lists (`double_lock_events`,
//!   `over_release_events`, `race_events`, `sync_lock_await_events`, `cancel_safety_events`,
//!   `blocking_in_async_events`) in a single pass plus a bounded multi-path `(state, held_locks)`
//!   BFS over the CSR state graph.
//! - Provides exact path-faithful lock replay ([`EvalContext::held_locks_along_path`]) so
//!   diagnostics such as `PN009` (`OrphanedTask`) report locks actually held along their
//!   emitted witness path rather than over-approximated path-merged `held_locks[s]`.
//! - Evaluates state and step atomic propositions consistently across CTL (`eval_state_atom`)
//!   and SE-LTL/ptLTL (`eval_state_atom_single`, `eval_atom_at_step`), including per-unit
//!   existential `UnitFinished` evaluation over both `FuncEnd(u)` and `UnwindSink`.
//! - Collects spec-referenced places and transitions ([`collect_spec_observables`]) so
//!   structural reduction and POR never eliminate custom-spec observables.

use std::collections::VecDeque;

use fixedbitset::FixedBitSet;
use pn_engine::CsrStateGraph;
use pn_ir::{
    CompiledNet, DiagnosticDb, ExecUnitId, NetArcKind, PlaceId, PlaceRoleKind, ResourceId,
    SemanticAction, SharedAccessEvent, Spur, TransId, UncommittedEffectKind,
};
use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;

use crate::ast::{
    AtomPred, CtlFormula, FairnessConstraint, LtlFormula, PlaceRef, ResRef, SpecFormula, TransFilter,
    UnitRef,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct HeldLockEntry {
    pub unit: ExecUnitId,
    pub res: ResourceId,
    pub count: u16,
    pub is_write: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DoubleLockEvent {
    pub state: u32,
    pub trans: TransId,
    pub target_state: u32,
    pub unit: ExecUnitId,
    pub res: ResourceId,
    /// Exact path from `graph.initial` to `state` along which `unit` holds `res`.
    pub witness_prefix: Vec<(u32, TransId, u32)>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CoEnabledRaceEvent {
    pub state: u32,
    pub trans1: TransId,
    pub trans2: TransId,
    pub unit1: ExecUnitId,
    pub unit2: ExecUnitId,
    pub ev1: SharedAccessEvent,
    pub ev2: SharedAccessEvent,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SyncLockAwaitEvent {
    pub state: u32,
    pub trans: TransId,
    pub target_state: u32,
    pub unit: ExecUnitId,
    pub res: ResourceId,
    /// Exact path from `graph.initial` to `state` along which `unit` holds sync lock `res`.
    pub witness_prefix: Vec<(u32, TransId, u32)>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CancelSafetyEvent {
    pub state: u32,
    pub trans: TransId,
    pub target_state: u32,
    pub cancelled_unit: ExecUnitId,
    pub effect_place: PlaceId,
    pub site: u32,
    pub effect_kind: UncommittedEffectKind,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OverReleaseEvent {
    pub state: u32,
    pub trans: TransId,
    pub target_state: u32,
    pub unit: ExecUnitId,
    pub res: ResourceId,
    /// Exact path from `graph.initial` to `state` along which `unit` does not hold `res`.
    pub witness_prefix: Vec<(u32, TransId, u32)>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BlockingInAsyncEvent {
    pub state: u32,
    pub trans: TransId,
    pub target_state: u32,
    pub unit: ExecUnitId,
    pub api_name: Spur,
}

/// Precomputed state & edge lookup tables over `(CompiledNet, DiagnosticDb, CsrStateGraph)`.
pub struct EvalContext<'a> {
    pub net: &'a CompiledNet,
    pub db: &'a DiagnosticDb,
    pub graph: &'a CsrStateGraph,
    pub num_states: usize,

    pub deadlocked: FixedBitSet,
    pub all_finished: FixedBitSet,
    pub co_enabled_race: FixedBitSet,
    pub sync_lock_at_await: FixedBitSet,
    pub double_lock_state: FixedBitSet,

    pub held_locks: Vec<SmallVec<[HeldLockEntry; 4]>>,
    pub double_lock_events: Vec<DoubleLockEvent>,
    pub over_release_events: Vec<OverReleaseEvent>,
    pub race_events: Vec<CoEnabledRaceEvent>,
    pub sync_lock_await_events: Vec<SyncLockAwaitEvent>,
    pub cancel_safety_events: Vec<CancelSafetyEvent>,
    pub blocking_in_async_events: Vec<BlockingInAsyncEvent>,

    unit_places: FxHashMap<ExecUnitId, Vec<PlaceId>>,
    unit_terminal_places: FxHashMap<ExecUnitId, Vec<PlaceId>>,
    unwind_places: Vec<PlaceId>,
    unwound_units: Vec<SmallVec<[ExecUnitId; 2]>>,
    held_guard_pairs: FxHashSet<(ExecUnitId, ResourceId)>,
    contend_places: FxHashMap<(ExecUnitId, ResourceId), Vec<PlaceId>>,
    park_places: FxHashMap<(ExecUnitId, ResourceId), Vec<PlaceId>>,
}

impl<'a> EvalContext<'a> {
    pub fn new(net: &'a CompiledNet, db: &'a DiagnosticDb, graph: &'a CsrStateGraph) -> Self {
        let num_states = graph.state_count();
        let mut deadlocked = FixedBitSet::with_capacity(num_states);
        let mut all_finished = FixedBitSet::with_capacity(num_states);
        let mut co_enabled_race = FixedBitSet::with_capacity(num_states);
        let mut sync_lock_at_await = FixedBitSet::with_capacity(num_states);
        let mut double_lock_state = FixedBitSet::with_capacity(num_states);

        let mut unit_places: FxHashMap<ExecUnitId, Vec<PlaceId>> = FxHashMap::default();
        let mut unit_terminal_places: FxHashMap<ExecUnitId, Vec<PlaceId>> = FxHashMap::default();
        let mut unwind_places: Vec<PlaceId> = Vec::new();
        let mut contend_places: FxHashMap<(ExecUnitId, ResourceId), Vec<PlaceId>> =
            FxHashMap::default();
        let mut park_places: FxHashMap<(ExecUnitId, ResourceId), Vec<PlaceId>> =
            FxHashMap::default();
        let mut held_guard_pairs: FxHashSet<(ExecUnitId, ResourceId)> = FxHashSet::default();
        let mut uncommitted_effects: FxHashMap<
            ExecUnitId,
            Vec<(PlaceId, u32, UncommittedEffectKind)>,
        > = FxHashMap::default();

        for p in &net.places {
            match p.role {
                PlaceRoleKind::FuncStart(u) | PlaceRoleKind::Control(u) => {
                    unit_places.entry(u).or_default().push(p.id);
                }
                PlaceRoleKind::FuncEnd(u) => {
                    unit_terminal_places.entry(u).or_default().push(p.id);
                }
                PlaceRoleKind::UnwindSink => {
                    unwind_places.push(p.id);
                }
                PlaceRoleKind::ContendWait { unit, res } => {
                    unit_places.entry(unit).or_default().push(p.id);
                    contend_places.entry((unit, res)).or_default().push(p.id);
                }
                PlaceRoleKind::ParkWait { unit, res } => {
                    unit_places.entry(unit).or_default().push(p.id);
                    park_places.entry((unit, res)).or_default().push(p.id);
                }
                PlaceRoleKind::HeldGuard { unit, res } => {
                    held_guard_pairs.insert((unit, res));
                }
                PlaceRoleKind::UncommittedEffect { unit, site, kind } => {
                    uncommitted_effects
                        .entry(unit)
                        .or_default()
                        .push((p.id, site, kind));
                }
                _ => {}
            }
        }

        // Propagate per-state `unwound_units` so `UnitFinished(u)` recognizes units that
        // terminated via `UnwindSink` without misclassifying unspawned sibling units.
        let mut unwound_units: Vec<SmallVec<[ExecUnitId; 2]>> = vec![SmallVec::new(); num_states];
        if !unwind_places.is_empty() && num_states > 0 {
            let unwind_set: FxHashSet<PlaceId> = unwind_places.iter().copied().collect();
            let mut trans_unwinds: Vec<SmallVec<[ExecUnitId; 2]>> =
                vec![SmallVec::new(); net.transitions.len()];
            let mut any_unwind_trans = false;
            for t in &net.transitions {
                let outputs_to_unwind = net
                    .arcs_of_trans(t.id)
                    .any(|a| matches!(a.kind, NetArcKind::Output(_)) && unwind_set.contains(&a.place));
                if !outputs_to_unwind {
                    continue;
                }
                let slot = &mut trans_unwinds[t.id.index()];
                if let Some(u) = t.unit
                    && !slot.contains(&u)
                {
                    slot.push(u);
                }
                if let Some(u) = t.action.unit()
                    && !slot.contains(&u)
                {
                    slot.push(u);
                }
                for a in net.arcs_of_trans(t.id) {
                    if matches!(a.kind, NetArcKind::Input(_))
                        && let Some(u) = net.places[a.place.index()].role.exec_unit()
                        && !slot.contains(&u)
                    {
                        slot.push(u);
                    }
                }
                if !slot.is_empty() {
                    any_unwind_trans = true;
                }
            }

            if any_unwind_trans {
                let mut uq = VecDeque::new();
                let mut seen_state = FixedBitSet::with_capacity(num_states);
                seen_state.insert(graph.initial as usize);
                uq.push_back(graph.initial);
                while let Some(s) = uq.pop_front() {
                    let cur = unwound_units[s as usize].clone();
                    for (d, tid) in graph.out_edges(s) {
                        let du = d as usize;
                        let mut changed = false;
                        for &u in cur.iter().chain(trans_unwinds[tid.index()].iter()) {
                            if !unwound_units[du].contains(&u) {
                                unwound_units[du].push(u);
                                changed = true;
                            }
                        }
                        if !seen_state.contains(du) || changed {
                            seen_state.insert(du);
                            uq.push_back(d);
                        }
                    }
                }
            }
        }

        // Single pass over states for deadlocked / all_finished / co-enabled SharedMem races.
        let mut buf = vec![0u16; graph.layout.num_places];
        let mut race_events = Vec::new();
        for s in 0..num_states {
            let su = s as u32;
            graph.states[s].unpack_into(&graph.layout, &mut buf);
            if graph.is_blocked(su) {
                if net.is_deadlock_marking(&buf) {
                    deadlocked.insert(s);
                }
            }
            if net.all_units_finished(&buf) {
                all_finished.insert(s);
            }

            // Collect outgoing SharedMem actions to find co-enabled conflicts.
            let mut shm_out: SmallVec<[(TransId, ExecUnitId, &[SharedAccessEvent]); 4]> =
                SmallVec::new();
            for (_, tid) in graph.out_edges(su) {
                let tm = &net.transitions[tid.index()];
                if let SemanticAction::SharedMem(events) = &tm.action
                    && let Some(unit) = tm.unit
                    && !events.is_empty()
                {
                    shm_out.push((tid, unit, events.as_slice()));
                }
            }
            if shm_out.len() >= 2 {
                for i in 0..shm_out.len() {
                    let (t1, u1, evs1) = shm_out[i];
                    for j in (i + 1)..shm_out.len() {
                        let (t2, u2, evs2) = shm_out[j];
                        if u1 == u2 {
                            continue;
                        }
                        for &e1 in evs1 {
                            for &e2 in evs2 {
                                if e1.res == e2.res && (e1.is_write || e2.is_write) {
                                    co_enabled_race.insert(s);
                                    race_events.push(CoEnabledRaceEvent {
                                        state: su,
                                        trans1: t1,
                                        trans2: t2,
                                        unit1: u1,
                                        unit2: u2,
                                        ev1: e1,
                                        ev2: e2,
                                    });
                                }
                            }
                        }
                    }
                }
            }
        }

        // Multi-path BFS lock-ownership propagation over `(state, held_locks)` product nodes so
        // alternative paths merging at `d` with distinct lock sets never mask `DoubleLock` (`PN004`)
        // or `SyncLockAcrossAwait` (`PN040`) (`FN-C2`). Bounded per state to avoid blowup on
        // malformed lock-reentry cycles while preserving exact witness prefixes.
        const MAX_HELD_SETS_PER_STATE: usize = 16;
        struct HeldNode {
            state: u32,
            held: SmallVec<[HeldLockEntry; 4]>,
            parent: Option<(usize, TransId)>,
        }
        fn reconstruct_prefix(nodes: &[HeldNode], mut idx: usize) -> Vec<(u32, TransId, u32)> {
            let mut path = Vec::new();
            while let Some((pidx, tid)) = nodes[idx].parent {
                path.push((nodes[pidx].state, tid, nodes[idx].state));
                idx = pidx;
            }
            path.reverse();
            path
        }

        let mut held_locks: Vec<SmallVec<[HeldLockEntry; 4]>> = vec![SmallVec::new(); num_states];
        let mut seen_held_by_state: Vec<SmallVec<[SmallVec<[HeldLockEntry; 4]>; 2]>> =
            vec![SmallVec::new(); num_states];
        let mut state_events_checked = FixedBitSet::with_capacity(num_states);
        let mut nodes: Vec<HeldNode> = Vec::with_capacity(num_states);
        let mut queue: VecDeque<usize> = VecDeque::new();
        if num_states > 0 {
            let init = graph.initial;
            seen_held_by_state[init as usize].push(SmallVec::new());
            nodes.push(HeldNode {
                state: init,
                held: SmallVec::new(),
                parent: None,
            });
            queue.push_back(0);
        }

        let mut double_lock_events = Vec::new();
        let mut over_release_events = Vec::new();
        let mut sync_lock_await_events = Vec::new();
        let mut cancel_safety_events = Vec::new();
        let mut blocking_in_async_events = Vec::new();
        let mut seen_double_lock: rustc_hash::FxHashSet<(u32, TransId, ExecUnitId, ResourceId)> =
            rustc_hash::FxHashSet::default();
        let mut seen_over_release: rustc_hash::FxHashSet<(u32, TransId, ExecUnitId, ResourceId)> =
            rustc_hash::FxHashSet::default();
        let mut seen_sync_await: rustc_hash::FxHashSet<(u32, TransId, ExecUnitId, ResourceId)> =
            rustc_hash::FxHashSet::default();

        while let Some(node_idx) = queue.pop_front() {
            let s = nodes[node_idx].state;
            let cur_held = nodes[node_idx].held.clone();
            let first_visit_of_state = !state_events_checked.contains(s as usize);
            if first_visit_of_state {
                state_events_checked.insert(s as usize);
            }

            for (d, tid) in graph.out_edges(s) {
                let action = &net.transitions[tid.index()].action;
                match action {
                    SemanticAction::AcquireTry {
                        unit,
                        res,
                        is_write,
                    }
                    | SemanticAction::AcquireEnter {
                        unit,
                        res,
                        is_write,
                    } => {
                        if let Some(existing) = cur_held
                            .iter()
                            .find(|e| e.unit == *unit && e.res == *res && e.count > 0)
                        {
                            let is_lock = db
                                .resource(*res)
                                .map(|r| r.kind.is_lock())
                                .unwrap_or(false);
                            let conflicts = match db.resource(*res).map(|r| r.kind) {
                                Some(pn_ir::ResourceKind::SyncRwLock { .. })
                                | Some(pn_ir::ResourceKind::AsyncRwLock { .. }) => {
                                    *is_write || existing.is_write
                                }
                                _ => true,
                            };
                            if is_lock
                                && conflicts
                                && !db.is_summary_resource(*res)
                                && seen_double_lock.insert((s, tid, *unit, *res))
                            {
                                double_lock_state.insert(s as usize);
                                double_lock_events.push(DoubleLockEvent {
                                    state: s,
                                    trans: tid,
                                    target_state: d,
                                    unit: *unit,
                                    res: *res,
                                    witness_prefix: reconstruct_prefix(&nodes, node_idx),
                                });
                            }
                        }
                    }
                    SemanticAction::Release { unit, res, .. } => {
                        let is_lock = db
                            .resource(*res)
                            .map(|r| r.kind.is_lock())
                            .unwrap_or(false);
                        let held = cur_held
                            .iter()
                            .any(|e| e.unit == *unit && e.res == *res && e.count > 0);
                        if is_lock
                            && !held
                            && !db.is_summary_resource(*res)
                            && seen_over_release.insert((s, tid, *unit, *res))
                        {
                            over_release_events.push(OverReleaseEvent {
                                state: s,
                                trans: tid,
                                target_state: d,
                                unit: *unit,
                                res: *res,
                                witness_prefix: reconstruct_prefix(&nodes, node_idx),
                            });
                        }
                    }
                    SemanticAction::SuspendAwait { unit }
                    | SemanticAction::TimerWait { unit, .. } => {
                        for entry in &cur_held {
                            if entry.unit == *unit
                                && entry.count > 0
                                && db
                                    .resource(entry.res)
                                    .map(|r| r.kind.is_sync_blocking_lock())
                                    .unwrap_or(false)
                                && seen_sync_await.insert((s, tid, *unit, entry.res))
                            {
                                sync_lock_at_await.insert(s as usize);
                                sync_lock_await_events.push(SyncLockAwaitEvent {
                                    state: s,
                                    trans: tid,
                                    target_state: d,
                                    unit: *unit,
                                    res: entry.res,
                                    witness_prefix: reconstruct_prefix(&nodes, node_idx),
                                });
                            }
                        }
                    }
                    SemanticAction::SelectWinCancel {
                        cancelled_units, ..
                    } if first_visit_of_state
                        && !cancelled_units.is_empty()
                        && !uncommitted_effects.is_empty() =>
                    {
                        let toks = graph.state_tokens(s);
                        for &cu in cancelled_units {
                            if let Some(places) = uncommitted_effects.get(&cu) {
                                for &(ep, site, effect_kind) in places {
                                    if toks.get(ep.index()).copied().unwrap_or(0) > 0 {
                                        cancel_safety_events.push(CancelSafetyEvent {
                                            state: s,
                                            trans: tid,
                                            target_state: d,
                                            cancelled_unit: cu,
                                            effect_place: ep,
                                            site,
                                            effect_kind,
                                        });
                                    }
                                }
                            }
                        }
                    }
                    SemanticAction::BlockingSyscall { unit, api_name } if first_visit_of_state => {
                        if db.exec_unit(*unit).is_some_and(|u| {
                            matches!(u.kind, pn_ir::ExecUnitKind::AsyncTask)
                        }) {
                            blocking_in_async_events.push(BlockingInAsyncEvent {
                                state: s,
                                trans: tid,
                                target_state: d,
                                unit: *unit,
                                api_name: *api_name,
                            });
                        }
                    }
                    _ => {}
                }

                let next_held = apply_lock_action(&cur_held, action, &held_guard_pairs);
                merge_held_locks(&mut held_locks[d as usize], &next_held);
                let bucket = &mut seen_held_by_state[d as usize];
                if bucket.len() < MAX_HELD_SETS_PER_STATE && !bucket.contains(&next_held) {
                    bucket.push(next_held.clone());
                    let next_idx = nodes.len();
                    nodes.push(HeldNode {
                        state: d,
                        held: next_held,
                        parent: Some((node_idx, tid)),
                    });
                    queue.push_back(next_idx);
                }
            }
        }

        Self {
            net,
            db,
            graph,
            num_states,
            deadlocked,
            all_finished,
            co_enabled_race,
            sync_lock_at_await,
            double_lock_state,
            held_locks,
            double_lock_events,
            over_release_events,
            race_events,
            sync_lock_await_events,
            cancel_safety_events,
            blocking_in_async_events,
            unit_places,
            unit_terminal_places,
            unwind_places,
            unwound_units,
            held_guard_pairs,
            contend_places,
            park_places,
        }
    }

    /// Replays `apply_lock_action` along an exact execution `path` starting from an empty
    /// lock set, returning the exact locks held at the end of `path` without path-merging
    /// across alternative routes reaching the same state.
    pub fn held_locks_along_path(
        &self,
        path: &[(u32, TransId, u32)],
    ) -> SmallVec<[HeldLockEntry; 4]> {
        let mut held: SmallVec<[HeldLockEntry; 4]> = SmallVec::new();
        for &(_, tid, _) in path {
            if let Some(tm) = self.net.transitions.get(tid.index()) {
                held = apply_lock_action(&held, &tm.action, &self.held_guard_pairs);
            }
        }
        held
    }

    /// Returns `true` iff execution unit `unit` has no active control/wait tokens in `buf`
    /// and holds a terminal token in `FuncEnd(unit)` or unwound into `UnwindSink`.
    fn is_unit_finished_in_buf(&self, unit: ExecUnitId, state: usize, buf: &[u16]) -> bool {
        let is_active = self
            .unit_places
            .get(&unit)
            .is_some_and(|ps| ps.iter().any(|&p| buf[p.index()] > 0));
        if is_active {
            return false;
        }
        let at_func_end = self
            .unit_terminal_places
            .get(&unit)
            .is_some_and(|ps| ps.iter().any(|&p| buf[p.index()] > 0));
        if at_func_end {
            return true;
        }
        self.unwound_units[state].contains(&unit)
            && self.unwind_places.iter().any(|&p| buf[p.index()] > 0)
    }

    /// Single-state equivalent of [`Self::is_unit_finished_in_buf`] without unpacking all places.
    fn is_unit_finished_at_state(&self, unit: ExecUnitId, state: usize) -> bool {
        let marking = &self.graph.states[state];
        let is_active = self.unit_places.get(&unit).is_some_and(|ps| {
            ps.iter()
                .any(|&p| marking.tokens(&self.graph.layout, p) > 0)
        });
        if is_active {
            return false;
        }
        let at_func_end = self.unit_terminal_places.get(&unit).is_some_and(|ps| {
            ps.iter()
                .any(|&p| marking.tokens(&self.graph.layout, p) > 0)
        });
        if at_func_end {
            return true;
        }
        self.unwound_units[state].contains(&unit)
            && self
                .unwind_places
                .iter()
                .any(|&p| marking.tokens(&self.graph.layout, p) > 0)
    }

    pub fn resolve_unit(&self, uref: &UnitRef) -> Vec<ExecUnitId> {
        resolve_unit_on_db(self.db, uref)
    }

    pub fn resolve_res(&self, rref: &ResRef) -> Vec<ResourceId> {
        resolve_res_on_db(self.db, rref)
    }

    pub fn resolve_places(&self, pref: &PlaceRef) -> Vec<PlaceId> {
        resolve_places_on_net(self.net, pref)
    }

    pub fn unit_active_places(&self, unit: ExecUnitId) -> &[PlaceId] {
        self.unit_places.get(&unit).map_or(&[], Vec::as_slice)
    }

    pub fn unit_terminal_places_of(&self, unit: ExecUnitId) -> &[PlaceId] {
        self.unit_terminal_places
            .get(&unit)
            .map_or(&[], Vec::as_slice)
    }

    pub fn matches_trans(&self, tid: TransId, filter: &TransFilter) -> bool {
        matches_trans_on_net(self.net, self.db, tid, filter)
    }

    /// Evaluates a state-only `AtomPred` over all states in the CSR graph into a `FixedBitSet`.
    /// Edge atoms (`Fired` / `Stepped`) return an empty bitset here; edge-capable checkers
    /// (`SE-LTL` / `ptLTL`) evaluate them against the step transition.
    pub fn eval_state_atom(&self, atom: &AtomPred) -> FixedBitSet {
        let n = self.num_states;
        let mut bs = FixedBitSet::with_capacity(n);
        match atom {
            AtomPred::True => bs.insert_range(..),
            AtomPred::False => {}
            AtomPred::Deadlocked => return self.deadlocked.clone(),
            AtomPred::AllFinished => return self.all_finished.clone(),
            AtomPred::CoEnabledRace => return self.co_enabled_race.clone(),
            AtomPred::SyncLockAtAwait => return self.sync_lock_at_await.clone(),
            AtomPred::DoubleLock => return self.double_lock_state.clone(),
            AtomPred::Fired(_) | AtomPred::Stepped(_) => {}
            AtomPred::Enabled(filter) => {
                let matching: FixedBitSet = {
                    let mut m = FixedBitSet::with_capacity(self.net.transitions.len());
                    for t in &self.net.transitions {
                        if self.matches_trans(t.id, filter) {
                            m.insert(t.id.index());
                        }
                    }
                    m
                };
                for s in 0..n {
                    for (_, tid) in self.graph.out_edges(s as u32) {
                        if matching.contains(tid.index()) {
                            bs.insert(s);
                            break;
                        }
                    }
                }
            }
            AtomPred::PlaceCard { place, op, value } => {
                let places = self.resolve_places(place);
                if places.is_empty() {
                    return bs;
                }
                let mut buf = vec![0u16; self.graph.layout.num_places];
                for s in 0..n {
                    self.graph.states[s].unpack_into(&self.graph.layout, &mut buf);
                    if places.iter().any(|&p| op.eval(buf[p.index()], *value)) {
                        bs.insert(s);
                    }
                }
            }
            AtomPred::UnitActive(uref) => {
                let units = self.resolve_unit(uref);
                let places: Vec<PlaceId> = units
                    .iter()
                    .filter_map(|u| self.unit_places.get(u))
                    .flatten()
                    .copied()
                    .collect();
                let mut buf = vec![0u16; self.graph.layout.num_places];
                for s in 0..n {
                    self.graph.states[s].unpack_into(&self.graph.layout, &mut buf);
                    if places.iter().any(|&p| buf[p.index()] > 0) {
                        bs.insert(s);
                    }
                }
            }
            AtomPred::UnitFinished(uref) => {
                let units = self.resolve_unit(uref);
                if units.is_empty() {
                    return bs;
                }
                let mut buf = vec![0u16; self.graph.layout.num_places];
                for s in 0..n {
                    self.graph.states[s].unpack_into(&self.graph.layout, &mut buf);
                    if units
                        .iter()
                        .any(|&u| self.is_unit_finished_in_buf(u, s, &buf))
                    {
                        bs.insert(s);
                    }
                }
            }
            AtomPred::Holds { unit, res } => {
                let units = self.resolve_unit(unit);
                let ress = self.resolve_res(res);
                for s in 0..n {
                    if self.held_locks[s].iter().any(|e| {
                        e.count > 0 && units.contains(&e.unit) && ress.contains(&e.res)
                    }) {
                        bs.insert(s);
                    }
                }
            }
            AtomPred::Contends { unit, res } => {
                let places = collect_pair_places(&self.contend_places, &self.resolve_unit(unit), &self.resolve_res(res));
                mark_any_place_gt0(self.graph, &places, &mut bs);
            }
            AtomPred::Waiting { unit, res } => {
                let places = collect_pair_places(&self.park_places, &self.resolve_unit(unit), &self.resolve_res(res));
                mark_any_place_gt0(self.graph, &places, &mut bs);
            }
        }
        bs
    }

    #[inline]
    pub fn eval_atom_at_step(&self, atom: &AtomPred, state: u32, fired_trans: Option<TransId>) -> bool {
        match atom {
            AtomPred::Fired(filter) | AtomPred::Stepped(filter) => {
                fired_trans.is_some_and(|tid| self.matches_trans(tid, filter))
            }
            _ => self.eval_state_atom_single(atom, state),
        }
    }

    /// Evaluates a single state `s` without allocating an N-bit vector when checking single steps.
    pub fn eval_state_atom_single(&self, atom: &AtomPred, s: u32) -> bool {
        let su = s as usize;
        match atom {
            AtomPred::True => true,
            AtomPred::False => false,
            AtomPred::Deadlocked => self.deadlocked.contains(su),
            AtomPred::AllFinished => self.all_finished.contains(su),
            AtomPred::CoEnabledRace => self.co_enabled_race.contains(su),
            AtomPred::SyncLockAtAwait => self.sync_lock_at_await.contains(su),
            AtomPred::DoubleLock => self.double_lock_state.contains(su),
            AtomPred::Fired(_) | AtomPred::Stepped(_) => false,
            AtomPred::Enabled(filter) => self
                .graph
                .out_edges(s)
                .any(|(_, tid)| self.matches_trans(tid, filter)),
            AtomPred::PlaceCard { place, op, value } => {
                let places = self.resolve_places(place);
                places.iter().any(|&p| op.eval(self.graph.states[su].tokens(&self.graph.layout, p), *value))
            }
            AtomPred::UnitActive(uref) => self.resolve_unit(uref).iter().any(|u| {
                self.unit_places.get(u).is_some_and(|ps| {
                    ps.iter()
                        .any(|&p| self.graph.states[su].tokens(&self.graph.layout, p) > 0)
                })
            }),
            AtomPred::UnitFinished(uref) => {
                let units = self.resolve_unit(uref);
                units
                    .iter()
                    .any(|&u| self.is_unit_finished_at_state(u, su))
            }
            AtomPred::Holds { unit, res } => {
                let units = self.resolve_unit(unit);
                let ress = self.resolve_res(res);
                self.held_locks[su]
                    .iter()
                    .any(|e| e.count > 0 && units.contains(&e.unit) && ress.contains(&e.res))
            }
            AtomPred::Contends { unit, res } => {
                let places = collect_pair_places(
                    &self.contend_places,
                    &self.resolve_unit(unit),
                    &self.resolve_res(res),
                );
                places
                    .iter()
                    .any(|&p| self.graph.states[su].tokens(&self.graph.layout, p) > 0)
            }
            AtomPred::Waiting { unit, res } => {
                let places = collect_pair_places(
                    &self.park_places,
                    &self.resolve_unit(unit),
                    &self.resolve_res(res),
                );
                places
                    .iter()
                    .any(|&p| self.graph.states[su].tokens(&self.graph.layout, p) > 0)
            }
        }
    }
}

fn collect_pair_places(
    map: &FxHashMap<(ExecUnitId, ResourceId), Vec<PlaceId>>,
    units: &[ExecUnitId],
    ress: &[ResourceId],
) -> Vec<PlaceId> {
    let mut out = Vec::new();
    for &u in units {
        for &r in ress {
            if let Some(ps) = map.get(&(u, r)) {
                out.extend_from_slice(ps);
            }
        }
    }
    out
}

fn mark_any_place_gt0(graph: &CsrStateGraph, places: &[PlaceId], out: &mut FixedBitSet) {
    if places.is_empty() {
        return;
    }
    let mut buf = vec![0u16; graph.layout.num_places];
    for s in 0..graph.state_count() {
        graph.states[s].unpack_into(&graph.layout, &mut buf);
        if places.iter().any(|&p| buf[p.index()] > 0) {
            out.insert(s);
        }
    }
}

fn apply_lock_action(
    cur: &SmallVec<[HeldLockEntry; 4]>,
    action: &SemanticAction,
    held_guard_pairs: &rustc_hash::FxHashSet<(ExecUnitId, ResourceId)>,
) -> SmallVec<[HeldLockEntry; 4]> {
    let mut next = cur.clone();
    match action {
        SemanticAction::AcquireEnter {
            unit,
            res,
            is_write,
        } => {
            if let Some(entry) = next.iter_mut().find(|e| e.unit == *unit && e.res == *res) {
                entry.count = entry.count.saturating_add(1);
                entry.is_write |= *is_write;
            } else {
                next.push(HeldLockEntry {
                    unit: *unit,
                    res: *res,
                    count: 1,
                    is_write: *is_write,
                });
            }
        }
        SemanticAction::Release { unit, res, .. } => {
            if let Some(pos) = next.iter().position(|e| e.unit == *unit && e.res == *res) {
                if next[pos].count > 1 {
                    next[pos].count -= 1;
                } else {
                    next.swap_remove(pos);
                }
            }
        }
        SemanticAction::SelectWinCancel {
            cancelled_units, ..
        } => {
            // Retain locks with explicit `HeldGuard` places because the cancellation drop
            // chain immediately following `SelectWinCancel` emits explicit `Release` transitions.
            next.retain(|e| {
                !cancelled_units.contains(&e.unit)
                    || held_guard_pairs.contains(&(e.unit, e.res))
            });
        }
        _ => {}
    }
    next.sort_unstable_by_key(|e| (e.unit, e.res));
    next
}

fn merge_held_locks(
    target: &mut SmallVec<[HeldLockEntry; 4]>,
    incoming: &SmallVec<[HeldLockEntry; 4]>,
) {
    for &inc in incoming {
        if let Some(existing) = target
            .iter_mut()
            .find(|e| e.unit == inc.unit && e.res == inc.res)
        {
            existing.count = existing.count.max(inc.count);
            existing.is_write |= inc.is_write;
        } else {
            target.push(inc);
        }
    }
}

pub fn resolve_unit_on_db(db: &DiagnosticDb, uref: &UnitRef) -> Vec<ExecUnitId> {
    match uref {
        UnitRef::Id(id) => {
            let uid = ExecUnitId(*id);
            if db.exec_unit(uid).is_some() {
                vec![uid]
            } else {
                Vec::new()
            }
        }
        UnitRef::Name(pat) => db
            .exec_units()
            .iter()
            .filter(|u| u.name == *pat || u.name.contains(pat.as_str()))
            .map(|u| u.id)
            .collect(),
    }
}

pub fn resolve_res_on_db(db: &DiagnosticDb, rref: &ResRef) -> Vec<ResourceId> {
    match rref {
        ResRef::Id(id) => {
            let rid = ResourceId(*id);
            if db.resource(rid).is_some() {
                vec![rid]
            } else {
                Vec::new()
            }
        }
        ResRef::Name(pat) => db
            .resources()
            .iter()
            .filter(|r| r.display_name == *pat || r.display_name.contains(pat.as_str()))
            .map(|r| r.id)
            .collect(),
    }
}

pub fn resolve_places_on_net(net: &CompiledNet, pref: &PlaceRef) -> Vec<PlaceId> {
    match pref {
        PlaceRef::Id(id) => {
            if (*id as usize) < net.places.len() {
                vec![PlaceId(*id)]
            } else {
                Vec::new()
            }
        }
        PlaceRef::Name(pat) => net
            .places
            .iter()
            .filter(|p| p.name == *pat || p.name.contains(pat.as_str()))
            .map(|p| p.id)
            .collect(),
    }
}

pub fn matches_trans_on_net(
    net: &CompiledNet,
    db: &DiagnosticDb,
    tid: TransId,
    filter: &TransFilter,
) -> bool {
    let tm = &net.transitions[tid.index()];
    match filter {
        TransFilter::Any => true,
        TransFilter::Unit(uref) => {
            let Some(tu) = tm.unit else {
                return false;
            };
            resolve_unit_on_db(db, uref).contains(&tu)
        }
        TransFilter::Resource(rref) => {
            let candidates = resolve_res_on_db(db, rref);
            if let Some(r) = tm.action.resource() {
                candidates.contains(&r)
            } else if let SemanticAction::SharedMem(evs) = &tm.action {
                evs.iter().any(|e| candidates.contains(&e.res))
            } else {
                false
            }
        }
        TransFilter::Verb(v) => tm.action.short_verb() == v || tm.name == *v,
        TransFilter::TransId(id) => tid.0 == *id,
        TransFilter::And(a, b) => {
            matches_trans_on_net(net, db, tid, a) && matches_trans_on_net(net, db, tid, b)
        }
        TransFilter::Or(a, b) => {
            matches_trans_on_net(net, db, tid, a) || matches_trans_on_net(net, db, tid, b)
        }
        TransFilter::Not(a) => !matches_trans_on_net(net, db, tid, a),
    }
}

fn collect_atom_observables(
    net: &CompiledNet,
    db: &DiagnosticDb,
    atom: &AtomPred,
    places: &mut Vec<PlaceId>,
    trans: &mut Vec<TransId>,
) {
    match atom {
        AtomPred::PlaceCard { place, .. } => {
            for p in resolve_places_on_net(net, place) {
                places.push(p);
                for a in net.arcs_of_place(p) {
                    trans.push(a.trans);
                }
            }
        }
        AtomPred::UnitActive(uref) | AtomPred::UnitFinished(uref) => {
            let units = resolve_unit_on_db(db, uref);
            let is_finished = matches!(atom, AtomPred::UnitFinished(_));
            for p in &net.places {
                if p.role.exec_unit().is_some_and(|u| units.contains(&u))
                    || (is_finished && matches!(p.role, PlaceRoleKind::UnwindSink))
                {
                    places.push(p.id);
                    for a in net.arcs_of_place(p.id) {
                        trans.push(a.trans);
                    }
                }
            }
        }
        AtomPred::Holds { unit, res }
        | AtomPred::Contends { unit, res }
        | AtomPred::Waiting { unit, res } => {
            let units = resolve_unit_on_db(db, unit);
            let ress = resolve_res_on_db(db, res);
            for p in &net.places {
                if matches!(p.role, PlaceRoleKind::ContendWait { unit: u, res: r } | PlaceRoleKind::ParkWait { unit: u, res: r } if units.contains(&u) && ress.contains(&r))
                {
                    places.push(p.id);
                    for a in net.arcs_of_place(p.id) {
                        trans.push(a.trans);
                    }
                }
            }
            for t in &net.transitions {
                if t.unit.is_some_and(|u| units.contains(&u))
                    && t.action.resource().is_some_and(|r| ress.contains(&r))
                {
                    trans.push(t.id);
                }
            }
        }
        AtomPred::Enabled(filter) | AtomPred::Fired(filter) | AtomPred::Stepped(filter) => {
            for t in &net.transitions {
                if matches_trans_on_net(net, db, t.id, filter) {
                    trans.push(t.id);
                    for a in net.arcs_of_trans(t.id) {
                        places.push(a.place);
                    }
                }
            }
        }
        AtomPred::True
        | AtomPred::False
        | AtomPred::Deadlocked
        | AtomPred::AllFinished
        | AtomPred::CoEnabledRace
        | AtomPred::SyncLockAtAwait
        | AtomPred::DoubleLock => {}
    }
}

fn collect_ctl_observables(
    net: &CompiledNet,
    db: &DiagnosticDb,
    f: &CtlFormula,
    places: &mut Vec<PlaceId>,
    trans: &mut Vec<TransId>,
) {
    match f {
        CtlFormula::Atom(a) => collect_atom_observables(net, db, a, places, trans),
        CtlFormula::Not(x)
        | CtlFormula::EX(x)
        | CtlFormula::AX(x)
        | CtlFormula::EF(x)
        | CtlFormula::AF(x)
        | CtlFormula::EG(x)
        | CtlFormula::AG(x) => collect_ctl_observables(net, db, x, places, trans),
        CtlFormula::And(a, b)
        | CtlFormula::Or(a, b)
        | CtlFormula::Implies(a, b)
        | CtlFormula::EU(a, b)
        | CtlFormula::AU(a, b) => {
            collect_ctl_observables(net, db, a, places, trans);
            collect_ctl_observables(net, db, b, places, trans);
        }
    }
}

fn collect_ltl_observables(
    net: &CompiledNet,
    db: &DiagnosticDb,
    f: &LtlFormula,
    places: &mut Vec<PlaceId>,
    trans: &mut Vec<TransId>,
) {
    match f {
        LtlFormula::Atom(a) => collect_atom_observables(net, db, a, places, trans),
        LtlFormula::Not(x)
        | LtlFormula::X(x)
        | LtlFormula::F(x)
        | LtlFormula::G(x)
        | LtlFormula::Y(x)
        | LtlFormula::O(x)
        | LtlFormula::H(x) => collect_ltl_observables(net, db, x, places, trans),
        LtlFormula::And(a, b)
        | LtlFormula::Or(a, b)
        | LtlFormula::Implies(a, b)
        | LtlFormula::U(a, b)
        | LtlFormula::R(a, b)
        | LtlFormula::W(a, b)
        | LtlFormula::S(a, b) => {
            collect_ltl_observables(net, db, a, places, trans);
            collect_ltl_observables(net, db, b, places, trans);
        }
    }
}

/// Collects all places and transitions referenced by custom `specs` so neither
/// property-preserving reduction nor POR eliminates spec-observable behavior.
pub fn collect_spec_observables(
    net: &CompiledNet,
    db: &DiagnosticDb,
    specs: &[SpecFormula],
) -> (Vec<PlaceId>, Vec<TransId>) {
    let mut places = Vec::new();
    let mut trans = Vec::new();
    for sp in specs {
        match sp {
            SpecFormula::Invariant { pred, .. } => {
                collect_ctl_observables(net, db, pred, &mut places, &mut trans);
            }
            SpecFormula::Ctl {
                fairness, formula, ..
            } => {
                collect_ctl_observables(net, db, formula, &mut places, &mut trans);
                for fc in fairness {
                    match fc {
                        FairnessConstraint::Justice(j) => {
                            collect_ltl_observables(net, db, j, &mut places, &mut trans);
                        }
                        FairnessConstraint::Compassion { trigger, response } => {
                            collect_ltl_observables(net, db, trigger, &mut places, &mut trans);
                            collect_ltl_observables(net, db, response, &mut places, &mut trans);
                        }
                    }
                }
            }
            SpecFormula::Ltl {
                fairness, formula, ..
            } => {
                collect_ltl_observables(net, db, formula, &mut places, &mut trans);
                for fc in fairness {
                    match fc {
                        FairnessConstraint::Justice(j) => {
                            collect_ltl_observables(net, db, j, &mut places, &mut trans);
                        }
                        FairnessConstraint::Compassion { trigger, response } => {
                            collect_ltl_observables(net, db, trigger, &mut places, &mut trans);
                            collect_ltl_observables(net, db, response, &mut places, &mut trans);
                        }
                    }
                }
            }
        }
    }
    places.sort_unstable_by_key(|p| p.0);
    places.dedup();
    trans.sort_unstable_by_key(|t| t.0);
    trans.dedup();
    (places, trans)
}

#[cfg(test)]
mod tests {
    use super::*;
    use pn_engine::{PropertyPreservingReducer, VisibleSet};
    use pn_ir::{ExecUnitKind, NetBuilder, SourceAnchorId};

    #[test]
    fn collect_spec_observables_protects_spec_places_through_reduction() {
        let mut db = DiagnosticDb::new();
        let fn_main = db.intern("main");
        let u0 = db.add_exec_unit(
            ExecUnitKind::MainThread,
            "main".into(),
            fn_main,
            SourceAnchorId::NONE,
        );

        let mut nb = NetBuilder::new();
        let p0 = nb.add_place("bb0".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let p1 = nb.add_place("mid_obs".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let pend = nb.add_place("end".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);
        let t0 = nb.add_transition("step0".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        let t1 = nb.add_transition("step1".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        nb.add_input(p0, t0, 1);
        nb.add_output(t0, p1, 1);
        nb.add_input(p1, t1, 1);
        nb.add_output(t1, pend, 1);
        let net = nb.build();

        let spec = crate::dsl::parse_spec_named("keep_mid", "CTL: EF(place(mid_obs) == 1)").unwrap();
        let (obs_p, obs_t) = collect_spec_observables(&net, &db, &[spec]);
        assert!(obs_p.contains(&p1));

        let vis = VisibleSet::from_net(&net, &obs_p, &obs_t);
        let red = PropertyPreservingReducer::reduce(&net, &vis, false);
        assert!(
            red.net.places.iter().any(|p| p.name == "mid_obs"),
            "spec-referenced Control place must survive PropertyPreservingReducer"
        );
    }

    #[test]
    fn multipath_held_locks_detects_double_lock_and_sync_await_on_longer_path() {
        use crate::detectors::{CheckConfig, CheckMode, FindingKind, run_checks};
        use pn_engine::{ExploreConfig, explore};
        use pn_ir::ResourceKind;

        let mut db = DiagnosticDb::new();
        let fn_task = db.intern("async_task");
        let u0 = db.add_exec_unit(
            ExecUnitKind::AsyncTask,
            "async_task".into(),
            fn_task,
            SourceAnchorId::NONE,
        );
        let mtx = db.add_resource(
            "mu".into(),
            None,
            ResourceKind::SyncMutex,
            SourceAnchorId::NONE,
            1,
            1,
        );

        // Two branches converge at the SAME Petri net marking `p_merge`:
        // - Branch A (short, 1 step): does NOT acquire `mtx` (leaves `p_mtx` unchanged).
        // - Branch B (longer, 2 steps): acquires `mtx` via `AcquireEnter` (leaving `p_mtx`
        //   as a read-only/unconsumed pool or same marking via summary-style token reuse
        //   so the markings truly collide at `p_merge`, e.g. when another unit releases/re-adds
        //   or an abstraction merges states).
        // Here we model a classic state-merge scenario where `p_merge` is reached with identical
        // marking along a shorter lock-free path and a longer lock-holding path (e.g., via
        // an auxiliary mutex release by another unit or non-consuming acquire model).
        let mut nb = NetBuilder::new();
        let p_start = nb.add_place("start".into(), PlaceRoleKind::FuncStart(u0), 1, Some(1), SourceAnchorId::NONE);
        let p_b1 = nb.add_place("b1".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let p_merge = nb.add_place("merge".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let p_after_await = nb.add_place("after_await".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let p_end = nb.add_place("end".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);

        // Short lock-free path: start -> merge (1 step, visited FIRST by plain BFS!)
        let t_fast = nb.add_transition("fast_no_lock".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        nb.add_input(p_start, t_fast, 1);
        nb.add_output(t_fast, p_merge, 1);

        // Longer lock-holding path: start -> b1 -> merge (2 steps, visited SECOND!)
        let t_slow1 = nb.add_transition("slow_step".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        nb.add_input(p_start, t_slow1, 1);
        nb.add_output(t_slow1, p_b1, 1);

        let t_acq = nb.add_transition(
            "slow_acq".into(),
            Some(u0),
            SemanticAction::AcquireEnter {
                unit: u0,
                res: mtx,
                is_write: true,
            },
            SourceAnchorId::NONE,
        );
        nb.add_input(p_b1, t_acq, 1);
        nb.add_output(t_acq, p_merge, 1);

        // After merge: suspend at `.await` (triggers PN040 on Branch B) AND re-acquire `mtx` (triggers PN004 on Branch B)
        let t_await = nb.add_transition(
            "suspend_at_await".into(),
            Some(u0),
            SemanticAction::SuspendAwait { unit: u0 },
            SourceAnchorId::NONE,
        );
        nb.add_input(p_merge, t_await, 1);
        nb.add_output(t_await, p_after_await, 1);

        let t_reacq = nb.add_transition(
            "reacquire_mtx".into(),
            Some(u0),
            SemanticAction::AcquireTry {
                unit: u0,
                res: mtx,
                is_write: true,
            },
            SourceAnchorId::NONE,
        );
        nb.add_input(p_after_await, t_reacq, 1);
        nb.add_output(t_reacq, p_end, 1);

        let net = nb.build();
        let graph = explore(&net, &ExploreConfig::default(), &[]);
        let report = run_checks(
            &net,
            &db,
            &graph,
            &CheckConfig {
                modes: vec![CheckMode::Deadlock, CheckMode::Async],
                ..CheckConfig::default()
            },
        );

        let pn040 = report
            .findings
            .iter()
            .find(|f| matches!(f.kind, FindingKind::SyncLockAcrossAwait { .. }))
            .expect("multi-path held_locks must detect PN040 on longer lock-holding path");
        let pn040_trace = pn040.trace.as_ref().expect("PN040 witness trace");
        assert!(
            pn040_trace.steps.iter().any(|st| st.trans == t_acq),
            "PN040 witness trace must follow the lock-acquiring path, not the shorter lock-free path"
        );

        let pn004 = report
            .findings
            .iter()
            .find(|f| matches!(f.kind, FindingKind::DoubleLock { .. }))
            .expect("multi-path held_locks must detect PN004 on longer lock-holding path");
        let pn004_trace = pn004.trace.as_ref().expect("PN004 witness trace");
        assert!(
            pn004_trace.steps.iter().any(|st| st.trans == t_acq),
            "PN004 witness trace must follow the lock-acquiring path, not the shorter lock-free path"
        );
    }

    #[test]
    fn unit_finished_is_false_before_spawn_in_both_ctl_and_ltl() {
        use pn_engine::{ExploreConfig, explore};
        use pn_ir::{ExecUnitKind, NetBuilder};
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let f_child = db.intern("child");
        let u0 = db.add_exec_unit(
            ExecUnitKind::MainThread,
            "main".into(),
            f_main,
            SourceAnchorId::NONE,
        );
        let u1 = db.add_exec_unit(
            ExecUnitKind::OsThread,
            "child".into(),
            f_child,
            SourceAnchorId::NONE,
        );
        let mut nb = NetBuilder::new();
        let p_m0 = nb.add_place("m0".into(), PlaceRoleKind::FuncStart(u0), 1, Some(1), SourceAnchorId::NONE);
        let p_m1 = nb.add_place("m_end".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);
        let p_c0 = nb.add_place("c0".into(), PlaceRoleKind::FuncStart(u1), 0, Some(1), SourceAnchorId::NONE);
        let p_c1 = nb.add_place("c_end".into(), PlaceRoleKind::FuncEnd(u1), 0, Some(1), SourceAnchorId::NONE);

        let t_spawn = nb.add_transition(
            "spawn".into(),
            Some(u0),
            SemanticAction::Spawn { parent: u0, child: u1 },
            SourceAnchorId::NONE,
        );
        nb.add_input(p_m0, t_spawn, 1);
        nb.add_output(t_spawn, p_m1, 1);
        nb.add_output(t_spawn, p_c0, 1);

        let t_cdone = nb.add_transition(
            "cdone".into(),
            Some(u1),
            SemanticAction::FuncReturn { unit: u1 },
            SourceAnchorId::NONE,
        );
        nb.add_input(p_c0, t_cdone, 1);
        nb.add_output(t_cdone, p_c1, 1);

        let net = nb.build();
        let graph = explore(&net, &ExploreConfig::default(), &[]);
        let ctx = EvalContext::new(&net, &db, &graph);

        let atom = AtomPred::UnitFinished(UnitRef::Id(u1.0));
        let bs = ctx.eval_state_atom(&atom);
        for s in 0..graph.state_count() {
            assert_eq!(
                bs.contains(s),
                ctx.eval_state_atom_single(&atom, s as u32),
                "CTL and LTL evaluation of UnitFinished must match at state {s}"
            );
        }
        assert!(
            !bs.contains(graph.initial as usize),
            "unspawned child unit must NOT be considered finished at initial state"
        );
    }

    #[test]
    fn unit_finished_name_evaluates_per_unit_and_recognizes_unwind_sink() {
        use pn_engine::{ExploreConfig, explore};
        use pn_ir::{ExecUnitKind, NetBuilder};

        let mut db = DiagnosticDb::new();
        let f1 = db.intern("worker_a");
        let f2 = db.intern("worker_b");
        let f3 = db.intern("unspawned");
        let u1 = db.add_exec_unit(ExecUnitKind::OsThread, "worker_a".into(), f1, SourceAnchorId::NONE);
        let u2 = db.add_exec_unit(ExecUnitKind::OsThread, "worker_b".into(), f2, SourceAnchorId::NONE);
        let u3 = db.add_exec_unit(ExecUnitKind::OsThread, "unspawned".into(), f3, SourceAnchorId::NONE);

        let mut nb = NetBuilder::new();
        let w1_start = nb.add_place("w1_s".into(), PlaceRoleKind::FuncStart(u1), 1, Some(1), SourceAnchorId::NONE);
        let _w1_end = nb.add_place("w1_e".into(), PlaceRoleKind::FuncEnd(u1), 0, Some(1), SourceAnchorId::NONE);
        let w2_start = nb.add_place("w2_s".into(), PlaceRoleKind::FuncStart(u2), 1, Some(1), SourceAnchorId::NONE);
        let w2_end = nb.add_place("w2_e".into(), PlaceRoleKind::FuncEnd(u2), 0, Some(1), SourceAnchorId::NONE);
        let _w3_start = nb.add_place("w3_s".into(), PlaceRoleKind::FuncStart(u3), 0, Some(1), SourceAnchorId::NONE);
        let unwind_sink = nb.add_place("unwind_sink".into(), PlaceRoleKind::UnwindSink, 0, Some(1), SourceAnchorId::NONE);
        nb.unwind_sink = Some(unwind_sink);

        // worker_a panics to UnwindSink while worker_b remains active!
        let t_w1_panic = nb.add_transition(
            "w1_panic".into(),
            Some(u1),
            SemanticAction::UnwindPanic { unit: u1 },
            SourceAnchorId::NONE,
        );
        nb.add_input(w1_start, t_w1_panic, 1);
        nb.add_output(t_w1_panic, unwind_sink, 1);

        // worker_b finishes normally to FuncEnd.
        let t_w2_done = nb.add_transition(
            "w2_done".into(),
            Some(u2),
            SemanticAction::FuncReturn { unit: u2 },
            SourceAnchorId::NONE,
        );
        nb.add_input(w2_start, t_w2_done, 1);
        nb.add_output(t_w2_done, w2_end, 1);

        let net = nb.build();
        let graph = explore(&net, &ExploreConfig::default(), &[]);
        let ctx = EvalContext::new(&net, &db, &graph);

        let by_name = AtomPred::UnitFinished(UnitRef::Name("worker".into()));
        let by_u1 = AtomPred::UnitFinished(UnitRef::Id(u1.0));
        let by_u3 = AtomPred::UnitFinished(UnitRef::Id(u3.0));

        let bs_name = ctx.eval_state_atom(&by_name);
        let bs_u1 = ctx.eval_state_atom(&by_u1);
        let bs_u3 = ctx.eval_state_atom(&by_u3);

        // Find state where worker_a unwound while worker_b is still active.
        let s_u1_unwound = (0..graph.state_count())
            .find(|&s| {
                graph.states[s].tokens(&graph.layout, unwind_sink) > 0
                    && graph.states[s].tokens(&graph.layout, w2_start) > 0
            })
            .expect("expected state where worker_a unwound while worker_b is active");
        assert!(bs_u1.contains(s_u1_unwound), "unwound worker_a must satisfy UnitFinished");
        assert!(
            bs_name.contains(s_u1_unwound),
            "UnitFinished(Name(\"worker\")) must evaluate existentially per matched unit even while worker_b is active"
        );
        assert!(
            !bs_u3.contains(s_u1_unwound),
            "unspawned sibling unit must NOT become finished just because worker_a entered UnwindSink"
        );

        // Find state where worker_b finished normally while worker_a is still active.
        let s_u2_done = (0..graph.state_count())
            .find(|&s| {
                graph.states[s].tokens(&graph.layout, w2_end) > 0
                    && graph.states[s].tokens(&graph.layout, w1_start) > 0
            })
            .expect("expected state where worker_b finished while worker_a is active");
        assert!(
            bs_name.contains(s_u2_done),
            "UnitFinished(Name(\"worker\")) must be true when worker_b finished even while worker_a is active"
        );

        // Consistency check across all states between batch and single-state evaluation.
        for s in 0..graph.state_count() {
            for atom in [&by_name, &by_u1, &by_u3] {
                assert_eq!(
                    ctx.eval_state_atom(atom).contains(s),
                    ctx.eval_state_atom_single(atom, s as u32)
                );
            }
        }
    }
}
