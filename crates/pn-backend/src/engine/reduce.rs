//! Property-preserving Petri-net structural reduction (`PropertyPreservingReducer`).
//!
//! Reduces a [`CompiledNet`] prior to state-space exploration while preserving deadlock
//! reachability, branching-time CTL*, linear-time LTL, fairness, BSCC livelock, capacity
//! overflow events, and CEGAR predicate provenance (`CirTraceTag`).
//!
//! # Reduction Pipeline & Soundness Theorems
//! 1. **Subsumed pure self-loop elimination (`remove_pure_self_loops`)**:
//!    A pure self-loop `t` (`ins(t) == outs(t)`, no `Read`/`Inhibitor`/`Reset`/`BroadcastTo`)
//!    sustains infinite stuttering (`M -> M -> ...`), which is observable by `EG`/`AF`, LTL
//!    liveness, `PN002`/`PN006` starvation, and `compute_sccs` (`has_self_loop`), and a sole
//!    0-arc transition prevents deadlocks. Therefore, an unprotected, invisible, untagged pure
//!    self-loop `t` is removed **only** when another kept, invisible, unprotected, untagged,
//!    same-unit pure self-loop `t'` pointwise subsumes its preconditions (`pre(t') <= pre(t)`),
//!    preserving strong bisimulation up to duplicate unlabeled self-loops.
//! 2. **Sound post-agglomeration (`fuse_linear_sequences`)**:
//!    Following Berthelot / Haddad-Pradat-Peyre post-agglomeration over extended P/T nets, an
//!    unprotected, non-initial, 1-safe intermediate control place `p: Control(u)` between
//!    `t_in` (sole `Output(1)`) and invisible `t_out` (sole `Input(1)`, `Output`-only) on the
//!    same unit `u` is fused (`t_in -> t_out_outputs`) only when:
//!    - `p` has no incident special arcs (`Read`/`Inhibitor`/`Reset`/`BroadcastTo`),
//!    - `t_in` has no `Reset`/`BroadcastTo`, consumes a single 1-safe active control place of
//!      `u`, outputs only `p` within `ctrl(u)`, and unit `u` has no internal control
//!      multiplicity (`init_sum <= 1`, no internal fork),
//!    - `t_out_outputs` is disjoint from every place touched by `t_in` (preventing new
//!      self-loops and preventing `compact_net` from merging parallel outputs into `Output(2)`
//!      that clamps on bounded places),
//!    - `t_in.unit == Some(u) && t_out.unit == Some(u)` so transferred `CirTraceTag`s stay
//!      unit-consistent and sequentially ordered, AND
//!    - either:
//!      - **Case (i)**: `t_out` forwards solely (`Output(1)`) to an unprotected,
//!        special-arc-free 1-safe `Control(u)` place (preserving all atomic propositions,
//!        `unit_active`, and cross-unit interleavings), OR
//!      - **Case (ii)**: `t_in` is itself a pure, invisible, unbranched control-forwarding
//!        step `c0 -> p` from an unprotected, non-initial, special-arc-free 1-safe
//!        `Control(u)` place `c0` (zero side effects on any other unit/resource, so pulling
//!        `t_out` onto `t_in` preserves branching bisimulation even when `t_out` targets a
//!        protected or special-arc place; if any `dst_p` is non-1-safe, weighted `> 1`, or a
//!        resource place, `u` must additionally be strictly single-token).
//! 3. **Invisible duplicate transition deduplication (`eliminate_intermediate_and_dups`)**:
//!    Drops duplicate unprotected, invisible, untagged, non-reset/non-broadcast transitions
//!    sharing the exact same `(unit, arc_signature)`.

use std::collections::HashSet;

use crate::ir::{
    CirTraceTag, CompiledNet, ConcBugNet, ConcBugSchema, ExecUnitId, NetArc, NetArcKind, PlaceId,
    PlaceLabel, PlaceMeta, PlaceRoleKind, TransId, TransLabel, TransMeta,
};
use rustc_hash::{FxHashMap, FxHashSet};
use unipn::{Marking, NetReducer, PreservedSet, ReductionOutput, TokenInit, UniversalSchema};

/// Places and transitions that must NOT be eliminated during Petri-net reduction
/// because active detectors or temporal-logic formulas observe them.
#[derive(Debug, Clone, Default)]
pub struct VisibleSet {
    pub protected_places: FxHashSet<PlaceId>,
    pub protected_transitions: FxHashSet<TransId>,
}

impl VisibleSet {
    /// Derives the default observability protection set from `net` plus caller-supplied
    /// spec places/transitions.
    pub fn from_net(
        net: &CompiledNet,
        extra_places: &[PlaceId],
        extra_trans: &[TransId],
    ) -> Self {
        let mut protected_places = FxHashSet::default();
        let mut protected_transitions = FxHashSet::default();

        for (idx, p) in net.places().iter().enumerate() {
            let pid = PlaceId(p.id.index() as u32);
            let init = net.initial.0.get(idx).copied().unwrap_or(0);
            if init > 0
                || p.label.role.is_resource()
                || p.label.role.is_terminal()
                || matches!(
                    p.label.role,
                    PlaceRoleKind::FuncStart(_)
                        | PlaceRoleKind::ContendWait { .. }
                        | PlaceRoleKind::ParkWait { .. }
                )
            {
                protected_places.insert(pid);
            }
        }
        for &p in extra_places {
            protected_places.insert(p);
        }

        for t in net.transitions() {
            let tid = TransId(t.id.index() as u32);
            if t.label.action.is_observable() {
                protected_transitions.insert(tid);
            }
            for arc in net.arcs_of_trans(tid) {
                if matches!(
                    arc.kind,
                    NetArcKind::Read(_)
                        | NetArcKind::Inhibitor(_)
                        | NetArcKind::Reset
                        | NetArcKind::BroadcastTo(_)
                ) {
                    protected_places.insert(arc.place);
                    protected_transitions.insert(tid);
                }
                if let NetArcKind::BroadcastTo(target) = arc.kind {
                    protected_places.insert(target);
                }
            }
        }
        for &t in extra_trans {
            protected_transitions.insert(t);
        }

        Self {
            protected_places,
            protected_transitions,
        }
    }
}

/// Optional intermediate snapshots captured after each stage of [`PropertyPreservingReducer`].
#[derive(Debug, Clone)]
pub struct ReductionStages {
    pub after_loop: CompiledNet,
    pub after_sequence: CompiledNet,
    pub after_intermediate: CompiledNet,
}

/// Result of running [`PropertyPreservingReducer::reduce`].
#[derive(Debug, Clone)]
pub struct ReductionResult {
    pub net: CompiledNet,
    pub stages: Option<ReductionStages>,
    /// Index map from each original place index to its reduced [`PlaceId`] (`None` if eliminated).
    pub place_map: Vec<Option<PlaceId>>,
    /// Index map from each original transition index to its reduced [`TransId`] (`None` if eliminated).
    pub trans_map: Vec<Option<TransId>>,
    pub removed_places: usize,
    pub removed_transitions: usize,
}

fn identity_place_map(n: usize) -> Vec<Option<PlaceId>> {
    (0..n).map(|i| Some(PlaceId(i as u32))).collect()
}

fn identity_trans_map(n: usize) -> Vec<Option<TransId>> {
    (0..n).map(|i| Some(TransId(i as u32))).collect()
}

fn compose_place_map(prev: &[Option<PlaceId>], step: &[Option<PlaceId>]) -> Vec<Option<PlaceId>> {
    prev.iter()
        .map(|opt| opt.and_then(|p| step.get(p.index()).copied().flatten()))
        .collect()
}

fn compose_trans_map(prev: &[Option<TransId>], step: &[Option<TransId>]) -> Vec<Option<TransId>> {
    prev.iter()
        .map(|opt| opt.and_then(|t| step.get(t.index()).copied().flatten()))
        .collect()
}

/// Stateless driver for the three-stage property-preserving Petri-net reducer.
pub struct PropertyPreservingReducer;

#[inline]
fn is_unit_active_ctrl(role: PlaceRoleKind, u: ExecUnitId) -> bool {
    matches!(
        role,
        PlaceRoleKind::FuncStart(x)
            | PlaceRoleKind::Control(x)
            | PlaceRoleKind::ContendWait { unit: x, .. }
            | PlaceRoleKind::ParkWait { unit: x, .. }
            if x == u
    )
}

#[inline]
fn is_unit_ctrl(role: PlaceRoleKind, u: ExecUnitId) -> bool {
    is_unit_active_ctrl(role, u) || matches!(role, PlaceRoleKind::FuncEnd(x) if x == u)
}

#[inline]
fn ctrl_unit_of(role: PlaceRoleKind) -> Option<ExecUnitId> {
    match role {
        PlaceRoleKind::FuncStart(u)
        | PlaceRoleKind::Control(u)
        | PlaceRoleKind::ContendWait { unit: u, .. }
        | PlaceRoleKind::ParkWait { unit: u, .. }
        | PlaceRoleKind::FuncEnd(u) => Some(u),
        _ => None,
    }
}

/// Normalizes a `(PlaceId, weight)` multiset by sorting and summing duplicate place entries.
fn normalize_weighted_places(pairs: &mut Vec<(PlaceId, u16)>) {
    pairs.sort_unstable_by_key(|x| x.0 .0);
    let mut write = 0usize;
    for read in 0..pairs.len() {
        let (p, w) = pairs[read];
        if write > 0 && pairs[write - 1].0 == p {
            pairs[write - 1].1 = pairs[write - 1].1.saturating_add(w);
        } else {
            pairs[write] = (p, w);
            write += 1;
        }
    }
    pairs.truncate(write);
}

/// Returns `true` iff every `(p, w_sub)` in `sub` is satisfied by some `(p, w_sup)` in `sup`
/// with `w_sup >= w_sub` (both slices sorted and deduplicated by `PlaceId`).
fn precondition_subsumes(sup: &[(PlaceId, u16)], sub: &[(PlaceId, u16)]) -> bool {
    sub.iter().all(|&(p, w_sub)| {
        sup.binary_search_by_key(&p.0, |x| x.0 .0)
            .ok()
            .is_some_and(|idx| sup[idx].1 >= w_sub)
    })
}

impl PropertyPreservingReducer {
    /// Executes the full three-stage property-preserving reduction pipeline on `net`.
    pub fn reduce(
        net: &CompiledNet,
        visible: &VisibleSet,
        capture_stages: bool,
    ) -> ReductionResult {
        let orig_p = net.num_places();
        let orig_t = net.num_transitions();

        let (net1, vis1, pmap1, tmap1) = Self::remove_pure_self_loops(net, visible);
        let (net2, vis2, pmap2, tmap2) = Self::fuse_linear_sequences(&net1, &vis1);
        let (net3, _vis3, pmap3, tmap3) = Self::eliminate_intermediate_and_dups(&net2, &vis2);

        let place_map = compose_place_map(&compose_place_map(&pmap1, &pmap2), &pmap3);
        let trans_map = compose_trans_map(&compose_trans_map(&tmap1, &tmap2), &tmap3);

        let stages = capture_stages.then(|| ReductionStages {
            after_loop: net1,
            after_sequence: net2,
            after_intermediate: net3.clone(),
        });

        ReductionResult {
            removed_places: orig_p.saturating_sub(net3.num_places()),
            removed_transitions: orig_t.saturating_sub(net3.num_transitions()),
            place_map,
            trans_map,
            net: net3,
            stages,
        }
    }

    /// Stage 1: Eliminates only strictly subsumed invisible pure self-loops.
    ///
    /// A non-subsumed pure self-loop `t` (including a sole 0-arc transition or a self-loop
    /// that shares its input place with an exit transition) is ALWAYS retained because
    /// removing its `M -> M` self-loop edge alters divergence (`EG`, `AF`, LTL liveness,
    /// `PN002`/`PN006` starvation, BSCC `has_self_loop`) and, for 0-arc transitions, deadlocks.
    fn remove_pure_self_loops(
        net: &CompiledNet,
        vis: &VisibleSet,
    ) -> (CompiledNet, VisibleSet, Vec<Option<PlaceId>>, Vec<Option<TransId>>) {
        struct PureLoop {
            id: TransId,
            unit: Option<ExecUnitId>,
            pre: Vec<(PlaceId, u16)>,
        }

        let mut pure_loops: Vec<PureLoop> = Vec::new();
        for t in net.transitions() {
            let tid = TransId(t.id.index() as u32);
            if vis.protected_transitions.contains(&tid)
                || t.label.action.is_observable()
                || !t.label.cir_trace_tags.is_empty()
            {
                continue;
            }
            let mut ins: Vec<(PlaceId, u16)> = Vec::new();
            let mut outs: Vec<(PlaceId, u16)> = Vec::new();
            let mut has_special = false;
            for a in net.arcs_of_trans(tid) {
                match a.kind {
                    NetArcKind::Input(w) => ins.push((a.place, w)),
                    NetArcKind::Output(w) => outs.push((a.place, w)),
                    NetArcKind::Read(_)
                    | NetArcKind::Inhibitor(_)
                    | NetArcKind::Reset
                    | NetArcKind::BroadcastTo(_) => {
                        has_special = true;
                        break;
                    }
                }
            }
            if has_special {
                continue;
            }
            normalize_weighted_places(&mut ins);
            normalize_weighted_places(&mut outs);
            if ins == outs {
                pure_loops.push(PureLoop {
                    id: tid,
                    unit: t.label.unit,
                    pre: ins,
                });
            }
        }

        // Drop a pure self-loop ONLY if another kept invisible same-unit pure self-loop has a
        // weaker-or-equal precondition (`pre(kept) <= pre(t)`), guaranteeing an identical
        // `M -> M` self-loop edge remains at every marking where `t` was enabled.
        let mut drop_trans = FxHashSet::default();
        for lp in &pure_loops {
            let subsumed = pure_loops.iter().any(|other| {
                other.id != lp.id
                    && !drop_trans.contains(&other.id)
                    && other.unit == lp.unit
                    && precondition_subsumes(&lp.pre, &other.pre)
            });
            if subsumed {
                drop_trans.insert(lp.id);
            }
        }

        if drop_trans.is_empty() {
            return (
                net.clone(),
                vis.clone(),
                identity_place_map(net.num_places()),
                identity_trans_map(net.num_transitions()),
            );
        }
        Self::compact_net(
            net,
            vis,
            &FxHashSet::default(),
            &drop_trans,
            &[],
            &FxHashMap::default(),
        )
    }

    /// Stage 2: Iterated sound post-agglomeration of 1-safe intermediate `Control(u)` places.
    fn fuse_linear_sequences(
        net: &CompiledNet,
        vis: &VisibleSet,
    ) -> (CompiledNet, VisibleSet, Vec<Option<PlaceId>>, Vec<Option<TransId>>) {
        let mut cur_net = net.clone();
        let mut cur_vis = vis.clone();
        let mut acc_pmap = identity_place_map(net.num_places());
        let mut acc_tmap = identity_trans_map(net.num_transitions());

        for _ in 0..8 {
            // Collect all places referenced by non-standard arcs (including BroadcastTo targets,
            // which `CompiledNet::arcs_of_place` does not index under the target place).
            let mut special_arc_places: FxHashSet<PlaceId> = FxHashSet::default();
            for arc in cur_net.all_arcs() {
                match arc.kind {
                    NetArcKind::Read(_) | NetArcKind::Inhibitor(_) | NetArcKind::Reset => {
                        special_arc_places.insert(arc.place);
                    }
                    NetArcKind::BroadcastTo(target) => {
                        special_arc_places.insert(arc.place);
                        special_arc_places.insert(target);
                    }
                    NetArcKind::Input(_) | NetArcKind::Output(_) => {}
                }
            }

            // Compute per-unit structural control-token invariants over `ctrl(u)`.
            let mut unit_init_sum: FxHashMap<ExecUnitId, u32> = FxHashMap::default();
            for (pi, p) in cur_net.places().iter().enumerate() {
                if let Some(u) = ctrl_unit_of(p.label.role) {
                    *unit_init_sum.entry(u).or_default() +=
                        u32::from(cur_net.place_initial(PlaceId(pi as u32)));
                }
            }
            let mut no_internal_multiplicity: FxHashMap<ExecUnitId, bool> = unit_init_sum
                .iter()
                .map(|(&u, &sum)| (u, sum <= 1))
                .collect();
            let mut strictly_single_token: FxHashMap<ExecUnitId, bool> =
                no_internal_multiplicity.clone();

            for t in cur_net.transitions() {
                let tid = TransId(t.id.index() as u32);
                let mut in_by_u: FxHashMap<ExecUnitId, u32> = FxHashMap::default();
                let mut out_by_u: FxHashMap<ExecUnitId, u32> = FxHashMap::default();
                for arc in cur_net.arcs_of_trans(tid) {
                    if let NetArcKind::BroadcastTo(target) = arc.kind
                        && let Some(u) = ctrl_unit_of(cur_net.place_role(target))
                    {
                        no_internal_multiplicity.insert(u, false);
                        strictly_single_token.insert(u, false);
                    }
                    let Some(u) = ctrl_unit_of(cur_net.place_role(arc.place)) else {
                        continue;
                    };
                    match arc.kind {
                        NetArcKind::Input(w) => {
                            *in_by_u.entry(u).or_default() += u32::from(w);
                        }
                        NetArcKind::Output(w) => {
                            *out_by_u.entry(u).or_default() += u32::from(w);
                        }
                        _ => {}
                    }
                }
                for (&u, &ins) in &in_by_u {
                    if ins > 1 {
                        no_internal_multiplicity.insert(u, false);
                        strictly_single_token.insert(u, false);
                    }
                }
                for (&u, &outs) in &out_by_u {
                    let ins = in_by_u.get(&u).copied().unwrap_or(0);
                    if outs > 1 {
                        no_internal_multiplicity.insert(u, false);
                        strictly_single_token.insert(u, false);
                    } else if outs > 0 && ins != 1 {
                        // External spawn/call token creation: allowed for Case (i) internal
                        // control chains, but disqualifies strictly-1-safe multi-capacity proofs.
                        strictly_single_token.insert(u, false);
                    }
                }
            }

            let mut drop_places = FxHashSet::default();
            let mut drop_trans = FxHashSet::default();
            let mut extra_arcs: Vec<NetArc> = Vec::new();
            let mut extra_trans_tags: FxHashMap<TransId, Vec<CirTraceTag>> = FxHashMap::default();
            let mut touched_trans = FxHashSet::default();

            for (pi, p) in cur_net.places().iter().enumerate() {
                let pid = PlaceId(pi as u32);
                if cur_vis.protected_places.contains(&pid)
                    || special_arc_places.contains(&pid)
                    || cur_net.place_initial(pid) > 0
                    || p.capacity.limit != Some(1)
                {
                    continue;
                }
                let PlaceRoleKind::Control(u) = p.label.role else {
                    continue;
                };
                if !no_internal_multiplicity.get(&u).copied().unwrap_or(false) {
                    continue;
                }

                let parcs: Vec<NetArc> = cur_net.arcs_of_place(pid).collect();
                if parcs.len() != 2 {
                    continue;
                }
                let (mut t_in_opt, mut t_out_opt) = (None, None);
                for a in parcs {
                    match a.kind {
                        NetArcKind::Output(1) if t_in_opt.is_none() => t_in_opt = Some(a.trans),
                        NetArcKind::Input(1) if t_out_opt.is_none() => t_out_opt = Some(a.trans),
                        _ => {
                            t_in_opt = None;
                            break;
                        }
                    }
                }
                let (Some(t_in), Some(t_out)) = (t_in_opt, t_out_opt) else {
                    continue;
                };
                if t_in == t_out
                    || touched_trans.contains(&t_in)
                    || touched_trans.contains(&t_out)
                {
                    continue;
                }

                let t_in_meta = &cur_net.transitions()[t_in.index()].label;
                let t_out_meta = &cur_net.transitions()[t_out.index()].label;
                if t_in_meta.unit != Some(u) || t_out_meta.unit != Some(u) {
                    continue;
                }
                if cur_vis.protected_transitions.contains(&t_out)
                    || t_out_meta.action.is_observable()
                {
                    continue;
                }
                // `CirTraceTag` transfer requires matching `Some(unit)` on both transitions.
                if !t_out_meta.cir_trace_tags.is_empty()
                    && (t_in_meta.unit.is_none() || t_in_meta.unit != t_out_meta.unit)
                {
                    continue;
                }

                // `t_out` must only consume `p` (no other inputs/reads/inhibitors/resets/broadcasts)
                // and produce normal `Output(w)` arcs.
                let mut t_out_outputs: Vec<(PlaceId, u16)> = Vec::new();
                let mut t_out_ok = true;
                for a in cur_net.arcs_of_trans(t_out) {
                    match a.kind {
                        NetArcKind::Input(1) if a.place == pid => {}
                        NetArcKind::Output(w) => t_out_outputs.push((a.place, w)),
                        _ => {
                            t_out_ok = false;
                            break;
                        }
                    }
                }
                if !t_out_ok || t_out_outputs.is_empty() {
                    continue;
                }

                // Inspect `t_in`: no Reset/BroadcastTo, structural 1-safe control guard on unit `u`,
                // and collect all places touched by `t_in` for overlap rejection.
                let mut t_in_touched_places: FxHashSet<PlaceId> = FxHashSet::default();
                let mut t_in_arc_count = 0usize;
                let mut t_in_has_non_linear = false;
                let mut ctrl_in_weight = 0u32;
                let mut ctrl_out_weight = 0u32;
                let mut single_active_ctrl_in: Option<PlaceId> = None;

                for a in cur_net.arcs_of_trans(t_in) {
                    t_in_arc_count += 1;
                    t_in_touched_places.insert(a.place);
                    match a.kind {
                        NetArcKind::Reset | NetArcKind::BroadcastTo(_) => {
                            t_in_has_non_linear = true;
                            break;
                        }
                        NetArcKind::Input(w) => {
                            let pm = &cur_net.places()[a.place.index()];
                            if is_unit_ctrl(pm.label.role, u) {
                                ctrl_in_weight += u32::from(w);
                                if w == 1
                                    && pm.capacity.limit == Some(1)
                                    && is_unit_active_ctrl(pm.label.role, u)
                                {
                                    single_active_ctrl_in = Some(a.place);
                                }
                            }
                        }
                        NetArcKind::Output(w) => {
                            let pm = &cur_net.places()[a.place.index()];
                            if is_unit_ctrl(pm.label.role, u) {
                                ctrl_out_weight += u32::from(w);
                            }
                        }
                        NetArcKind::Read(_) | NetArcKind::Inhibitor(_) => {}
                    }
                }
                if t_in_has_non_linear
                    || ctrl_in_weight != 1
                    || ctrl_out_weight != 1
                    || single_active_ctrl_in.is_none()
                {
                    continue;
                }

                // Reject any overlap between `t_out_outputs` and places consumed, read, inhibited,
                // or produced by `t_in` (prevents self-loops and prevents `compact_net` from
                // merging parallel outputs into `Output(2)` that clamps on bounded places).
                if t_out_outputs
                    .iter()
                    .any(|&(dst_p, _)| t_in_touched_places.contains(&dst_p))
                {
                    continue;
                }

                // Post-agglomeration soundness disjunction (Berthelot / Haddad-Pradat-Peyre):
                // Case (i): `t_out` outputs solely `Output(1)` to an unprotected, special-arc-free
                // 1-safe `Control(u)` place of the same unit `u`.
                let case_i_safe = t_out_outputs.len() == 1 && {
                    let (dst_p, w) = t_out_outputs[0];
                    let dst_meta = &cur_net.places()[dst_p.index()];
                    w == 1
                        && !cur_vis.protected_places.contains(&dst_p)
                        && !special_arc_places.contains(&dst_p)
                        && dst_meta.label.role == PlaceRoleKind::Control(u)
                        && dst_meta.capacity.limit == Some(1)
                };

                // Case (ii): `t_in` is a pure, invisible, unbranched control-forwarding step
                // `c0 -> p` with zero side effects on any other unit or resource, where `c0` is
                // itself an unprotected, non-initial, special-arc-free 1-safe `Control(u)` place.
                let case_ii_safe = if case_i_safe {
                    false
                } else {
                    let c0 = single_active_ctrl_in.unwrap();
                    let c0_meta = &cur_net.places()[c0.index()];
                    let c0_unbranched = cur_net.arcs_of_place(c0).all(|a| {
                        a.trans == t_in
                            || !matches!(
                                a.kind,
                                NetArcKind::Input(_) | NetArcKind::Reset | NetArcKind::BroadcastTo(_)
                            )
                    });
                    let outputs_need_strict_1safe = t_out_outputs.iter().any(|&(dst_p, w)| {
                        let dm = &cur_net.places()[dst_p.index()];
                        w != 1 || dm.capacity.limit != Some(1) || dm.label.role.is_resource()
                    });
                    let strict_ok = !outputs_need_strict_1safe
                        || strictly_single_token.get(&u).copied().unwrap_or(false);

                    !cur_vis.protected_transitions.contains(&t_in)
                        && !t_in_meta.action.is_observable()
                        && t_in_arc_count == 2
                        && c0_meta.label.role == PlaceRoleKind::Control(u)
                        && cur_net.place_initial(c0) == 0
                        && c0_meta.capacity.limit == Some(1)
                        && !cur_vis.protected_places.contains(&c0)
                        && !special_arc_places.contains(&c0)
                        && c0_unbranched
                        && strict_ok
                };

                if !case_i_safe && !case_ii_safe {
                    continue;
                }

                touched_trans.insert(t_in);
                touched_trans.insert(t_out);
                drop_places.insert(pid);
                drop_trans.insert(t_out);
                if !t_out_meta.cir_trace_tags.is_empty() {
                    extra_trans_tags
                        .entry(t_in)
                        .or_default()
                        .extend_from_slice(&t_out_meta.cir_trace_tags);
                }
                for (dst_p, w) in t_out_outputs {
                    extra_arcs.push(NetArc {
                        place: dst_p,
                        trans: t_in,
                        kind: NetArcKind::Output(w),
                    });
                }
            }

            if drop_places.is_empty() {
                break;
            }
            let (next_net, next_vis, step_pmap, step_tmap) = Self::compact_net(
                &cur_net,
                &cur_vis,
                &drop_places,
                &drop_trans,
                &extra_arcs,
                &extra_trans_tags,
            );
            cur_net = next_net;
            cur_vis = next_vis;
            acc_pmap = compose_place_map(&acc_pmap, &step_pmap);
            acc_tmap = compose_trans_map(&acc_tmap, &step_tmap);
        }
        (cur_net, cur_vis, acc_pmap, acc_tmap)
    }

    /// Stage 3: Deduplicates unprotected invisible `NoopControl` transitions with identical
    /// `(unit, arc_signature)` (excluding non-linear `Reset`/`BroadcastTo` arcs).
    fn eliminate_intermediate_and_dups(
        net: &CompiledNet,
        vis: &VisibleSet,
    ) -> (CompiledNet, VisibleSet, Vec<Option<PlaceId>>, Vec<Option<TransId>>) {
        let mut seen_sigs: HashSet<(Option<ExecUnitId>, Vec<(u32, u8, u16)>)> = HashSet::new();
        let mut drop_trans = FxHashSet::default();
        for t in net.transitions() {
            let tid = TransId(t.id.index() as u32);
            if vis.protected_transitions.contains(&tid)
                || t.label.action.is_observable()
                || !t.label.cir_trace_tags.is_empty()
            {
                continue;
            }
            let mut sig = Vec::new();
            let mut can_dedup = true;
            for a in net.arcs_of_trans(tid) {
                match a.kind {
                    NetArcKind::Input(w) => sig.push((a.place.0, 0, w)),
                    NetArcKind::Output(w) => sig.push((a.place.0, 1, w)),
                    NetArcKind::Read(w) => sig.push((a.place.0, 2, w)),
                    NetArcKind::Inhibitor(w) => sig.push((a.place.0, 3, w)),
                    NetArcKind::Reset | NetArcKind::BroadcastTo(_) => {
                        can_dedup = false;
                        break;
                    }
                }
            }
            if !can_dedup {
                continue;
            }
            sig.sort_unstable();
            if !seen_sigs.insert((t.label.unit, sig)) {
                drop_trans.insert(tid);
            }
        }
        if drop_trans.is_empty() {
            return (
                net.clone(),
                vis.clone(),
                identity_place_map(net.num_places()),
                identity_trans_map(net.num_transitions()),
            );
        }
        Self::compact_net(
            net,
            vis,
            &FxHashSet::default(),
            &drop_trans,
            &[],
            &FxHashMap::default(),
        )
    }

    /// Rebuilds a densely indexed [`CompiledNet`] and remapped [`VisibleSet`] after dropping
    /// `drop_places`/`drop_trans`, splicing in `extra_arcs`, and appending `extra_trans_tags`.
    fn compact_net(
        net: &CompiledNet,
        vis: &VisibleSet,
        drop_places: &FxHashSet<PlaceId>,
        drop_trans: &FxHashSet<TransId>,
        extra_arcs: &[NetArc],
        extra_trans_tags: &FxHashMap<TransId, Vec<CirTraceTag>>,
    ) -> (CompiledNet, VisibleSet, Vec<Option<PlaceId>>, Vec<Option<TransId>>) {
        let mut p_map: FxHashMap<PlaceId, PlaceId> = FxHashMap::default();
        let mut new_places = Vec::with_capacity(net.num_places());
        for pi in 0..net.num_places() {
            let old_id = PlaceId(pi as u32);
            if drop_places.contains(&old_id) {
                continue;
            }
            let new_id = PlaceId(new_places.len() as u32);
            p_map.insert(old_id, new_id);
            let mut pm: PlaceMeta = net.place_meta(old_id);
            pm.id = new_id;
            new_places.push(pm);
        }

        let mut t_map: FxHashMap<TransId, TransId> = FxHashMap::default();
        let mut new_trans = Vec::with_capacity(net.num_transitions());
        for ti in 0..net.num_transitions() {
            let old_id = TransId(ti as u32);
            if drop_trans.contains(&old_id) {
                continue;
            }
            let new_id = TransId(new_trans.len() as u32);
            t_map.insert(old_id, new_id);
            let mut tm: TransMeta = net.trans_meta(old_id);
            tm.id = new_id;
            if let Some(tags) = extra_trans_tags.get(&old_id) {
                tm.cir_trace_tags.extend_from_slice(tags);
            }
            new_trans.push(tm);
        }

        let mut new_arcs: Vec<NetArc> = Vec::with_capacity(net.num_arcs() + extra_arcs.len());
        for arc in net.all_arcs().chain(extra_arcs.iter().copied()) {
            let Some(&np) = p_map.get(&arc.place) else {
                continue;
            };
            let Some(&nt) = t_map.get(&arc.trans) else {
                continue;
            };
            let mapped_kind = match arc.kind {
                NetArcKind::BroadcastTo(target) => {
                    let Some(&ntgt) = p_map.get(&target) else {
                        continue;
                    };
                    NetArcKind::BroadcastTo(ntgt)
                }
                other => other,
            };
            // Merge parallel Input/Output arcs on same (np, nt).
            if let NetArcKind::Input(w) = mapped_kind {
                if let Some(ex) = new_arcs.iter_mut().find(|a| {
                    a.place == np && a.trans == nt && matches!(a.kind, NetArcKind::Input(_))
                }) {
                    if let NetArcKind::Input(ew) = &mut ex.kind {
                        *ew = ew.saturating_add(w);
                    }
                    continue;
                }
            } else if let NetArcKind::Output(w) = mapped_kind {
                if let Some(ex) = new_arcs.iter_mut().find(|a| {
                    a.place == np && a.trans == nt && matches!(a.kind, NetArcKind::Output(_))
                }) {
                    if let NetArcKind::Output(ew) = &mut ex.kind {
                        *ew = ew.saturating_add(w);
                    }
                    continue;
                }
            }
            new_arcs.push(NetArc {
                place: np,
                trans: nt,
                kind: mapped_kind,
            });
        }

        let mut new_vis = VisibleSet::default();
        for &p in &vis.protected_places {
            if let Some(&np) = p_map.get(&p) {
                new_vis.protected_places.insert(np);
            }
        }
        for &t in &vis.protected_transitions {
            if let Some(&nt) = t_map.get(&t) {
                new_vis.protected_transitions.insert(nt);
            }
        }

        let entry_start = net.entry_start.and_then(|p| p_map.get(&p).copied());
        let entry_end = net.entry_end.and_then(|p| p_map.get(&p).copied());

        let mut place_vec = vec![None; net.num_places()];
        for (&old_p, &new_p) in &p_map {
            place_vec[old_p.index()] = Some(new_p);
        }
        let mut trans_vec = vec![None; net.num_transitions()];
        for (&old_t, &new_t) in &t_map {
            trans_vec[old_t.index()] = Some(new_t);
        }

        (
            CompiledNet::from_parts(
                new_places,
                new_trans,
                new_arcs,
                entry_start,
                entry_end,
            ),
            new_vis,
            place_vec,
            trans_vec,
        )
    }
}

impl NetReducer<ConcBugSchema> for PropertyPreservingReducer {
    fn reduce(
        &self,
        net: &ConcBugNet,
        initial: &Marking<usize>,
        preserved: &PreservedSet,
    ) -> ReductionOutput<ConcBugSchema> {
        let entry_start = net
            .places
            .iter()
            .find(|p| p.label.is_entry_start)
            .map(|p| PlaceId(p.id.index() as u32));
        let entry_end = net
            .places
            .iter()
            .find(|p| p.label.is_entry_end)
            .map(|p| PlaceId(p.id.index() as u32));
        let compiled =
            CompiledNet::from_conc_net(net.clone(), initial.clone(), entry_start, entry_end);
        let extra_places: Vec<PlaceId> = preserved
            .places
            .iter()
            .filter_map(|p| {
                (p.index() < compiled.num_places()).then_some(PlaceId(p.index() as u32))
            })
            .collect();
        let extra_trans: Vec<TransId> = preserved
            .transitions
            .iter()
            .filter_map(|t| {
                (t.index() < compiled.num_transitions()).then_some(TransId(t.index() as u32))
            })
            .collect();
        let vis = VisibleSet::from_net(&compiled, &extra_places, &extra_trans);
        let res = PropertyPreservingReducer::reduce(&compiled, &vis, false);
        let place_map = res
            .place_map
            .into_iter()
            .map(|opt| opt.map(|p| unipn::PlaceId(p.index())))
            .collect();
        let transition_map = res
            .trans_map
            .into_iter()
            .map(|opt| opt.map(|t| unipn::TransitionId(t.index())))
            .collect();
        ReductionOutput {
            net: res.net.net,
            initial: res.net.initial,
            place_map,
            transition_map,
            removed_places: res.removed_places,
            removed_transitions: res.removed_transitions,
        }
    }
}

impl NetReducer<UniversalSchema<PlaceLabel, TransLabel>> for PropertyPreservingReducer {
    fn reduce(
        &self,
        net: &unipn::UniversalNet<PlaceLabel, TransLabel>,
        initial: &Marking<TokenInit>,
        preserved: &PreservedSet,
    ) -> ReductionOutput<UniversalSchema<PlaceLabel, TransLabel>> {
        let compiled = CompiledNet::from_typed_unipn(net, initial);

        let mut extra_places: Vec<PlaceId> = preserved
            .places
            .iter()
            .filter_map(|p| {
                (p.index() < compiled.num_places()).then_some(PlaceId(p.index() as u32))
            })
            .collect();
        for (idx, p) in net.places.iter().enumerate() {
            if p.ext.color_sort.is_some()
                || initial
                    .get(unipn::PlaceId(idx))
                    .is_some_and(|tok| !matches!(tok, TokenInit::Count(_)))
            {
                extra_places.push(PlaceId(idx as u32));
            }
        }

        let mut extra_trans: Vec<TransId> = preserved
            .transitions
            .iter()
            .filter_map(|t| {
                (t.index() < compiled.num_transitions()).then_some(TransId(t.index() as u32))
            })
            .collect();
        for (idx, t) in net.transitions.iter().enumerate() {
            if t.has_data() || t.timing.is_some() || t.priority != 0 {
                extra_trans.push(TransId(idx as u32));
            }
        }

        let vis = VisibleSet::from_net(&compiled, &extra_places, &extra_trans);
        let res = PropertyPreservingReducer::reduce(&compiled, &vis, false);
        let mut reduced = res.net.to_typed_unipn(None);

        // Preserve any extra UniPN v0.5 place/transition payload fields (`metadata`,
        // `capacity`, `color_sort`, `data`, `timing`, `priority`, rendered `display`
        // labels, and symbolic token inits) on surviving nodes.
        for (old_idx, opt_new) in res.place_map.iter().enumerate() {
            if let Some(new_p) = opt_new {
                let orig = &net.places[old_idx];
                let dst = &mut reduced.net.places[new_p.index()];
                dst.capacity = orig.capacity;
                dst.ext = orig.ext.clone();
                if let Some(orig_tok) = initial.get(unipn::PlaceId(old_idx)) {
                    reduced
                        .initial
                        .set_slot(unipn::PlaceId(new_p.index()), orig_tok.clone());
                }
            }
        }
        for (old_idx, opt_new) in res.trans_map.iter().enumerate() {
            if let Some(new_t) = opt_new {
                let orig = &net.transitions[old_idx];
                let dst = &mut reduced.net.transitions[new_t.index()];
                dst.label.display = orig.label.display.clone();
                dst.priority = orig.priority;
                dst.timing = orig.timing.clone();
                dst.guard = orig.guard.clone();
                dst.update = orig.update.clone();
                dst.ext = orig.ext.clone();
            }
        }

        let place_map = res
            .place_map
            .into_iter()
            .map(|opt| opt.map(|p| unipn::PlaceId(p.index())))
            .collect();
        let transition_map = res
            .trans_map
            .into_iter()
            .map(|opt| opt.map(|t| unipn::TransitionId(t.index())))
            .collect();

        ReductionOutput {
            net: reduced.net,
            initial: reduced.initial,
            place_map,
            transition_map,
            removed_places: res.removed_places,
            removed_transitions: res.removed_transitions,
        }
    }
}

impl unipn::ModelReducer<PlaceLabel, TransLabel> for PropertyPreservingReducer {
    fn supported_profiles(&self) -> unipn::UnipnProfile {
        unipn::UnipnProfile::LPN | unipn::ProfileFlag::ExtendedArcs | unipn::ProfileFlag::Data
    }

    fn reduce_model(
        &self,
        model: &unipn::UniversalModel<PlaceLabel, TransLabel>,
        preserved: &PreservedSet,
    ) -> unipn::ModelReduction<PlaceLabel, TransLabel> {
        let supported = self.supported_profiles();
        let profile_ok = model.profiles.flags().iter().all(|&f| supported.contains(f));
        if !profile_ok
            || !model.param_spec.params.is_empty()
            || !model.param_spec.symbolic_capacities.is_empty()
        {
            return unipn::ModelReduction {
                model: model.clone(),
                place_map: (0..model.net.num_places())
                    .map(|i| Some(unipn::PlaceId(i)))
                    .collect(),
                transition_map: (0..model.net.num_transitions())
                    .map(|i| Some(unipn::TransitionId(i)))
                    .collect(),
                removed_places: 0,
                removed_transitions: 0,
            };
        }
        model.reduce_with(self, preserved)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::{ExecUnitId, NetBuilder, SemanticAction, SourceAnchorId};

    #[test]
    fn remove_pure_self_loops_preserves_guarded_spin_wait() {
        let mut b = NetBuilder::new();
        let u0 = ExecUnitId(0);
        let p_spin = b.add_place(
            "p_spin".into(),
            PlaceRoleKind::Control(u0),
            1,
            Some(1),
            SourceAnchorId::NONE,
        );
        let p_ready = b.add_place(
            "p_ready".into(),
            PlaceRoleKind::Control(ExecUnitId(1)),
            0,
            Some(1),
            SourceAnchorId::NONE,
        );
        let p_end = b.add_place(
            "p_end".into(),
            PlaceRoleKind::FuncEnd(u0),
            0,
            Some(1),
            SourceAnchorId::NONE,
        );

        let t_spin = b.add_transition(
            "t_spin".into(),
            Some(u0),
            SemanticAction::NoopControl,
            SourceAnchorId::NONE,
        );
        b.add_input(p_spin, t_spin, 1);
        b.add_output(t_spin, p_spin, 1);

        let t_exit = b.add_transition(
            "t_exit".into(),
            Some(u0),
            SemanticAction::NoopControl,
            SourceAnchorId::NONE,
        );
        b.add_input(p_spin, t_exit, 1);
        b.add_input(p_ready, t_exit, 1);
        b.add_output(t_exit, p_end, 1);

        let net = b.build();
        let vis = VisibleSet::from_net(&net, &[], &[]);
        let res = PropertyPreservingReducer::reduce(&net, &vis, false);
        assert!(
            res.net.transitions().iter().any(|t| t.name == "t_spin"),
            "guarded spin-wait self-loop must not be removed when alt exit depends on another place"
        );
    }

    #[test]
    fn remove_pure_self_loops_keeps_unconditional_exit_self_loop_and_sole_zero_arc_but_drops_subsumed() {
        let mut b = NetBuilder::new();
        let u0 = ExecUnitId(0);
        let p0 = b.add_place("p0".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let p_end = b.add_place("p_end".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);

        // Pure self-loop alongside an unconditional exit: MUST be retained to preserve EG/AF stuttering.
        let t_loop = b.add_transition("t_loop".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p0, t_loop, 1);
        b.add_output(t_loop, p0, 1);

        let t_exit = b.add_transition("t_exit".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p0, t_exit, 1);
        b.add_output(t_exit, p_end, 1);

        let net = b.build();
        let vis = VisibleSet::from_net(&net, &[], &[]);
        let res = PropertyPreservingReducer::reduce(&net, &vis, false);
        assert!(
            res.net.transitions().iter().any(|t| t.name == "t_loop"),
            "pure self-loop with unconditional exit must be retained to preserve liveness/stuttering"
        );

        // Sole zero-arc transition must NOT be silently dropped into a fake deadlock.
        let mut b_zero = NetBuilder::new();
        let p_hold = b_zero.add_place("hold".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let _t_zero = b_zero.add_transition("t_zero".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        let _ = p_hold;
        let net_zero = b_zero.build();
        let vis_zero = VisibleSet::from_net(&net_zero, &[], &[]);
        let res_zero = PropertyPreservingReducer::reduce(&net_zero, &vis_zero, false);
        assert!(
            res_zero.net.transitions().iter().any(|t| t.name == "t_zero"),
            "sole 0-arc transition must not be dropped"
        );

        // Strictly subsumed same-unit pure self-loop MAY be dropped while keeping the weaker one.
        let mut b_sub = NetBuilder::new();
        let ps0 = b_sub.add_place("ps0".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let ps1 = b_sub.add_place("ps1".into(), PlaceRoleKind::ResourcePool(crate::ir::ResourceId(0)), 1, Some(1), SourceAnchorId::NONE);
        let t_weak = b_sub.add_transition("t_weak".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b_sub.add_input(ps0, t_weak, 1);
        b_sub.add_output(t_weak, ps0, 1);
        let t_strong = b_sub.add_transition("t_strong".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b_sub.add_input(ps0, t_strong, 1);
        b_sub.add_output(t_strong, ps0, 1);
        b_sub.add_input(ps1, t_strong, 1);
        b_sub.add_output(t_strong, ps1, 1);
        let net_sub = b_sub.build();
        let vis_sub = VisibleSet::from_net(&net_sub, &[], &[]);
        let res_sub = PropertyPreservingReducer::reduce(&net_sub, &vis_sub, false);
        assert!(res_sub.net.transitions().iter().any(|t| t.name == "t_weak"));
        assert!(!res_sub.net.transitions().iter().any(|t| t.name == "t_strong"));
    }

    #[test]
    fn fuse_skips_protected_and_special_arc_outputs_when_t_in_has_side_effects() {
        use crate::engine::{ExploreConfig, explore};

        let u0 = ExecUnitId(0);
        let u1 = ExecUnitId(1);
        let mut b = NetBuilder::new();
        let p0 = b.add_place("u0_0".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let p_mid = b.add_place("u0_mid".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let p_dst = b.add_place("u0_end".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);

        let q0 = b.add_place("u1_0".into(), PlaceRoleKind::FuncStart(u1), 0, Some(1), SourceAnchorId::NONE);
        let q_done = b.add_place("u1_done".into(), PlaceRoleKind::FuncEnd(u1), 0, Some(1), SourceAnchorId::NONE);

        // `t_in` spawns `u1` (side effect!) and enters `p_mid`; `t_out` moves `p_mid -> p_dst`.
        // `u1`'s transition is inhibited by `p_dst`, so fusing `t_out` into `t_in` would
        // destroy the interleaving where `u1` runs before `u0` finishes (causing a false deadlock!).
        let t_in = b.add_transition(
            "t_spawn".into(),
            Some(u0),
            SemanticAction::Spawn { parent: u0, child: u1 },
            SourceAnchorId::NONE,
        );
        b.add_input(p0, t_in, 1);
        b.add_output(t_in, p_mid, 1);
        b.add_output(t_in, q0, 1);

        let t_out = b.add_transition("t_out".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p_mid, t_out, 1);
        b.add_output(t_out, p_dst, 1);

        let t_u1 = b.add_transition("t_u1".into(), Some(u1), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(q0, t_u1, 1);
        b.add_arc(p_dst, t_u1, NetArcKind::Inhibitor(1));
        b.add_output(t_u1, q_done, 1);

        let net = b.build();
        let vis = VisibleSet::from_net(&net, &[], &[]);
        let res = PropertyPreservingReducer::reduce(&net, &vis, false);
        assert!(
            res.net.transitions().iter().any(|t| t.name == "t_out"),
            "must not fuse t_out targeting a protected/inhibited place onto side-effecting t_in"
        );

        let g_raw = explore(&net, &ExploreConfig::default(), &[]);
        let g_red = explore(&res.net, &ExploreConfig::default(), &[]);
        let raw_can_finish = g_raw.states.iter().any(|m| {
            let v = m.to_vec(&g_raw.layout);
            net.all_units_finished(&v)
        });
        let red_can_finish = g_red.states.iter().any(|m| {
            let v = m.to_vec(&g_red.layout);
            res.net.all_units_finished(&v)
        });
        assert!(raw_can_finish);
        assert_eq!(raw_can_finish, red_can_finish);
    }

    #[test]
    fn fuse_skips_overlapping_outputs_non_1safe_t_in_and_preserves_cir_tags() {
        let u0 = ExecUnitId(0);
        let u1 = ExecUnitId(1);
        let r0 = crate::ir::ResourceId(0);

        // 1. Overlapping output (prevents merging into Output(2)) + 2-step cycle overlap (c0 -> mid -> c0).
        let mut b = NetBuilder::new();
        let c0 = b.add_place("c0".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let mid = b.add_place("mid".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let t1 = b.add_transition("t1".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        let t2 = b.add_transition("t2".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(c0, t1, 1);
        b.add_output(t1, mid, 1);
        b.add_input(mid, t2, 1);
        b.add_output(t2, c0, 1);
        let net_cyc = b.build();
        let vis_cyc = VisibleSet::from_net(&net_cyc, &[], &[]);
        let res_cyc = PropertyPreservingReducer::reduce(&net_cyc, &vis_cyc, false);
        assert!(
            res_cyc.net.transitions().iter().any(|t| t.name == "t2"),
            "must not collapse 2-step cycle c0 -> mid -> c0 when t_out output overlaps t_in input"
        );

        // 2. Non-1-safe t_in (consumes multi-token pool, no 1-safe control input of u0).
        let mut b2 = NetBuilder::new();
        let pool = b2.add_place("pool".into(), PlaceRoleKind::ResourcePool(r0), 2, Some(2), SourceAnchorId::NONE);
        let mid2 = b2.add_place("mid2".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let dst2 = b2.add_place("dst2".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let tin2 = b2.add_transition("tin2".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        let tout2 = b2.add_transition("tout2".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b2.add_input(pool, tin2, 1);
        b2.add_output(tin2, mid2, 1);
        b2.add_input(mid2, tout2, 1);
        b2.add_output(tout2, dst2, 1);
        let net2 = b2.build();
        let vis2 = VisibleSet::from_net(&net2, &[], &[]);
        let res2 = PropertyPreservingReducer::reduce(&net2, &vis2, false);
        assert!(
            res2.net.transitions().iter().any(|t| t.name == "tout2"),
            "must not fuse when t_in does not consume a 1-safe control place of the same unit"
        );

        // 3. Unit mismatch blocks tag transfer & fusion.
        let mut b3 = NetBuilder::new();
        let s3 = b3.add_place("s3".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let m3 = b3.add_place("m3".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let d3 = b3.add_place("d3".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let tin3 = b3.add_transition("tin3".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        let tout3 = b3.add_transition("tout3".into(), Some(u1), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b3.add_transition_tag(
            tout3,
            CirTraceTag::PredGuard {
                func_id: 1,
                pred_id: 0,
                variant: 1,
            },
        );
        b3.add_input(s3, tin3, 1);
        b3.add_output(tin3, m3, 1);
        b3.add_input(m3, tout3, 1);
        b3.add_output(tout3, d3, 1);
        let net3 = b3.build();
        let vis3 = VisibleSet::from_net(&net3, &[], &[]);
        let res3 = PropertyPreservingReducer::reduce(&net3, &vis3, false);
        assert!(
            res3.net.transitions().iter().any(|t| t.name == "tout3"),
            "must not fuse across mismatched ExecUnitIds"
        );

        // 4. Same-unit pure chain preserves sequential CirTraceTag order on fusion.
        let mut b4 = NetBuilder::new();
        let s4 = b4.add_place("s4".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let m4 = b4.add_place("m4".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let d4 = b4.add_place("d4".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let e4 = b4.add_place("e4".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);
        let tin4 = b4.add_transition("tin4".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        let tout4 = b4.add_transition("tout4".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        let tret4 = b4.add_transition("tret4".into(), Some(u0), SemanticAction::FuncReturn { unit: u0 }, SourceAnchorId::NONE);
        let tag_assign = CirTraceTag::PredAssign {
            func_id: 0,
            pred_id: 2,
            variant: Some(0),
        };
        let tag_guard = CirTraceTag::PredGuard {
            func_id: 0,
            pred_id: 2,
            variant: 1,
        };
        b4.add_transition_tag(tin4, tag_assign);
        b4.add_transition_tag(tout4, tag_guard);
        b4.add_input(s4, tin4, 1);
        b4.add_output(tin4, m4, 1);
        b4.add_input(m4, tout4, 1);
        b4.add_output(tout4, d4, 1);
        b4.add_input(d4, tret4, 1);
        b4.add_output(tret4, e4, 1);
        let net4 = b4.build();
        let vis4 = VisibleSet::from_net(&net4, &[], &[]);
        let res4 = PropertyPreservingReducer::reduce(&net4, &vis4, false);
        let fused = res4
            .net
            .transitions()
            .iter()
            .find(|t| t.name == "tin4")
            .expect("tin4 should remain after fusion");
        assert_eq!(fused.label.cir_trace_tags, vec![tag_assign, tag_guard]);
    }

    #[test]
    fn fuse_case_ii_permits_unbranched_invisible_chain_into_func_end_but_rejects_branched() {
        let u0 = ExecUnitId(0);
        // Unbranched join point `c0` -> `mid` -> `end`: Case (ii) fuses `mid` safely.
        let mut b = NetBuilder::new();
        let s_a = b.add_place("s_a".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let c0 = b.add_place("c0".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let mid = b.add_place("mid".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let end = b.add_place("end".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);
        let ta = b.add_transition("ta".into(), Some(u0), SemanticAction::FuncStart { unit: u0 }, SourceAnchorId::NONE);
        let tb = b.add_transition("tb".into(), Some(u0), SemanticAction::FuncStart { unit: u0 }, SourceAnchorId::NONE);
        let tin = b.add_transition("tin".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        let tout = b.add_transition("tout".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(s_a, ta, 1);
        b.add_output(ta, c0, 1);
        b.add_input(s_a, tb, 1);
        b.add_output(tb, c0, 1);
        b.add_input(c0, tin, 1);
        b.add_output(tin, mid, 1);
        b.add_input(mid, tout, 1);
        b.add_output(tout, end, 1);
        let net = b.build();
        let vis = VisibleSet::from_net(&net, &[], &[]);
        let res = PropertyPreservingReducer::reduce(&net, &vis, false);
        assert!(
            !res.net.transitions().iter().any(|t| t.name == "tout"),
            "Case (ii) should fuse pure unbranched invisible c0 -> mid -> FuncEnd"
        );

        // Branched `c0` (also has `t_alt: c0 -> alt`): Case (ii) must NOT fuse into `FuncEnd`.
        let mut b2 = NetBuilder::new();
        let s2 = b2.add_place("s2".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let c0_2 = b2.add_place("c0".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let mid_2 = b2.add_place("mid".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let alt_2 = b2.add_place("alt".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let end_2 = b2.add_place("end".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);
        let t_enter = b2.add_transition("t_enter".into(), Some(u0), SemanticAction::FuncStart { unit: u0 }, SourceAnchorId::NONE);
        let tin_2 = b2.add_transition("tin".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        let tout_2 = b2.add_transition("tout".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        let t_alt = b2.add_transition("t_alt".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b2.add_input(s2, t_enter, 1);
        b2.add_output(t_enter, c0_2, 1);
        b2.add_input(c0_2, tin_2, 1);
        b2.add_output(tin_2, mid_2, 1);
        b2.add_input(mid_2, tout_2, 1);
        b2.add_output(tout_2, end_2, 1);
        b2.add_input(c0_2, t_alt, 1);
        b2.add_output(t_alt, alt_2, 1);
        let net2 = b2.build();
        let vis2 = VisibleSet::from_net(&net2, &[], &[]);
        let res2 = PropertyPreservingReducer::reduce(&net2, &vis2, false);
        assert!(
            res2.net.transitions().iter().any(|t| t.name == "tout"),
            "Case (ii) must not fuse when c0 has an alternative outgoing branch"
        );
    }
}
