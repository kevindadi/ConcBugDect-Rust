//! Static Stubborn/Ample-Set Partial-Order Reduction (POR) tables and selector.
//!
//! # Ample-Set Soundness Conditions (`C0`–`C4`)
//! Given a state `s` with non-empty enabled transitions `enabled(s)`, [`StaticPor`] selects a
//! subset `ample(s) <= enabled(s)` satisfying Peled's conditions for the active [`PorMode`]:
//! - **C0**: `ample(s) != empty` whenever `enabled(s) != empty`.
//! - **C1**: Along every path from `s` in the full state graph, no transition dependent on
//!   any `t in ample(s)` can fire before some transition in `ample(s)` fires.
//!   - **Path A (Unit-Private Sequential Closure)**: When a transition `t` only touches
//!     `Control(u)`/`FuncStart(u)` places exclusively owned by a unit `u` that satisfies the
//!     single-token sequential invariant (`sum M[ctrl(u)] <= 1` and no transition touches
//!     `ctrl(u)` via `Read`/`Inhibitor`/`Reset`/`BroadcastTo` without consuming `Input(1)`
//!     from `ctrl(u)`), any dependent transition `t'` consuming a *different* control place of
//!     `u` is provably unreachable until `u`'s active token moves. Closing `ample(s)` over
//!     `input_conflict` (which tracks all `Input`/`Read`/`Inhibitor`/`Reset`/`BroadcastTo`
//!     and `Output`-vs-`Inhibitor`/`Reset`/`BroadcastTo` conflicts) therefore enforces C1
//!     without pulling in downstream sequential steps of `u`.
//!   - **Path B (General Dependency Closure)**: Fallback that closes `ample(s)` over the full
//!     static `dependent` relation (all mutating place conflicts and `SharedMem` read/write or
//!     write/write conflicts) and rejects if any dependent transition is disabled in `s`.
//! - **C2 (Invisibility)**: Every transition in a proper subset `ample(s) != enabled(s)` MUST
//!   be invisible: neither `SemanticAction::is_observable()`, nor in `extra_visible`, nor
//!   mutating (`Input`/`Output`/`Reset`/`BroadcastTo`) any observable place role
//!   (`FuncEnd`, `ContendWait`, `ParkWait`, or `PlaceRoleKind::is_resource()`),
//!   nor mutating another unit's `Control`/`FuncStart`, nor altering its own unit's active
//!   control-token presence. `FuncEnd` is excluded from `place_sole_unit` so entering a
//!   terminal state is never treated as a private invisible step (preserving `PN009`
//!   `OrphanedTask` and `PN008` `ResourceLeak` under `PorMode::Branching`).
//! - **C3 (Cycle Proviso)**: Enforced during exploration in [`mod@crate::engine::explore`].
//! - **C4 (Branching Singleton)**: Under [`PorMode::Branching`], any proper subset must be a
//!   singleton (`|ample(s)| == 1`) to preserve CTL* branching equivalence.

use fixedbitset::FixedBitSet;
use crate::ir::{
    CompiledNet, ExecUnitId, NetArcKind, PlaceId, PlaceRoleKind, ResourceId, SemanticAction,
    TransId,
};
use rustc_hash::{FxHashMap, FxHashSet};

/// Partial-order reduction mode tailored to the checked property class.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum PorMode {
    /// Derives `Branching` when `ExploreConfig::use_por` is set, otherwise `Off`.
    #[default]
    Auto,
    /// Partial-order reduction disabled.
    Off,
    /// Reachability/deadlock safety (`C0`–`C2` + weak BFS cycle proviso + sleep sets).
    Safety,
    /// Linear-time LTL (`C0`–`C2` + strong `C3` cycle proviso, sleep sets disabled).
    Liveness,
    /// Branching-time CTL*/Deadlock (`C0`–`C2` + strong `C3` cycle proviso + singleton `C4`, sleep sets disabled).
    Branching,
}

/// Precomputed static independence and visibility tables for zero-allocation Stubborn/Sleep-Set POR.
#[derive(Debug, Clone)]
pub struct StaticPor {
    num_trans: usize,
    /// `dependent[t]` has bit `u` set iff firing `t` and `u` can interact or disable each other.
    dependent: Vec<FixedBitSet>,
    /// Transitions that conflict with `t` on a shared place without relying on sequential
    /// `Output(p) -> Input(p)` token hand-off (`Input`/`Read`/`Inhibitor`/`Reset`/`BroadcastTo`
    /// hazards plus `Output`-vs-`Inhibitor`/`Reset`/`BroadcastTo` hazards).
    input_conflict: Vec<FixedBitSet>,
    /// Visible transitions whose order/occurrence or place mutations are observable by detectors.
    visible: FixedBitSet,
    /// Transitions touching only non-terminal control places exclusively owned by a
    /// single-token sequential unit.
    trans_is_unit_private: FixedBitSet,
}

#[inline]
fn is_observable_place_role(role: PlaceRoleKind) -> bool {
    role.is_resource()
        || matches!(
            role,
            PlaceRoleKind::FuncEnd(_)
                | PlaceRoleKind::ContendWait { .. }
                | PlaceRoleKind::ParkWait { .. }
        )
}

#[derive(Default)]
struct PlaceConflictBuckets {
    /// Transitions with `Input(_)` or `Read(_)` on this place.
    inputs_and_reads: Vec<TransId>,
    /// Transitions with `Input(_)`, `Reset`, or `BroadcastTo(src = this)` on this place.
    drainers: Vec<TransId>,
    /// Transitions with `Reset` or `BroadcastTo(src = this)` (no token precondition on this place).
    non_consuming_drainers: Vec<TransId>,
    /// Transitions with `Inhibitor(_)` on this place.
    inhibitors: Vec<TransId>,
    /// Transitions with `Output(_)` on this place or `BroadcastTo(dst = this)`.
    producers: Vec<TransId>,
}

fn mark_bipartite_conflict(conflict: &mut [FixedBitSet], a: &[TransId], b: &[TransId]) {
    for &t1 in a {
        for &t2 in b {
            if t1 != t2 {
                conflict[t1.index()].insert(t2.index());
                conflict[t2.index()].insert(t1.index());
            }
        }
    }
}

impl StaticPor {
    /// Precomputes static dependency, conflict, visibility, and unit-privacy tables for `net`.
    pub fn build(net: &CompiledNet, extra_visible: &[TransId]) -> Self {
        let num_trans = net.num_transitions();
        let num_places = net.num_places();
        let mut dependent = vec![FixedBitSet::with_capacity(num_trans); num_trans];
        let mut input_conflict = vec![FixedBitSet::with_capacity(num_trans); num_trans];
        let mut visible = FixedBitSet::with_capacity(num_trans);

        for t in net.transitions() {
            if t.label.action.is_observable() {
                visible.insert(t.id.index());
            }
        }
        for &t in extra_visible {
            if t.index() < num_trans {
                visible.insert(t.id_u());
            }
        }

        // Group transitions touching each place. Two transitions on the same place
        // are independent ONLY if both have purely non-mutating `Read` arcs on it.
        let mut by_place: FxHashMap<PlaceId, Vec<(TransId, bool /*mutates_or_inhibits*/)>> =
            FxHashMap::default();
        let mut conflict_by_place: FxHashMap<PlaceId, PlaceConflictBuckets> = FxHashMap::default();

        // Track unit ownership per place and sequential single-token invariant per ExecUnitId.
        let mut place_touch_unit: Vec<(bool /*mixed*/, Option<ExecUnitId>)> =
            vec![(false, None); num_places];
        let mut unit_ctrl_places: FxHashMap<ExecUnitId, Vec<PlaceId>> = FxHashMap::default();
        for p in net.places() {
            match p.label.role {
                PlaceRoleKind::FuncStart(u)
                | PlaceRoleKind::Control(u)
                | PlaceRoleKind::ContendWait { unit: u, .. }
                | PlaceRoleKind::ParkWait { unit: u, .. }
                | PlaceRoleKind::FuncEnd(u) => {
                    unit_ctrl_places
                        .entry(u)
                        .or_default()
                        .push(PlaceId(p.id.index() as u32));
                }
                _ => {}
            }
        }

        let mut record_touch = |pid: PlaceId, u: Option<ExecUnitId>| {
            let slot = &mut place_touch_unit[pid.index()];
            match (slot.0, slot.1, u) {
                (true, _, _) => {}
                (_, _, None) => {
                    slot.0 = true;
                    slot.1 = None;
                }
                (false, None, Some(uid)) => {
                    slot.1 = Some(uid);
                }
                (false, Some(prev), Some(uid)) if prev != uid => {
                    slot.0 = true;
                    slot.1 = None;
                }
                _ => {}
            }
        };

        let mut shm_by_res: FxHashMap<ResourceId, Vec<(TransId, bool /*is_write*/)>> =
            FxHashMap::default();
        for t in net.transitions() {
            let tid = TransId(t.id.index() as u32);
            let t_unit = t.label.unit;
            if let SemanticAction::SharedMem(evs) = &t.label.action {
                for ev in evs {
                    shm_by_res
                        .entry(ev.res)
                        .or_default()
                        .push((tid, ev.is_write));
                }
            }

            // C2 visibility check: any transition (even `NoopControl`) that mutates an observable
            // place role, mutates another unit's active control place, or alters its own unit's
            // active control-token presence MUST be marked visible.
            let mut mutates_observable = false;
            let mut in_active_self = false;
            let mut out_active_self = false;

            for arc in net.arcs_of_trans(tid) {
                let mutates = !matches!(arc.kind, NetArcKind::Read(_));
                by_place.entry(arc.place).or_default().push((tid, mutates));
                record_touch(arc.place, t_unit);

                let buckets = conflict_by_place.entry(arc.place).or_default();
                let src_role = net.place_role(arc.place);
                match arc.kind {
                    NetArcKind::Input(_) => {
                        buckets.inputs_and_reads.push(tid);
                        buckets.drainers.push(tid);
                        if is_observable_place_role(src_role) {
                            mutates_observable = true;
                        } else if let PlaceRoleKind::Control(v) | PlaceRoleKind::FuncStart(v) =
                            src_role
                        {
                            if t_unit == Some(v) {
                                in_active_self = true;
                            } else {
                                mutates_observable = true;
                            }
                        }
                    }
                    NetArcKind::Output(_) => {
                        buckets.producers.push(tid);
                        if is_observable_place_role(src_role) {
                            mutates_observable = true;
                        } else if let PlaceRoleKind::Control(v) | PlaceRoleKind::FuncStart(v) =
                            src_role
                        {
                            if t_unit == Some(v) {
                                out_active_self = true;
                            } else {
                                mutates_observable = true;
                            }
                        }
                    }
                    NetArcKind::Read(_) => {
                        buckets.inputs_and_reads.push(tid);
                    }
                    NetArcKind::Inhibitor(_) => {
                        buckets.inhibitors.push(tid);
                    }
                    NetArcKind::Reset => {
                        buckets.drainers.push(tid);
                        buckets.non_consuming_drainers.push(tid);
                        if is_observable_place_role(src_role) {
                            mutates_observable = true;
                        } else if let PlaceRoleKind::Control(v) | PlaceRoleKind::FuncStart(v) =
                            src_role
                        {
                            if t_unit == Some(v) {
                                in_active_self = true;
                            } else {
                                mutates_observable = true;
                            }
                        }
                    }
                    NetArcKind::BroadcastTo(target) => {
                        buckets.drainers.push(tid);
                        buckets.non_consuming_drainers.push(tid);
                        if is_observable_place_role(src_role) {
                            mutates_observable = true;
                        } else if let PlaceRoleKind::Control(v) | PlaceRoleKind::FuncStart(v) =
                            src_role
                        {
                            if t_unit == Some(v) {
                                in_active_self = true;
                            } else {
                                mutates_observable = true;
                            }
                        }

                        by_place.entry(target).or_default().push((tid, true));
                        record_touch(target, t_unit);
                        conflict_by_place
                            .entry(target)
                            .or_default()
                            .producers
                            .push(tid);
                        let dst_role = net.place_role(target);
                        if is_observable_place_role(dst_role) {
                            mutates_observable = true;
                        } else if let PlaceRoleKind::Control(v) | PlaceRoleKind::FuncStart(v) =
                            dst_role
                        {
                            if t_unit == Some(v) {
                                out_active_self = true;
                            } else {
                                mutates_observable = true;
                            }
                        }
                    }
                }
            }

            if mutates_observable || (in_active_self != out_active_self) {
                visible.insert(tid.index());
            }
        }

        for list in shm_by_res.values() {
            for i in 0..list.len() {
                let (t1, w1) = list[i];
                for &(t2, w2) in &list[(i + 1)..] {
                    if t1 != t2 && (w1 || w2) {
                        dependent[t1.index()].insert(t2.index());
                        dependent[t2.index()].insert(t1.index());
                    }
                }
            }
        }

        for list in by_place.values() {
            for i in 0..list.len() {
                let (t1, m1) = list[i];
                for &(t2, m2) in &list[(i + 1)..] {
                    if t1 != t2 && (m1 || m2) {
                        dependent[t1.index()].insert(t2.index());
                        dependent[t2.index()].insert(t1.index());
                    }
                }
            }
        }

        // Populate `input_conflict` with every conflict hazard EXCEPT sequential
        // `Output(p) -> Input(p)/Read(p)` hand-offs (which Path A handles via the
        // single-token sequential unit invariant).
        for b in conflict_by_place.values() {
            mark_bipartite_conflict(&mut input_conflict, &b.inputs_and_reads, &b.drainers);
            mark_bipartite_conflict(&mut input_conflict, &b.drainers, &b.drainers);
            mark_bipartite_conflict(&mut input_conflict, &b.producers, &b.inhibitors);
            mark_bipartite_conflict(&mut input_conflict, &b.producers, &b.non_consuming_drainers);
            mark_bipartite_conflict(&mut input_conflict, &b.inhibitors, &b.drainers);
        }

        // Verify per-unit sequential single-token invariant over `unit_ctrl_places`:
        // 1. Sum of initial tokens across `ctrl(u)` <= 1.
        // 2. No `BroadcastTo` targets any place in `ctrl(u)`.
        // 3. Every transition touching `ctrl(u)` via `Input`, `Output`, `Read`, `Inhibitor`,
        //    `Reset`, or `BroadcastTo` MUST consume `Input(1)` from `ctrl(u)` and produce at
        //    most 1 token into `ctrl(u)`. Any non-consuming `Read`/`Inhibitor`/`Reset`/`BroadcastTo`
        //    on `ctrl(u)` could be concurrently enabled while `u`'s token sits at another control
        //    place, invalidating Path A's C1 proof.
        let mut ctrl_unit_by_place: FxHashMap<PlaceId, ExecUnitId> = FxHashMap::default();
        let mut unit_is_single_token: FxHashMap<ExecUnitId, bool> = FxHashMap::default();
        for (&u, ps) in &unit_ctrl_places {
            let init_sum: u32 = ps
                .iter()
                .map(|&pid| u32::from(net.place_initial(pid)))
                .sum();
            unit_is_single_token.insert(u, init_sum <= 1);
            for &pid in ps {
                ctrl_unit_by_place.insert(pid, u);
            }
        }
        for t in net.transitions() {
            let tid = TransId(t.id.index() as u32);
            let mut in_by_u: FxHashMap<ExecUnitId, u32> = FxHashMap::default();
            let mut out_by_u: FxHashMap<ExecUnitId, u32> = FxHashMap::default();
            let mut non_consuming_ctrl_touch: FxHashSet<ExecUnitId> = FxHashSet::default();
            for arc in net.arcs_of_trans(tid) {
                if let NetArcKind::BroadcastTo(target) = arc.kind
                    && let Some(&u) = ctrl_unit_by_place.get(&target)
                {
                    unit_is_single_token.insert(u, false);
                }
                let Some(&u) = ctrl_unit_by_place.get(&arc.place) else {
                    continue;
                };
                match arc.kind {
                    NetArcKind::Input(w) => {
                        *in_by_u.entry(u).or_default() += u32::from(w);
                    }
                    NetArcKind::Output(w) => {
                        *out_by_u.entry(u).or_default() += u32::from(w);
                    }
                    NetArcKind::Read(_)
                    | NetArcKind::Inhibitor(_)
                    | NetArcKind::Reset
                    | NetArcKind::BroadcastTo(_) => {
                        non_consuming_ctrl_touch.insert(u);
                    }
                }
            }
            for (&u, &outs) in &out_by_u {
                let ins = in_by_u.get(&u).copied().unwrap_or(0);
                if outs > 1 || (ins != 1 && outs > 0) {
                    unit_is_single_token.insert(u, false);
                }
            }
            for (&u, &ins) in &in_by_u {
                if ins != 1 {
                    unit_is_single_token.insert(u, false);
                }
            }
            for u in non_consuming_ctrl_touch {
                let ins = in_by_u.get(&u).copied().unwrap_or(0);
                if ins != 1 {
                    unit_is_single_token.insert(u, false);
                }
            }
        }

        // Only non-terminal `Control(u)` and `FuncStart(u)` places qualify for `place_sole_unit`.
        // `FuncEnd(u)` is intentionally excluded so returning into a terminal place is never
        // treated as a unit-private invisible step (preserving `PN009` OrphanedTask under POR).
        let mut place_sole_unit: Vec<Option<ExecUnitId>> = vec![None; num_places];
        for (pi, p) in net.places().iter().enumerate() {
            if let PlaceRoleKind::Control(u) | PlaceRoleKind::FuncStart(u) = p.label.role
                && !place_touch_unit[pi].0
                && place_touch_unit[pi].1 == Some(u)
                && unit_is_single_token.get(&u).copied().unwrap_or(false)
            {
                place_sole_unit[pi] = Some(u);
            }
        }

        let mut trans_is_unit_private = FixedBitSet::with_capacity(num_trans);
        for t in net.transitions() {
            let tid = TransId(t.id.index() as u32);
            let Some(u) = t.label.unit else {
                continue;
            };
            let mut has_arc = false;
            let mut all_private = true;
            for arc in net.arcs_of_trans(tid) {
                has_arc = true;
                if matches!(arc.kind, NetArcKind::Reset | NetArcKind::BroadcastTo(_))
                    || place_sole_unit[arc.place.index()] != Some(u)
                {
                    all_private = false;
                    break;
                }
            }
            if has_arc && all_private {
                trans_is_unit_private.insert(tid.index());
            }
        }

        Self {
            num_trans,
            dependent,
            input_conflict,
            visible,
            trans_is_unit_private,
        }
    }

    /// Returns `true` iff transitions `t1` and `t2` are statically independent (commute and
    /// cannot disable each other).
    #[inline]
    pub fn are_independent(&self, t1: TransId, t2: TransId) -> bool {
        if t1 == t2 {
            return false;
        }
        !self.dependent[t1.index()].contains(t2.index())
    }

    /// Returns `true` iff `t` is observable under POR condition `C2`.
    #[inline]
    pub fn is_visible(&self, t: TransId) -> bool {
        self.visible.contains(t.index())
    }

    /// Returns the bitset of transitions statically dependent on `t`.
    #[inline]
    pub fn dependent_set(&self, t: TransId) -> &FixedBitSet {
        &self.dependent[t.index()]
    }
}

impl<S, A: unipn::ActionTransition> unipn::IndependenceRelation<S, A> for StaticPor {
    fn are_dependent(&self, _state: &S, a1: &A, a2: &A) -> bool {
        let i1 = a1.transition_id().index();
        let i2 = a2.transition_id().index();
        if i1 >= self.num_trans || i2 >= self.num_trans {
            return true;
        }
        !self.are_independent(TransId(i1 as u32), TransId(i2 as u32))
    }

    fn is_visible(&self, _state: &S, action: &A) -> bool {
        let idx = action.transition_id().index();
        if idx >= self.num_trans {
            return true;
        }
        StaticPor::is_visible(self, TransId(idx as u32))
    }
}

impl StaticPor {

    /// Select a sound ample subset of `enabled` transitions for the current state under
    /// branching-time constraints (`PorMode::Branching`).
    pub fn select_ample(&self, enabled: &[TransId], net: &CompiledNet) -> Vec<TransId> {
        self.select_ample_for_mode(enabled, net, PorMode::Branching)
    }

    /// Select a sound ample subset tailored to `mode`:
    /// - Path A (unit-private local closure over `input_conflict`): safe because every place
    ///   touched belongs exclusively to a single-token sequential unit `u`.
    /// - Path B (general static dependency closure over `dependent`).
    /// Under `PorMode::Branching`, C4 further requires `|ample| == 1` whenever `ample != enabled`.
    pub fn select_ample_for_mode(
        &self,
        enabled: &[TransId],
        net: &CompiledNet,
        mode: PorMode,
    ) -> Vec<TransId> {
        if mode == PorMode::Off || enabled.len() <= 1 {
            return enabled.to_vec();
        }
        let mut enabled_bs = FixedBitSet::with_capacity(self.num_trans);
        for &t in enabled {
            enabled_bs.insert(t.index());
        }

        // Path A: Unit-private single-token control steps (sound C0/C1/C2/C4).
        for &seed in enabled {
            if self.is_visible(seed) || !self.trans_is_unit_private.contains(seed.index()) {
                continue;
            }
            let mut closure = FixedBitSet::with_capacity(self.num_trans);
            let mut stack = vec![seed];
            closure.insert(seed.index());
            let mut sound = true;

            while let Some(u) = stack.pop() {
                if self.is_visible(u) || !self.trans_is_unit_private.contains(u.index()) {
                    sound = false;
                    break;
                }
                for conf_idx in self.input_conflict[u.index()].ones() {
                    if !enabled_bs.contains(conf_idx) {
                        sound = false;
                        break;
                    }
                    if !closure.contains(conf_idx) {
                        closure.insert(conf_idx);
                        stack.push(TransId(conf_idx as u32));
                    }
                }
                if !sound {
                    break;
                }
            }

            let count = closure.count_ones(..);
            let ok_card = if mode == PorMode::Branching {
                count == 1
            } else {
                count < enabled.len()
            };
            if sound && ok_card && count < enabled.len() {
                return closure.ones().map(|idx| TransId(idx as u32)).collect();
            }
        }

        // Path B: General static dependency closure fallback.
        for &seed in enabled {
            if self.is_visible(seed) {
                continue;
            }
            let mut closure = FixedBitSet::with_capacity(self.num_trans);
            let mut stack = vec![seed];
            closure.insert(seed.index());
            let mut sound = true;

            while let Some(u) = stack.pop() {
                if self.is_visible(u) {
                    sound = false;
                    break;
                }
                for dep_idx in self.dependent[u.index()].ones() {
                    if !enabled_bs.contains(dep_idx) {
                        let _ = net;
                        sound = false;
                        break;
                    }
                    if !closure.contains(dep_idx) {
                        closure.insert(dep_idx);
                        stack.push(TransId(dep_idx as u32));
                    }
                }
                if !sound {
                    break;
                }
            }

            let count = closure.count_ones(..);
            let ok_card = if mode == PorMode::Branching {
                count == 1
            } else {
                count < enabled.len()
            };
            if sound && ok_card && count < enabled.len() {
                return closure.ones().map(|idx| TransId(idx as u32)).collect();
            }
        }

        enabled.to_vec()
    }
}

trait TransIdExt {
    fn id_u(self) -> usize;
}
impl TransIdExt for TransId {
    fn id_u(self) -> usize {
        self.index()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::{NetBuilder, SharedAccessEvent, SourceAnchorId};

    #[test]
    fn shared_mem_conflicting_transitions_are_dependent() {
        let mut b = NetBuilder::new();
        let u0 = ExecUnitId(0);
        let u1 = ExecUnitId(1);
        let r = ResourceId(7);
        let p0 = b.add_place("p0".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let p0e = b.add_place("p0e".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);
        let p1 = b.add_place("p1".into(), PlaceRoleKind::Control(u1), 1, Some(1), SourceAnchorId::NONE);
        let p1e = b.add_place("p1e".into(), PlaceRoleKind::FuncEnd(u1), 0, Some(1), SourceAnchorId::NONE);

        let tw = b.add_transition(
            "tw".into(),
            Some(u0),
            SemanticAction::SharedMem(vec![SharedAccessEvent {
                res: r,
                is_write: true,
                bb: 0,
                anchor: SourceAnchorId::NONE,
            }]),
            SourceAnchorId::NONE,
        );
        b.add_input(p0, tw, 1);
        b.add_output(tw, p0e, 1);

        let tr = b.add_transition(
            "tr".into(),
            Some(u1),
            SemanticAction::SharedMem(vec![SharedAccessEvent {
                res: r,
                is_write: false,
                bb: 0,
                anchor: SourceAnchorId::NONE,
            }]),
            SourceAnchorId::NONE,
        );
        b.add_input(p1, tr, 1);
        b.add_output(tr, p1e, 1);

        let net = b.build();
        let por = StaticPor::build(&net, &[]);
        assert!(!por.are_independent(tw, tr));
    }

    #[test]
    fn path_a_tracks_read_arc_conflict() {
        let mut b = NetBuilder::new();
        let u0 = ExecUnitId(0);
        let p1 = b.add_place("p1".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let p2 = b.add_place("p2".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let p3 = b.add_place("p3".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let r = b.add_place("r".into(), PlaceRoleKind::ResourcePool(ResourceId(0)), 0, Some(1), SourceAnchorId::NONE);
        let u1 = ExecUnitId(1);
        let u1_p = b.add_place("u1_p".into(), PlaceRoleKind::Control(u1), 1, Some(1), SourceAnchorId::NONE);
        let u1_e = b.add_place("u1_e".into(), PlaceRoleKind::FuncEnd(u1), 0, Some(1), SourceAnchorId::NONE);

        let t1 = b.add_transition("t1".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p1, t1, 1);
        b.add_output(t1, p2, 1);

        // Visible transition guarding on Read(p1) + unavailable r.
        let t_obs = b.add_transition(
            "t_obs".into(),
            Some(u0),
            SemanticAction::AcquireEnter {
                unit: u0,
                res: ResourceId(0),
                is_write: true,
            },
            SourceAnchorId::NONE,
        );
        b.add_arc(p1, t_obs, NetArcKind::Read(1));
        b.add_input(r, t_obs, 1);
        b.add_output(t_obs, p3, 1);

        let t_other = b.add_transition("t_other".into(), Some(u1), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(u1_p, t_other, 1);
        b.add_output(t_other, u1_e, 1);

        let net = b.build();
        let por = StaticPor::build(&net, &[]);
        let ample = por.select_ample_for_mode(&[t1, t_other], &net, PorMode::Safety);
        assert!(
            !ample.contains(&t1) || ample.len() == 2,
            "Path A must not select singleton {{t1}} when t_obs reads p1 and is disabled, got {ample:?}"
        );
    }

    #[test]
    fn path_a_rejects_output_vs_inhibitor_conflict() {
        use crate::engine::{ExploreConfig, explore};

        let mut b = NetBuilder::new();
        let u0 = ExecUnitId(0);
        let u1 = ExecUnitId(1);
        let p0 = b.add_place("u0_0".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let p1 = b.add_place("u0_1".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let p_end = b.add_place("u0_end".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);
        let r_trig = b.add_place("r_trig".into(), PlaceRoleKind::ResourcePool(ResourceId(0)), 0, Some(1), SourceAnchorId::NONE);
        let r_hit = b.add_place("r_hit".into(), PlaceRoleKind::ResourcePool(ResourceId(1)), 0, Some(1), SourceAnchorId::NONE);
        let q0 = b.add_place("u1_0".into(), PlaceRoleKind::Control(u1), 1, Some(1), SourceAnchorId::NONE);
        let q_end = b.add_place("u1_end".into(), PlaceRoleKind::FuncEnd(u1), 0, Some(1), SourceAnchorId::NONE);

        let t1 = b.add_transition("t1".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p0, t1, 1);
        b.add_output(t1, p1, 1);

        let t2 = b.add_transition("t2".into(), Some(u0), SemanticAction::FuncReturn { unit: u0 }, SourceAnchorId::NONE);
        b.add_input(p1, t2, 1);
        b.add_output(t2, p_end, 1);

        // Same-unit transition with Inhibitor(p1) + Input(r_trig), NO Input from ctrl(u0):
        // firing t1 produces p1 and DISABLES t_inh!
        let t_inh = b.add_transition("t_inh".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_arc(p1, t_inh, NetArcKind::Inhibitor(1));
        b.add_input(r_trig, t_inh, 1);
        b.add_output(t_inh, r_hit, 1);

        let t_u1 = b.add_transition("t_u1".into(), Some(u1), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(q0, t_u1, 1);
        b.add_output(t_u1, r_trig, 1);
        b.add_output(t_u1, q_end, 1);

        let net = b.build();
        let por = StaticPor::build(&net, &[]);
        let ample = por.select_ample_for_mode(&[t1, t_u1], &net, PorMode::Branching);
        assert_eq!(ample.len(), 2, "Path A must not pick singleton {{t1}} when Inhibitor(p1) conflicts");

        for mode in [PorMode::Off, PorMode::Branching, PorMode::Safety] {
            let g = explore(
                &net,
                &ExploreConfig {
                    por_mode: mode,
                    ..ExploreConfig::default()
                },
                &[],
            );
            let reached = g.states.iter().any(|m| m.tokens(&g.layout, r_hit) > 0);
            assert!(reached, "mode {mode:?} must preserve reachability of r_hit before t1 inhibits t_inh");
        }
    }

    #[test]
    fn path_a_rejects_input_and_output_vs_reset_and_broadcast() {
        use crate::engine::{ExploreConfig, explore};

        let u0 = ExecUnitId(0);
        let u1 = ExecUnitId(1);

        // Test both Input(p0) vs Reset/BroadcastTo(p0) and Output(p1) vs Reset/BroadcastTo(p1).
        for &(target_p1, use_broadcast) in &[(false, false), (false, true), (true, false), (true, true)] {
            let mut b = NetBuilder::new();
            let p0 = b.add_place("p0".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
            let p1 = b.add_place("p1".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
            let p_end = b.add_place("p_end".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);
            let p_bcast_dst = b.add_place("bcast_dst".into(), PlaceRoleKind::ResourcePool(ResourceId(2)), 0, Some(1), SourceAnchorId::NONE);
            let r_trig = b.add_place("r_trig".into(), PlaceRoleKind::ResourcePool(ResourceId(0)), 0, Some(1), SourceAnchorId::NONE);
            let q0 = b.add_place("q0".into(), PlaceRoleKind::Control(u1), 1, Some(1), SourceAnchorId::NONE);
            let q_end = b.add_place("q_end".into(), PlaceRoleKind::FuncEnd(u1), 0, Some(1), SourceAnchorId::NONE);

            let t1 = b.add_transition("t1".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
            b.add_input(p0, t1, 1);
            b.add_output(t1, p1, 1);

            let t2 = b.add_transition("t2".into(), Some(u0), SemanticAction::FuncReturn { unit: u0 }, SourceAnchorId::NONE);
            b.add_input(p1, t2, 1);
            b.add_output(t2, p_end, 1);

            let t_drain = b.add_transition("t_drain".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
            b.add_input(r_trig, t_drain, 1);
            let victim = if target_p1 { p1 } else { p0 };
            if use_broadcast {
                b.add_arc(victim, t_drain, NetArcKind::BroadcastTo(p_bcast_dst));
            } else {
                b.add_arc(victim, t_drain, NetArcKind::Reset);
            }

            let t_u1 = b.add_transition("t_u1".into(), Some(u1), SemanticAction::NoopControl, SourceAnchorId::NONE);
            b.add_input(q0, t_u1, 1);
            b.add_output(t_u1, r_trig, 1);
            b.add_output(t_u1, q_end, 1);

            let net = b.build();
            let por = StaticPor::build(&net, &[]);
            let ample = por.select_ample_for_mode(&[t1, t_u1], &net, PorMode::Branching);
            assert_eq!(
                ample.len(),
                2,
                "Path A must not pick singleton {{t1}} for target_p1={target_p1}, use_broadcast={use_broadcast}"
            );

            let g_off = explore(&net, &ExploreConfig { por_mode: PorMode::Off, ..ExploreConfig::default() }, &[]);
            let g_br = explore(&net, &ExploreConfig { por_mode: PorMode::Branching, ..ExploreConfig::default() }, &[]);
            let off_drained = g_off.states.iter().any(|m| {
                m.tokens(&g_off.layout, p0) == 0
                    && m.tokens(&g_off.layout, p1) == 0
                    && m.tokens(&g_off.layout, p_end) == 0
            });
            let br_drained = g_br.states.iter().any(|m| {
                m.tokens(&g_br.layout, p0) == 0
                    && m.tokens(&g_br.layout, p1) == 0
                    && m.tokens(&g_br.layout, p_end) == 0
            });
            assert!(off_drained);
            assert_eq!(
                off_drained, br_drained,
                "Branching POR must preserve drained state for target_p1={target_p1}, use_broadcast={use_broadcast}"
            );
        }
    }

    #[test]
    fn c2_marks_observable_place_mutations_visible_and_preserves_orphaned_task_states() {
        use crate::engine::{ExploreConfig, explore};

        let mut b = NetBuilder::new();
        let u_main = ExecUnitId(0);
        let u_bg = ExecUnitId(1);
        let r0 = ResourceId(0);

        let m0 = b.add_place("m0".into(), PlaceRoleKind::Control(u_main), 1, Some(1), SourceAnchorId::NONE);
        let m1 = b.add_place("m1".into(), PlaceRoleKind::Control(u_main), 0, Some(1), SourceAnchorId::NONE);
        let m_end = b.add_place("m_end".into(), PlaceRoleKind::FuncEnd(u_main), 0, Some(1), SourceAnchorId::NONE);

        let w0 = b.add_place("w0".into(), PlaceRoleKind::Control(u_bg), 1, Some(1), SourceAnchorId::NONE);
        let w1 = b.add_place("w1".into(), PlaceRoleKind::Control(u_bg), 0, Some(1), SourceAnchorId::NONE);
        let w_end = b.add_place("w_end".into(), PlaceRoleKind::FuncEnd(u_bg), 0, Some(1), SourceAnchorId::NONE);

        // Additional observable places mutated by NoopControl transitions.
        let p_res = b.add_place("res".into(), PlaceRoleKind::ResourcePool(r0), 0, Some(1), SourceAnchorId::NONE);
        let p_wait = b.add_place("wait".into(), PlaceRoleKind::ContendWait { unit: u_bg, res: r0 }, 0, Some(1), SourceAnchorId::NONE);
        let p_park = b.add_place("park".into(), PlaceRoleKind::ParkWait { unit: u_bg, res: r0 }, 0, Some(1), SourceAnchorId::NONE);

        // All transitions use `NoopControl` intentionally to test place-role-based C2 visibility.
        let tm0 = b.add_transition("tm0".into(), Some(u_main), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(m0, tm0, 1);
        b.add_output(tm0, m1, 1);

        let tm_end = b.add_transition("tm_end".into(), Some(u_main), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(m1, tm_end, 1);
        b.add_output(tm_end, m_end, 1);

        let tw0 = b.add_transition("tw0".into(), Some(u_bg), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(w0, tw0, 1);
        b.add_output(tw0, w1, 1);

        let tw_end = b.add_transition("tw_end".into(), Some(u_bg), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(w1, tw_end, 1);
        b.add_output(tw_end, w_end, 1);

        // Unreachable helper transitions mutating ResourcePool / ContendWait / ParkWait / UnwindSink.
        let p_dead = b.add_place("dead".into(), PlaceRoleKind::Control(ExecUnitId(9)), 0, Some(1), SourceAnchorId::NONE);
        let t_res = b.add_transition("t_res".into(), Some(ExecUnitId(9)), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p_dead, t_res, 1);
        b.add_output(t_res, p_res, 1);

        let t_wait = b.add_transition("t_wait".into(), Some(u_bg), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p_dead, t_wait, 1);
        b.add_output(t_wait, p_wait, 1);

        let t_park = b.add_transition("t_park".into(), Some(u_bg), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p_dead, t_park, 1);
        b.add_output(t_park, p_park, 1);

        let net = b.build();
        let por = StaticPor::build(&net, &[]);
        assert!(!por.is_visible(tm0));
        assert!(!por.is_visible(tw0));
        assert!(por.is_visible(tm_end), "entering FuncEnd must be visible under C2");
        assert!(por.is_visible(tw_end), "entering FuncEnd must be visible under C2");
        assert!(por.is_visible(t_res), "mutating ResourcePool must be visible under C2");
        assert!(por.is_visible(t_wait), "mutating ContendWait must be visible under C2");
        assert!(por.is_visible(t_park), "mutating ParkWait must be visible under C2");

        // Under Branching POR, both `(m_end == 1, w_end == 0)` (PN009 OrphanedTask!)
        // and `(m_end == 0, w_end == 1)` MUST remain reachable, while private steps still reduce.
        let full = explore(&net, &ExploreConfig { por_mode: PorMode::Off, ..ExploreConfig::default() }, &[]);
        let br = explore(&net, &ExploreConfig { por_mode: PorMode::Branching, ..ExploreConfig::default() }, &[]);
        assert!(br.state_count() < full.state_count());
        let main_exits_with_bg_alive = br.states.iter().any(|m| {
            m.tokens(&br.layout, m_end) == 1
                && (m.tokens(&br.layout, w0) == 1 || m.tokens(&br.layout, w1) == 1)
        });
        let bg_exits_with_main_alive = br.states.iter().any(|m| {
            m.tokens(&br.layout, w_end) == 1
                && (m.tokens(&br.layout, m0) == 1 || m.tokens(&br.layout, m1) == 1)
        });
        assert!(main_exits_with_bg_alive, "Branching POR must preserve PN009 OrphanedTask state");
        assert!(bg_exits_with_main_alive, "Branching POR must preserve reverse completion order");
    }
}
