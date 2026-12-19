use fixedbitset::FixedBitSet;
use pn_ir::{CompiledNet, ExecUnitId, NetArcKind, PlaceId, PlaceRoleKind, ResourceId, SemanticAction, TransId};
use rustc_hash::FxHashMap;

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
    /// Transitions sharing an `Input` or conflict hazard with `t`.
    input_conflict: Vec<FixedBitSet>,
    /// Visible transitions whose order/occurrence is observable by detectors.
    visible: FixedBitSet,
    /// Transitions touching only places exclusively owned by a single-token sequential unit.
    trans_is_unit_private: FixedBitSet,
}

impl StaticPor {
    pub fn build(net: &CompiledNet, extra_visible: &[TransId]) -> Self {
        let num_trans = net.transitions.len();
        let num_places = net.places.len();
        let mut dependent = vec![FixedBitSet::with_capacity(num_trans); num_trans];
        let mut input_conflict = vec![FixedBitSet::with_capacity(num_trans); num_trans];
        let mut visible = FixedBitSet::with_capacity(num_trans);

        for t in &net.transitions {
            if t.action.is_observable() {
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
        let mut by_input_place: FxHashMap<PlaceId, Vec<TransId>> = FxHashMap::default();

        // Track unit ownership per place and sequential single-token invariant per ExecUnitId.
        let mut place_touch_unit: Vec<(bool /*mixed*/, Option<ExecUnitId>)> = vec![(false, None); num_places];
        let mut unit_ctrl_places: FxHashMap<ExecUnitId, Vec<PlaceId>> = FxHashMap::default();
        for p in &net.places {
            match p.role {
                PlaceRoleKind::FuncStart(u)
                | PlaceRoleKind::Control(u)
                | PlaceRoleKind::ContendWait { unit: u, .. }
                | PlaceRoleKind::ParkWait { unit: u, .. }
                | PlaceRoleKind::FuncEnd(u) => {
                    unit_ctrl_places.entry(u).or_default().push(p.id);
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
        for t in &net.transitions {
            if let SemanticAction::SharedMem(evs) = &t.action {
                for ev in evs {
                    shm_by_res
                        .entry(ev.res)
                        .or_default()
                        .push((t.id, ev.is_write));
                }
            }
            for arc in net.arcs_of_trans(t.id) {
                let mutates = !matches!(arc.kind, NetArcKind::Read(_));
                by_place.entry(arc.place).or_default().push((t.id, mutates));
                record_touch(arc.place, t.unit);
                if matches!(
                    arc.kind,
                    NetArcKind::Input(_) | NetArcKind::Read(_) | NetArcKind::Inhibitor(_)
                ) {
                    by_input_place.entry(arc.place).or_default().push(t.id);
                }
                if let NetArcKind::BroadcastTo(target) = arc.kind {
                    by_place.entry(target).or_default().push((t.id, true));
                    record_touch(target, t.unit);
                }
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

        for list in by_input_place.values() {
            for i in 0..list.len() {
                let t1 = list[i];
                for &t2 in &list[(i + 1)..] {
                    if t1 != t2 {
                        input_conflict[t1.index()].insert(t2.index());
                        input_conflict[t2.index()].insert(t1.index());
                    }
                }
            }
        }

        // Verify per-unit sequential single-token invariant over `unit_ctrl_places`:
        // sum of initial tokens <= 1 and every transition touching unit u's ctrl places
        // consumes 1 and produces at most 1 ctrl token of u (and no BroadcastTo targets ctrl(u)).
        let mut ctrl_unit_by_place: FxHashMap<PlaceId, ExecUnitId> = FxHashMap::default();
        let mut unit_is_single_token: FxHashMap<ExecUnitId, bool> = FxHashMap::default();
        for (&u, ps) in &unit_ctrl_places {
            let init_sum: u32 = ps.iter().map(|&pid| u32::from(net.places[pid.index()].initial)).sum();
            unit_is_single_token.insert(u, init_sum <= 1);
            for &pid in ps {
                ctrl_unit_by_place.insert(pid, u);
            }
        }
        for t in &net.transitions {
            let mut in_by_u: FxHashMap<ExecUnitId, u32> = FxHashMap::default();
            let mut out_by_u: FxHashMap<ExecUnitId, u32> = FxHashMap::default();
            for arc in net.arcs_of_trans(t.id) {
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
                    NetArcKind::Read(_) | NetArcKind::Inhibitor(_) => {}
                    NetArcKind::Reset | NetArcKind::BroadcastTo(_) => {
                        // Reset only drains tokens, never mints an extra token.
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
        }

        let mut place_sole_unit: Vec<Option<ExecUnitId>> = vec![None; num_places];
        for (pi, p) in net.places.iter().enumerate() {
            if let PlaceRoleKind::Control(u)
            | PlaceRoleKind::FuncStart(u)
            | PlaceRoleKind::FuncEnd(u) = p.role
                && !place_touch_unit[pi].0
                && place_touch_unit[pi].1 == Some(u)
                && unit_is_single_token.get(&u).copied().unwrap_or(false)
            {
                place_sole_unit[pi] = Some(u);
            }
        }

        let mut trans_is_unit_private = FixedBitSet::with_capacity(num_trans);
        for t in &net.transitions {
            let Some(u) = t.unit else {
                continue;
            };
            let mut has_arc = false;
            let mut all_private = true;
            for arc in net.arcs_of_trans(t.id) {
                has_arc = true;
                if matches!(arc.kind, NetArcKind::Reset | NetArcKind::BroadcastTo(_))
                    || place_sole_unit[arc.place.index()] != Some(u)
                {
                    all_private = false;
                    break;
                }
            }
            if has_arc && all_private {
                trans_is_unit_private.insert(t.id.index());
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

    #[inline]
    pub fn are_independent(&self, t1: TransId, t2: TransId) -> bool {
        if t1 == t2 {
            return false;
        }
        !self.dependent[t1.index()].contains(t2.index())
    }

    #[inline]
    pub fn is_visible(&self, t: TransId) -> bool {
        self.visible.contains(t.index())
    }

    #[inline]
    pub fn dependent_set(&self, t: TransId) -> &FixedBitSet {
        &self.dependent[t.index()]
    }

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
    use pn_ir::{NetBuilder, SharedAccessEvent, SourceAnchorId};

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
}
