use fixedbitset::FixedBitSet;
use pn_ir::{CompiledNet, NetArcKind, PlaceId, TransId};
use rustc_hash::FxHashMap;

/// Precomputed static independence and visibility tables for zero-allocation Stubborn/Sleep-Set POR.
#[derive(Debug, Clone)]
pub struct StaticPor {
    num_trans: usize,
    /// `dependent[t]` has bit `u` set iff firing `t` and `u` can interact or disable each other.
    dependent: Vec<FixedBitSet>,
    /// Visible transitions whose order/occurrence is observable by detectors.
    visible: FixedBitSet,
}

impl StaticPor {
    pub fn build(net: &CompiledNet, extra_visible: &[TransId]) -> Self {
        let num_trans = net.transitions.len();
        let mut dependent = vec![FixedBitSet::with_capacity(num_trans); num_trans];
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
        for t in &net.transitions {
            for arc in net.arcs_of_trans(t.id) {
                let mutates = !matches!(arc.kind, NetArcKind::Read(_));
                by_place.entry(arc.place).or_default().push((t.id, mutates));
                if let NetArcKind::BroadcastTo(target) = arc.kind {
                    by_place.entry(target).or_default().push((t.id, true));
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

        Self {
            num_trans,
            dependent,
            visible,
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

    /// Select a sound ample subset of `enabled` transitions for the current state.
    /// Condition C0/C1/C2 (local invisible closed-conflict subset):
    /// picks an enabled invisible transition `seed` whose entire static dependency cluster
    /// among currently enabled transitions contains no visible transitions and has no
    /// external conflict via shared input/inhibitor places. If no strictly smaller
    /// sound subset exists, returns `enabled` intact.
    pub fn select_ample(&self, enabled: &[TransId], net: &CompiledNet) -> Vec<TransId> {
        if enabled.len() <= 1 {
            return enabled.to_vec();
        }
        let mut enabled_bs = FixedBitSet::with_capacity(self.num_trans);
        for &t in enabled {
            enabled_bs.insert(t.index());
        }

        // Candidate seeds: invisible transitions first (cheapest local step).
        for &seed in enabled {
            if self.is_visible(seed) {
                continue;
            }
            // Check if `seed` has any disabled transition statically dependent on it.
            // If every transition dependent on `seed` is either also in our ample closure
            // (and enabled + invisible) or shares NO disabled enabling hazard, the subset
            // is unconditionally ample!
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
                        // A disabled transition depends on `u`: firing `u` might enable or
                        // interact with `dep`, or a future outside firing could enable `dep`
                        // before `u` fires (violating C1). Conservatively reject this seed.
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

            if sound && closure.count_ones(..) < enabled.len() {
                return closure
                    .ones()
                    .map(|idx| TransId(idx as u32))
                    .collect();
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
