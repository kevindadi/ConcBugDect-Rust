use pn_ir::{CompiledNet, PlaceId};
use serde::{Deserialize, Serialize};
use smallvec::SmallVec;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LayoutPos {
    OneSafe { bit_idx: usize },
    Multi { slot_idx: usize },
}

/// Partition of a [`CompiledNet`]'s places into 1-safe bit positions and multi-token `u16` slots.
#[derive(Debug, Clone)]
pub struct NetLayout {
    pub num_places: usize,
    pub num_1safe: usize,
    pub num_words: usize,
    pub num_multi: usize,
    pub pos_of: Vec<LayoutPos>,
    pub one_safe_places: Vec<PlaceId>,
    pub multi_places: Vec<PlaceId>,
}

impl NetLayout {
    pub fn from_net(net: &CompiledNet) -> Self {
        let mut pos_of = Vec::with_capacity(net.places.len());
        let mut one_safe_places = Vec::new();
        let mut multi_places = Vec::new();

        for p in &net.places {
            if p.capacity == Some(1) && p.initial <= 1 {
                let bit_idx = one_safe_places.len();
                one_safe_places.push(p.id);
                pos_of.push(LayoutPos::OneSafe { bit_idx });
            } else {
                let slot_idx = multi_places.len();
                multi_places.push(p.id);
                pos_of.push(LayoutPos::Multi { slot_idx });
            }
        }

        let num_1safe = one_safe_places.len();
        let num_words = num_1safe.div_ceil(64);
        let num_multi = multi_places.len();

        Self {
            num_places: net.places.len(),
            num_1safe,
            num_words,
            num_multi,
            pos_of,
            one_safe_places,
            multi_places,
        }
    }
}

/// Hybrid bit-packed + bounded `u16` Petri-net marking.
/// 256 one-safe places fit in 32 bytes inline on the stack with zero heap allocations.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct CompactMarking {
    pub bits: SmallVec<[u64; 4]>,
    pub counts: SmallVec<[u16; 4]>,
}

impl CompactMarking {
    pub fn zero(layout: &NetLayout) -> Self {
        Self {
            bits: smallvec::smallvec![0u64; layout.num_words],
            counts: smallvec::smallvec![0u16; layout.num_multi],
        }
    }

    pub fn initial(net: &CompiledNet, layout: &NetLayout) -> Self {
        let mut m = Self::zero(layout);
        for p in &net.places {
            if p.initial > 0 {
                m.set_tokens(layout, p.id, p.initial);
            }
        }
        m
    }

    #[inline]
    pub fn tokens(&self, layout: &NetLayout, p: PlaceId) -> u16 {
        match layout.pos_of[p.index()] {
            LayoutPos::OneSafe { bit_idx } => {
                let w = bit_idx >> 6;
                let b = bit_idx & 63;
                ((self.bits[w] >> b) & 1) as u16
            }
            LayoutPos::Multi { slot_idx } => self.counts[slot_idx],
        }
    }

    #[inline]
    pub fn set_tokens(&mut self, layout: &NetLayout, p: PlaceId, val: u16) {
        match layout.pos_of[p.index()] {
            LayoutPos::OneSafe { bit_idx } => {
                let w = bit_idx >> 6;
                let b = bit_idx & 63;
                if val > 0 {
                    self.bits[w] |= 1u64 << b;
                } else {
                    self.bits[w] &= !(1u64 << b);
                }
            }
            LayoutPos::Multi { slot_idx } => {
                self.counts[slot_idx] = val;
            }
        }
    }

    pub fn unpack_into(&self, layout: &NetLayout, out: &mut [u16]) {
        debug_assert_eq!(out.len(), layout.num_places);
        for (bit_idx, &pid) in layout.one_safe_places.iter().enumerate() {
            let w = bit_idx >> 6;
            let b = bit_idx & 63;
            out[pid.index()] = ((self.bits[w] >> b) & 1) as u16;
        }
        for (slot_idx, &pid) in layout.multi_places.iter().enumerate() {
            out[pid.index()] = self.counts[slot_idx];
        }
    }

    pub fn to_vec(&self, layout: &NetLayout) -> Vec<u16> {
        let mut v = vec![0u16; layout.num_places];
        self.unpack_into(layout, &mut v);
        v
    }
}
