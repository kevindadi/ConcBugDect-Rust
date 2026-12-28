//! Hybrid bit-packed + bounded `u16` Petri-net marking representation.
//!
//! # Representation & Partitioning Invariant
//! [`NetLayout::from_net`] partitions every place of a [`CompiledNet`] into two disjoint
//! storage classes:
//! - **1-safe places** (`capacity == Some(1) && initial <= 1`): stored as a single bit inside
//!   [`CompactMarking::bits`] (`SmallVec<[u64; 4]>`), allowing up to 256 1-safe control/lock
//!   places to reside inline on the stack with zero heap allocations and single-instruction
//!   word-level enabling/firing checks.
//! - **Multi-token places** (unbounded or `capacity != Some(1)`): stored as dense `u16`
//!   counters in [`CompactMarking::counts`] (`SmallVec<[u16; 4]>`).
//!
//! Capacity clamping and overflow detection (`Output(w)` with `w >= 2` on 1-safe places,
//! `BroadcastTo`, and `Multi` outputs) are enforced during transition firing in
//! [`crate::engine::explore::CompiledEngineNet::fire_enabled_checked`].

use crate::ir::{CompiledNet, PlaceId};
use serde::{Deserialize, Serialize};
use smallvec::SmallVec;

/// Storage location of a single [`PlaceId`] inside a [`CompactMarking`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LayoutPos {
    /// Bit-packed 1-safe place addressed by `bit_idx` (`word = bit_idx >> 6`, `bit = bit_idx & 63`).
    OneSafe { bit_idx: usize },
    /// Bounded or unbounded multi-token counter addressed by `slot_idx` in [`CompactMarking::counts`].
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
    /// Builds the compact place-storage layout for `net`.
    ///
    /// A place is assigned to [`LayoutPos::OneSafe`] iff `capacity == Some(1) && initial <= 1`;
    /// all other places are assigned to [`LayoutPos::Multi`].
    pub fn from_net(net: &CompiledNet) -> Self {
        let mut pos_of = Vec::with_capacity(net.num_places());
        let mut one_safe_places = Vec::new();
        let mut multi_places = Vec::new();

        for (idx, p) in net.places().iter().enumerate() {
            let pid = PlaceId(p.id.index() as u32);
            let init = net.initial.0.get(idx).copied().unwrap_or(0);
            if p.capacity.limit == Some(1) && init <= 1 {
                let bit_idx = one_safe_places.len();
                one_safe_places.push(pid);
                pos_of.push(LayoutPos::OneSafe { bit_idx });
            } else {
                let slot_idx = multi_places.len();
                multi_places.push(pid);
                pos_of.push(LayoutPos::Multi { slot_idx });
            }
        }

        let num_1safe = one_safe_places.len();
        let num_words = num_1safe.div_ceil(64);
        let num_multi = multi_places.len();

        Self {
            num_places: net.num_places(),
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
///
/// Up to 256 one-safe places and 4 multi-token places fit inline on the stack with zero
/// heap allocations, making hashing and equality in the reachability table cache-friendly.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct CompactMarking {
    pub bits: SmallVec<[u64; 4]>,
    pub counts: SmallVec<[u16; 4]>,
}

impl CompactMarking {
    /// Returns the all-zero marking matching `layout`.
    pub fn zero(layout: &NetLayout) -> Self {
        Self {
            bits: smallvec::smallvec![0u64; layout.num_words],
            counts: smallvec::smallvec![0u16; layout.num_multi],
        }
    }

    /// Constructs the initial marking `M_0` from `net.initial`.
    pub fn initial(net: &CompiledNet, layout: &NetLayout) -> Self {
        let mut m = Self::zero(layout);
        for (idx, p) in net.places().iter().enumerate() {
            let init = net.initial.0.get(idx).copied().unwrap_or(0);
            if init > 0 {
                m.set_tokens(
                    layout,
                    PlaceId(p.id.index() as u32),
                    init.min(usize::from(u16::MAX)) as u16,
                );
            }
        }
        m
    }

    /// Reads the current token count `M[p]`.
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

    /// Writes `M[p] = val` (clamped to `{0, 1}` for 1-safe places).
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

    /// Unpacks every place's token count into `out` indexed by `PlaceId::index()`.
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

    /// Allocates and returns a dense `Vec<u16>` of token counts indexed by `PlaceId::index()`.
    pub fn to_vec(&self, layout: &NetLayout) -> Vec<u16> {
        let mut v = vec![0u16; layout.num_places];
        self.unpack_into(layout, &mut v);
        v
    }

    /// Borrows this marking paired with `layout` as a zero-copy [`unipn::CountMarkingView`].
    #[inline]
    pub fn view<'a>(&'a self, layout: &'a NetLayout) -> CompactMarkingView<'a> {
        CompactMarkingView {
            marking: self,
            layout,
        }
    }

    /// Mutably borrows this marking paired with `layout` as a zero-copy
    /// [`unipn::CountMarkingView`] and [`unipn::CountMarkingMut`].
    #[inline]
    pub fn view_mut<'a>(&'a mut self, layout: &'a NetLayout) -> CompactMarkingViewMut<'a> {
        CompactMarkingViewMut {
            marking: self,
            layout,
        }
    }
}

/// Zero-copy read-only view pairing a [`CompactMarking`] with its [`NetLayout`],
/// implementing [`unipn::CountMarkingView`].
#[derive(Debug, Clone, Copy)]
pub struct CompactMarkingView<'a> {
    pub marking: &'a CompactMarking,
    pub layout: &'a NetLayout,
}

/// Zero-copy mutable view pairing a [`CompactMarking`] with its [`NetLayout`],
/// implementing [`unipn::CountMarkingView`] and [`unipn::CountMarkingMut`].
#[derive(Debug)]
pub struct CompactMarkingViewMut<'a> {
    pub marking: &'a mut CompactMarking,
    pub layout: &'a NetLayout,
}

impl unipn::CountMarkingView for CompactMarkingView<'_> {
    fn num_places(&self) -> usize {
        self.layout.num_places
    }

    fn tokens_opt(&self, place: unipn::PlaceId) -> Option<usize> {
        if place.index() < self.layout.num_places {
            Some(usize::from(
                self.marking
                    .tokens(self.layout, PlaceId(place.index() as u32)),
            ))
        } else {
            Some(0)
        }
    }
}

impl unipn::CountMarkingView for CompactMarkingViewMut<'_> {
    fn num_places(&self) -> usize {
        self.layout.num_places
    }

    fn tokens_opt(&self, place: unipn::PlaceId) -> Option<usize> {
        if place.index() < self.layout.num_places {
            Some(usize::from(
                self.marking
                    .tokens(self.layout, PlaceId(place.index() as u32)),
            ))
        } else {
            Some(0)
        }
    }
}

impl unipn::CountMarkingMut for CompactMarkingViewMut<'_> {
    fn set_tokens(&mut self, place: unipn::PlaceId, count: usize) -> bool {
        if place.index() >= self.layout.num_places {
            return false;
        }
        self.marking.set_tokens(
            self.layout,
            PlaceId(place.index() as u32),
            count.min(usize::from(u16::MAX)) as u16,
        );
        true
    }
}
