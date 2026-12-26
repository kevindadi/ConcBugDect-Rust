//! Inclusion-based (Andersen) pointer-analysis solver using:
//! - Adaptive [`PtsSet`]: zero-allocation inline sorted `SmallVec<[LocId; 4]>` for
//!   sparse nodes (the vast majority of Rust MIR locals have 0–4 pointees) upgrading
//!   automatically to `RoaringBitmap` for dense hubs and cyclic clusters,
//! - Delta/difference propagation (`delta = pts[n] \ old_pts[n]`),
//! - Offline iterative Tarjan SCC cycle collapse with topological wave seeding,
//! - Online Lazy Cycle Detection (LCD, Hardekopf & Lin PLDI 2007) for dynamic Load/Store cycles,
//! - Persistent incremental [`SolverState`] across indirect/virtual-call fixed-point rounds.
//!
//! Pointee values stored inside [`PtsSet`]s are NEVER remapped through the
//! Union-Find structure: collapsing two copy-equivalent pointer variables `u` and `v`
//! equates `pts(u) == pts(v)` while preserving distinct location identities for
//! `AddressOf` and field `Offset` projections.

use std::collections::VecDeque;

use roaring::RoaringBitmap;
use rustc_data_structures::fx::{FxHashMap, FxHashSet};
use smallvec::{SmallVec, smallvec};

use super::constraint::{Constraint, ConstraintSet};
use super::loc::{FIELD_DEPTH_CAP, FieldPath, LocArena, LocId, ProjElem};

/// Per-search node visit cap for online Lazy Cycle Detection so a non-cyclic
/// reachable region never stalls propagation. Any SCC already completed before
/// hitting the cap is still soundly collapsed.
const LCD_VISIT_BUDGET: usize = 4096;

/// Inline capacity of [`PtsSet::Small`] before upgrading to `RoaringBitmap`.
const PTS_INLINE_CAP: usize = 4;

/// Adaptive points-to set: inline sorted `SmallVec` for sparse nodes (zero heap
/// allocation for <= 4 pointees) upgrading seamlessly to `RoaringBitmap` for
/// dense hubs and cyclic pools.
#[derive(Clone, Default, Debug)]
pub enum PtsSet {
    #[default]
    Empty,
    Small(SmallVec<[LocId; PTS_INLINE_CAP]>),
    Large(RoaringBitmap),
}

impl PartialEq for PtsSet {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        if self.len() != other.len() {
            return false;
        }
        match (self, other) {
            (PtsSet::Empty, PtsSet::Empty) => true,
            (PtsSet::Small(a), PtsSet::Small(b)) => a == b,
            (PtsSet::Large(a), PtsSet::Large(b)) => a == b,
            (PtsSet::Small(a), PtsSet::Large(b)) | (PtsSet::Large(b), PtsSet::Small(a)) => {
                a.iter().all(|&x| b.contains(x))
            }
            _ => false,
        }
    }
}

impl Eq for PtsSet {}

/// Zero-allocation iterator yielding `LocId`s in ascending order.
pub enum PtsIter<'a> {
    Empty,
    Small(std::slice::Iter<'a, LocId>),
    Large(roaring::bitmap::Iter<'a>),
}

impl Iterator for PtsIter<'_> {
    type Item = LocId;

    #[inline]
    fn next(&mut self) -> Option<LocId> {
        match self {
            PtsIter::Empty => None,
            PtsIter::Small(it) => it.next().copied(),
            PtsIter::Large(it) => it.next(),
        }
    }
}

impl PtsSet {
    #[inline]
    pub fn is_empty(&self) -> bool {
        match self {
            PtsSet::Empty => true,
            PtsSet::Small(v) => v.is_empty(),
            PtsSet::Large(bm) => bm.is_empty(),
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        match self {
            PtsSet::Empty => 0,
            PtsSet::Small(v) => v.len(),
            PtsSet::Large(bm) => bm.len() as usize,
        }
    }

    #[inline]
    pub fn clear(&mut self) {
        *self = PtsSet::Empty;
    }

    #[inline]
    pub fn contains(&self, x: LocId) -> bool {
        match self {
            PtsSet::Empty => false,
            PtsSet::Small(v) => v.binary_search(&x).is_ok(),
            PtsSet::Large(bm) => bm.contains(x),
        }
    }

    #[inline]
    pub fn iter(&self) -> PtsIter<'_> {
        match self {
            PtsSet::Empty => PtsIter::Empty,
            PtsSet::Small(v) => PtsIter::Small(v.iter()),
            PtsSet::Large(bm) => PtsIter::Large(bm.iter()),
        }
    }

    #[inline]
    pub fn insert(&mut self, x: LocId) -> bool {
        match self {
            PtsSet::Empty => {
                *self = PtsSet::Small(smallvec![x]);
                true
            }
            PtsSet::Small(v) => match v.binary_search(&x) {
                Ok(_) => false,
                Err(pos) => {
                    if v.len() < PTS_INLINE_CAP {
                        v.insert(pos, x);
                    } else {
                        let mut bm = RoaringBitmap::new();
                        for &e in v.iter() {
                            bm.insert(e);
                        }
                        bm.insert(x);
                        *self = PtsSet::Large(bm);
                    }
                    true
                }
            },
            PtsSet::Large(bm) => bm.insert(x),
        }
    }

    #[inline]
    pub fn is_disjoint(&self, other: &Self) -> bool {
        match (self, other) {
            (PtsSet::Empty, _) | (_, PtsSet::Empty) => true,
            (PtsSet::Small(a), PtsSet::Small(b)) => {
                let (mut i, mut j) = (0, 0);
                while i < a.len() && j < b.len() {
                    if a[i] == b[j] {
                        return false;
                    } else if a[i] < b[j] {
                        i += 1;
                    } else {
                        j += 1;
                    }
                }
                true
            }
            (PtsSet::Small(v), PtsSet::Large(bm)) | (PtsSet::Large(bm), PtsSet::Small(v)) => {
                v.iter().all(|&x| !bm.contains(x))
            }
            (PtsSet::Large(a), PtsSet::Large(b)) => a.is_disjoint(b),
        }
    }

    #[inline]
    pub fn is_subset(&self, other: &Self) -> bool {
        if self.len() > other.len() {
            return false;
        }
        match (self, other) {
            (PtsSet::Empty, _) => true,
            (_, PtsSet::Empty) => false,
            (PtsSet::Small(a), PtsSet::Small(b)) => a.iter().all(|x| b.binary_search(x).is_ok()),
            (PtsSet::Small(a), PtsSet::Large(b)) => a.iter().all(|&x| b.contains(x)),
            (PtsSet::Large(a), PtsSet::Small(b)) => a.iter().all(|x| b.binary_search(&x).is_ok()),
            (PtsSet::Large(a), PtsSet::Large(b)) => a.is_subset(b),
        }
    }

    /// Union `other` into `self`. Returns `true` if `self` gained at least one
    /// new element.
    #[inline]
    pub fn union_assign(&mut self, other: &Self) -> bool {
        match other {
            PtsSet::Empty => false,
            PtsSet::Small(ov) => match self {
                PtsSet::Empty => {
                    *self = PtsSet::Small(ov.clone());
                    !ov.is_empty()
                }
                PtsSet::Small(sv) => {
                    // Fast inline sorted merge when combined cardinality fits inline.
                    let before = sv.len();
                    for &x in ov.iter() {
                        if let Err(pos) = sv.binary_search(&x) {
                            if sv.len() < PTS_INLINE_CAP {
                                sv.insert(pos, x);
                            } else {
                                let mut bm = RoaringBitmap::new();
                                for &e in sv.iter() {
                                    bm.insert(e);
                                }
                                for &e in ov.iter() {
                                    bm.insert(e);
                                }
                                *self = PtsSet::Large(bm);
                                return true;
                            }
                        }
                    }
                    sv.len() > before
                }
                PtsSet::Large(bm) => {
                    let mut changed = false;
                    for &x in ov.iter() {
                        changed |= bm.insert(x);
                    }
                    changed
                }
            },
            PtsSet::Large(obm) => match self {
                PtsSet::Empty => {
                    if obm.is_empty() {
                        false
                    } else {
                        *self = PtsSet::Large(obm.clone());
                        true
                    }
                }
                PtsSet::Small(sv) => {
                    let before = sv.len();
                    let mut bm = obm.clone();
                    for &x in sv.iter() {
                        bm.insert(x);
                    }
                    let grew = bm.len() as usize > before;
                    *self = PtsSet::Large(bm);
                    grew
                }
                PtsSet::Large(bm) => {
                    let before = bm.len();
                    *bm |= obm;
                    bm.len() > before
                }
            },
        }
    }

    /// Owned union (avoids cloning `RoaringBitmap` when moving `m_pts` in `merge_scc`).
    fn union_from_owned(&mut self, other: Self) {
        match other {
            PtsSet::Empty => {}
            PtsSet::Small(ov) => {
                let _ = self.union_assign(&PtsSet::Small(ov));
            }
            PtsSet::Large(mut obm) => match self {
                PtsSet::Empty => *self = PtsSet::Large(obm),
                PtsSet::Small(sv) => {
                    for &x in sv.iter() {
                        obm.insert(x);
                    }
                    *self = PtsSet::Large(obm);
                }
                PtsSet::Large(bm) => {
                    *bm |= obm;
                }
            },
        }
    }

    /// Intersect `self` with `other` in place (used for `old_pts` during SCC merge).
    fn intersect_assign(&mut self, other: &Self) {
        match (&mut *self, other) {
            (PtsSet::Empty, _) => {}
            (_, PtsSet::Empty) => *self = PtsSet::Empty,
            (PtsSet::Small(sv), PtsSet::Small(ov)) => {
                sv.retain(|x| ov.binary_search(x).is_ok());
                if sv.is_empty() {
                    *self = PtsSet::Empty;
                }
            }
            (PtsSet::Small(sv), PtsSet::Large(obm)) => {
                sv.retain(|x| obm.contains(*x));
                if sv.is_empty() {
                    *self = PtsSet::Empty;
                }
            }
            (PtsSet::Large(bm), PtsSet::Small(ov)) => {
                let mut kept: SmallVec<[LocId; PTS_INLINE_CAP]> = SmallVec::new();
                for &x in ov.iter() {
                    if bm.contains(x) {
                        kept.push(x);
                    }
                }
                *self = if kept.is_empty() {
                    PtsSet::Empty
                } else {
                    PtsSet::Small(kept)
                };
            }
            (PtsSet::Large(bm), PtsSet::Large(obm)) => {
                *bm &= obm;
                if bm.is_empty() {
                    *self = PtsSet::Empty;
                }
            }
        }
    }

    /// Compute `delta = self \ old` and advance `old := self` in one step.
    /// Zero heap allocations for the common sparse `Small` case (and when `old` is empty).
    #[inline]
    fn take_delta_and_sync(&self, old: &mut Self) -> PtsSet {
        match (self, &*old) {
            (PtsSet::Empty, _) => PtsSet::Empty,
            (_, PtsSet::Empty) => {
                let delta = self.clone();
                *old = delta.clone();
                delta
            }
            (PtsSet::Small(sv), PtsSet::Small(ov)) => {
                let mut diff: SmallVec<[LocId; PTS_INLINE_CAP]> = SmallVec::new();
                for &x in sv.iter() {
                    if ov.binary_search(&x).is_err() {
                        diff.push(x);
                    }
                }
                *old = PtsSet::Small(sv.clone());
                if diff.is_empty() {
                    PtsSet::Empty
                } else {
                    PtsSet::Small(diff)
                }
            }
            (PtsSet::Small(sv), PtsSet::Large(obm)) => {
                let mut diff: SmallVec<[LocId; PTS_INLINE_CAP]> = SmallVec::new();
                for &x in sv.iter() {
                    if !obm.contains(x) {
                        diff.push(x);
                    }
                }
                *old = PtsSet::Small(sv.clone());
                if diff.is_empty() {
                    PtsSet::Empty
                } else {
                    PtsSet::Small(diff)
                }
            }
            (PtsSet::Large(bm), PtsSet::Small(ov)) => {
                let mut diff = bm.clone();
                for &x in ov.iter() {
                    diff.remove(x);
                }
                *old = PtsSet::Large(bm.clone());
                if diff.is_empty() {
                    PtsSet::Empty
                } else {
                    PtsSet::Large(diff)
                }
            }
            (PtsSet::Large(bm), PtsSet::Large(obm)) => {
                let diff = bm - obm;
                if let PtsSet::Large(old_bm) = old {
                    *old_bm |= &diff;
                }
                if diff.is_empty() {
                    PtsSet::Empty
                } else {
                    PtsSet::Large(diff)
                }
            }
        }
    }
}

/// Adaptive adjacency list: compact inline `SmallVec<[LocId; 4]>` for low-degree
/// nodes (zero heap allocation for the common case) upgrading automatically to
/// `RoaringBitmap` for high-degree hubs.
#[derive(Clone, Default)]
enum EdgeSet {
    #[default]
    Empty,
    Small(SmallVec<[LocId; 4]>),
    Large(RoaringBitmap),
}

impl EdgeSet {
    #[inline]
    fn insert(&mut self, v: LocId) -> bool {
        match self {
            EdgeSet::Empty => {
                *self = EdgeSet::Small(smallvec![v]);
                true
            }
            EdgeSet::Small(vec) => {
                if vec.contains(&v) {
                    return false;
                }
                if vec.len() < 4 {
                    vec.push(v);
                    true
                } else {
                    let mut bm = RoaringBitmap::new();
                    for &x in vec.iter() {
                        bm.insert(x);
                    }
                    bm.insert(v);
                    *self = EdgeSet::Large(bm);
                    true
                }
            }
            EdgeSet::Large(bm) => bm.insert(v),
        }
    }

    #[inline]
    fn is_empty(&self) -> bool {
        match self {
            EdgeSet::Empty => true,
            EdgeSet::Small(v) => v.is_empty(),
            EdgeSet::Large(bm) => bm.is_empty(),
        }
    }

    #[inline]
    fn take(&mut self) -> Self {
        std::mem::take(self)
    }

    fn extend_from(&mut self, other: Self, skip: Option<LocId>) {
        match other {
            EdgeSet::Empty => {}
            EdgeSet::Small(vec) => {
                for x in vec {
                    if Some(x) != skip {
                        self.insert(x);
                    }
                }
            }
            EdgeSet::Large(mut obm) => {
                if let Some(s) = skip {
                    obm.remove(s);
                }
                if obm.is_empty() {
                    return;
                }
                match self {
                    EdgeSet::Empty => *self = EdgeSet::Large(obm),
                    EdgeSet::Small(vec) => {
                        for &x in vec.iter() {
                            obm.insert(x);
                        }
                        *self = EdgeSet::Large(obm);
                    }
                    EdgeSet::Large(bm) => {
                        *bm |= obm;
                    }
                }
            }
        }
    }

    #[inline]
    fn for_each<F: FnMut(LocId)>(&self, mut f: F) {
        match self {
            EdgeSet::Empty => {}
            EdgeSet::Small(vec) => {
                for &x in vec.iter() {
                    f(x);
                }
            }
            EdgeSet::Large(bm) => {
                for x in bm.iter() {
                    f(x);
                }
            }
        }
    }
}

/// Solved points-to relation: `LocId` -> [`PtsSet`] of pointee `LocId`s.
///
/// Nodes belonging to the same collapsed copy SCC share a single representative
/// set via `rep`, avoiding redundant copies while preserving O(1) lookup for
/// every `LocId`.
#[derive(Default)]
pub struct PointsTo {
    rep: Vec<LocId>,
    sets: Vec<PtsSet>,
}

impl PointsTo {
    #[inline]
    pub fn points_to(&self, n: LocId) -> &PtsSet {
        static EMPTY: PtsSet = PtsSet::Empty;
        let idx = n as usize;
        if idx >= self.rep.len() {
            return &EMPTY;
        }
        let r = self.rep[idx] as usize;
        self.sets.get(r).unwrap_or(&EMPTY)
    }

    /// Fast may-alias check exploiting shared SCC representatives before
    /// testing set intersection.
    #[inline]
    pub fn may_alias(&self, a: LocId, b: LocId) -> bool {
        let (ai, bi) = (a as usize, b as usize);
        if ai >= self.rep.len() || bi >= self.rep.len() {
            return false;
        }
        let ra = self.rep[ai] as usize;
        let rb = self.rep[bi] as usize;
        if ra == rb {
            return !self.sets[ra].is_empty();
        }
        !self.sets[ra].is_disjoint(&self.sets[rb])
    }

    /// Iterate `(LocId, &PtsSet)` in ascending `LocId` order for every node
    /// with a non-empty points-to set.
    pub fn iter_non_empty(&self) -> impl Iterator<Item = (LocId, &PtsSet)> {
        (0..self.rep.len()).filter_map(|i| {
            let r = self.rep[i] as usize;
            let set = &self.sets[r];
            (!set.is_empty()).then_some((i as LocId, set))
        })
    }
}

#[inline]
fn uf_find(parent: &mut [LocId], mut x: LocId) -> LocId {
    let mut root = x;
    while parent[root as usize] != root {
        root = parent[root as usize];
    }
    while parent[x as usize] != root {
        let next = parent[x as usize];
        parent[x as usize] = root;
        x = next;
    }
    root
}

#[inline]
fn enqueue(worklist: &mut VecDeque<LocId>, in_wl: &mut [bool], n: LocId) {
    if !in_wl[n as usize] {
        in_wl[n as usize] = true;
        worklist.push_back(n);
    }
}

/// Union `pts[src]` into `pts[dst]` without cloning (`dst != src`).
/// Returns `true` if `pts[dst]` gained at least one new element.
#[inline]
fn union_sets(pts: &mut [PtsSet], dst: usize, src: usize) -> bool {
    debug_assert_ne!(dst, src);
    let (dst_set, src_set) = if dst < src {
        let (left, right) = pts.split_at_mut(src);
        (&mut left[dst], &right[0])
    } else {
        let (left, right) = pts.split_at_mut(dst);
        (&mut right[0], &left[src])
    };
    dst_set.union_assign(src_set)
}

/// Persistent incremental Andersen solver state.
///
/// Call [`Self::add_constraints`] with each new slice of constraints and
/// [`Self::solve`] to advance to fixed point incrementally across rounds.
#[derive(Default)]
pub struct SolverState {
    parent: Vec<LocId>,
    pts: Vec<PtsSet>,
    old_pts: Vec<PtsSet>,
    copy_succ: Vec<EdgeSet>,
    loads: Vec<EdgeSet>,
    stores: Vec<EdgeSet>,
    offsets: Vec<SmallVec<[(LocId, FieldPath); 1]>>,
    worklist: VecDeque<LocId>,
    in_wl: Vec<bool>,
    checked_lcd_edges: FxHashSet<(LocId, LocId)>,
    pending_lcd: Vec<(LocId, LocId)>,
    /// Active wildcard `ProjElem::Index` watchers keyed by the base object
    /// `LocId` (never collapsed by UF), storing `(dst_loc, rest_suffix)` so
    /// any `ConstIndex(k)` child created later still flows soundly into `dst`.
    wildcard_index_watchers: FxHashMap<LocId, SmallVec<[(LocId, FieldPath); 2]>>,
    /// Number of `LocArena::const_index_events` already processed.
    synced_const_index_events: usize,
    /// Newly added `Offset` constraints on nodes with non-empty `old_pts`,
    /// fired selectively against `old_pts` in `solve()` without clearing `old_pts`.
    pending_new_offsets: Vec<(LocId, LocId, FieldPath)>,
    /// Reusable epoch-stamped buffers for zero-allocation online LCD searches.
    lcd_epoch: u32,
    lcd_visit: Vec<u32>,
    lcd_index: Vec<u32>,
    lcd_lowlink: Vec<u32>,
    lcd_on_stack: Vec<u32>,
    lcd_stack: Vec<LocId>,
    lcd_edge_pool: Vec<LocId>,
    lcd_frames: Vec<(LocId, usize, usize, usize)>,
    lcd_sccs: Vec<SmallVec<[LocId; 4]>>,
    has_solved_once: bool,
    needs_offline_scc: bool,
}

impl SolverState {
    pub fn with_capacity(loc_count: usize) -> Self {
        let mut s = Self::default();
        s.ensure_len(loc_count);
        s
    }

    fn ensure_len(&mut self, len: usize) {
        if len <= self.parent.len() {
            return;
        }
        let old = self.parent.len();
        self.parent.reserve(len - old);
        for i in old..len {
            self.parent.push(i as LocId);
        }
        self.pts.resize_with(len, PtsSet::default);
        self.old_pts.resize_with(len, PtsSet::default);
        self.copy_succ.resize_with(len, EdgeSet::default);
        self.loads.resize_with(len, EdgeSet::default);
        self.stores.resize_with(len, EdgeSet::default);
        self.offsets.resize_with(len, SmallVec::new);
        self.in_wl.resize(len, false);
        self.lcd_visit.resize(len, 0);
        self.lcd_index.resize(len, 0);
        self.lcd_lowlink.resize(len, 0);
        self.lcd_on_stack.resize(len, 0);
    }

    /// Ingest a slice of newly generated constraints without discarding prior
    /// fixed-point state.
    pub fn add_constraints(&mut self, constraints: &[Constraint], loc_count: usize) {
        let mut max_needed = loc_count;
        for c in constraints {
            let hi = match *c {
                Constraint::AddressOf { dst, obj } => dst.max(obj),
                Constraint::Copy { dst, src }
                | Constraint::Load { dst, src }
                | Constraint::Store { dst, src }
                | Constraint::Offset { dst, src, .. } => dst.max(src),
            } as usize
                + 1;
            if hi > max_needed {
                max_needed = hi;
            }
        }
        self.ensure_len(max_needed);

        let mut new_copy_edges = 0usize;
        for c in constraints {
            match *c {
                Constraint::AddressOf { dst, obj } => {
                    let rdst = uf_find(&mut self.parent, dst);
                    if self.pts[rdst as usize].insert(obj) {
                        enqueue(&mut self.worklist, &mut self.in_wl, rdst);
                    }
                }
                Constraint::Copy { dst, src } => {
                    let rsrc = uf_find(&mut self.parent, src);
                    let rdst = uf_find(&mut self.parent, dst);
                    if rsrc != rdst && self.copy_succ[rsrc as usize].insert(rdst) {
                        new_copy_edges += 1;
                        if !self.pts[rsrc as usize].is_empty()
                            && union_sets(&mut self.pts, rdst as usize, rsrc as usize)
                        {
                            enqueue(&mut self.worklist, &mut self.in_wl, rdst);
                        }
                    }
                }
                Constraint::Load { dst, src } => {
                    let rsrc = uf_find(&mut self.parent, src);
                    let rdst = uf_find(&mut self.parent, dst);
                    if self.loads[rsrc as usize].insert(rdst) {
                        // Fire ONLY this new Load against already-processed `old_pts[rsrc]`
                        // rather than wiping `old_pts` and re-firing every existing edge.
                        if !self.old_pts[rsrc as usize].is_empty() {
                            let old_objs: SmallVec<[LocId; 8]> =
                                self.old_pts[rsrc as usize].iter().collect();
                            for o in old_objs {
                                let ro = uf_find(&mut self.parent, o);
                                let rd = uf_find(&mut self.parent, rdst);
                                if ro != rd && self.copy_succ[ro as usize].insert(rd) {
                                    new_copy_edges += 1;
                                    if !self.pts[ro as usize].is_empty()
                                        && union_sets(&mut self.pts, rd as usize, ro as usize)
                                    {
                                        enqueue(&mut self.worklist, &mut self.in_wl, rd);
                                    }
                                }
                            }
                        }
                        if self.pts[rsrc as usize].len() > self.old_pts[rsrc as usize].len() {
                            enqueue(&mut self.worklist, &mut self.in_wl, rsrc);
                        }
                    }
                }
                Constraint::Store { dst, src } => {
                    let rdst = uf_find(&mut self.parent, dst);
                    let rsrc = uf_find(&mut self.parent, src);
                    if self.stores[rdst as usize].insert(rsrc) {
                        if !self.old_pts[rdst as usize].is_empty() {
                            let old_objs: SmallVec<[LocId; 8]> =
                                self.old_pts[rdst as usize].iter().collect();
                            for o in old_objs {
                                let ro = uf_find(&mut self.parent, o);
                                let rs = uf_find(&mut self.parent, rsrc);
                                if rs != ro && self.copy_succ[rs as usize].insert(ro) {
                                    new_copy_edges += 1;
                                    if !self.pts[rs as usize].is_empty()
                                        && union_sets(&mut self.pts, ro as usize, rs as usize)
                                    {
                                        enqueue(&mut self.worklist, &mut self.in_wl, ro);
                                    }
                                }
                            }
                        }
                        if self.pts[rdst as usize].len() > self.old_pts[rdst as usize].len() {
                            enqueue(&mut self.worklist, &mut self.in_wl, rdst);
                        }
                    }
                }
                Constraint::Offset { dst, src, suffix } => {
                    let rsrc = uf_find(&mut self.parent, src);
                    let rdst = uf_find(&mut self.parent, dst);
                    let entry = &mut self.offsets[rsrc as usize];
                    if !entry.contains(&(rdst, suffix)) {
                        entry.push((rdst, suffix));
                        if !self.old_pts[rsrc as usize].is_empty() {
                            self.pending_new_offsets.push((rsrc, rdst, suffix));
                        }
                        if self.pts[rsrc as usize].len() > self.old_pts[rsrc as usize].len() {
                            enqueue(&mut self.worklist, &mut self.in_wl, rsrc);
                        }
                    }
                }
            }
        }

        if new_copy_edges > 0 && (!self.has_solved_once || new_copy_edges >= 64) {
            self.needs_offline_scc = true;
        }
    }

    /// Advance the solver to least fixed point over all ingested constraints.
    pub fn solve(&mut self, arena: &mut LocArena) {
        self.ensure_len(arena.loc_count());
        if !self.pending_new_offsets.is_empty() {
            self.drain_pending_new_offsets(arena);
        }
        self.drain_const_index_events(arena);
        if self.needs_offline_scc {
            self.collapse_copy_sccs_offline();
        }
        self.has_solved_once = true;

        while let Some(raw_n) = self.worklist.pop_front() {
            self.in_wl[raw_n as usize] = false;
            let n = uf_find(&mut self.parent, raw_n);
            if n != raw_n {
                continue;
            }
            if self.pts[n as usize].len() <= self.old_pts[n as usize].len() {
                continue;
            }

            // Delta propagation: zero heap allocation for the common sparse case.
            let delta = self.pts[n as usize].take_delta_and_sync(&mut self.old_pts[n as usize]);
            if delta.is_empty() {
                continue;
            }

            // 1. Copy edges `dst ⊇ n`: union `delta` into each successor.
            self.copy_succ[n as usize].for_each(|dst| {
                let rdst = uf_find(&mut self.parent, dst);
                if rdst == n {
                    return;
                }
                if self.pts[rdst as usize].union_assign(&delta) {
                    enqueue(&mut self.worklist, &mut self.in_wl, rdst);
                }
                if self.pts[n as usize].len() == self.pts[rdst as usize].len()
                    && !self.pts[n as usize].is_empty()
                    && self.pts[n as usize] == self.pts[rdst as usize]
                    && self.checked_lcd_edges.insert((n, rdst))
                {
                    self.pending_lcd.push((n, rdst));
                }
            });

            // 2. Load constraints `dst ⊇ *n`: for each `o ∈ delta`, add `o -> dst`.
            self.loads[n as usize].for_each(|dst| {
                let rdst = uf_find(&mut self.parent, dst);
                for o in delta.iter() {
                    debug_assert!((o as usize) < self.parent.len());
                    let ro = uf_find(&mut self.parent, o);
                    if ro != rdst && self.copy_succ[ro as usize].insert(rdst) {
                        if !self.pts[ro as usize].is_empty() {
                            if union_sets(&mut self.pts, rdst as usize, ro as usize) {
                                enqueue(&mut self.worklist, &mut self.in_wl, rdst);
                            }
                            if self.pts[ro as usize].len() == self.pts[rdst as usize].len()
                                && self.pts[ro as usize] == self.pts[rdst as usize]
                                && self.checked_lcd_edges.insert((ro, rdst))
                            {
                                self.pending_lcd.push((ro, rdst));
                            }
                        }
                    }
                }
            });

            // 3. Store constraints `*n ⊇ src`: for each `o ∈ delta`, add `src -> o`.
            self.stores[n as usize].for_each(|src| {
                let rsrc = uf_find(&mut self.parent, src);
                for o in delta.iter() {
                    debug_assert!((o as usize) < self.parent.len());
                    let ro = uf_find(&mut self.parent, o);
                    if rsrc != ro && self.copy_succ[rsrc as usize].insert(ro) {
                        if !self.pts[rsrc as usize].is_empty() {
                            if union_sets(&mut self.pts, ro as usize, rsrc as usize) {
                                enqueue(&mut self.worklist, &mut self.in_wl, ro);
                            }
                            if self.pts[rsrc as usize].len() == self.pts[ro as usize].len()
                                && self.pts[rsrc as usize] == self.pts[ro as usize]
                                && self.checked_lcd_edges.insert((rsrc, ro))
                            {
                                self.pending_lcd.push((rsrc, ro));
                            }
                        }
                    }
                }
            });

            // 4. Offset constraints `dst ⊇ { o·suffix : o ∈ delta }`.
            //    When `suffix` contains a dynamic wildcard `ProjElem::Index`,
            //    also intersect all existing (and future, via watchers)
            //    `ConstIndex(k)` children of the indexed base object so
            //    constant and dynamic array accesses remain 100% sound.
            let mut max_proj = 0u32;
            let mut any_proj = false;
            let mut expanded: SmallVec<[LocId; 4]> = SmallVec::new();
            for &(dst, suffix) in &self.offsets[n as usize] {
                let rdst = uf_find(&mut self.parent, dst);
                let has_wildcard = arena
                    .path(suffix)
                    .iter()
                    .any(|e| matches!(e, ProjElem::Index));
                let dst_set = &mut self.pts[rdst as usize];
                let before = dst_set.len();
                if !has_wildcard {
                    for o in delta.iter() {
                        if let Some(proj) = arena.project(o, suffix) {
                            dst_set.insert(proj);
                            if proj > max_proj {
                                max_proj = proj;
                            }
                            any_proj = true;
                        }
                    }
                } else {
                    for o in delta.iter() {
                        expanded.clear();
                        expand_wildcard_offset(
                            arena,
                            o,
                            suffix,
                            rdst,
                            &mut self.wildcard_index_watchers,
                            &mut expanded,
                        );
                        for &proj in &expanded {
                            dst_set.insert(proj);
                            if proj > max_proj {
                                max_proj = proj;
                            }
                            any_proj = true;
                        }
                    }
                }
                if dst_set.len() > before {
                    enqueue(&mut self.worklist, &mut self.in_wl, rdst);
                }
            }
            let needed = arena.loc_count().max(if any_proj {
                max_proj as usize + 1
            } else {
                0
            });
            if needed > self.parent.len() {
                self.ensure_len(needed);
            }
            if arena.const_index_events_len() > self.synced_const_index_events {
                self.drain_const_index_events(arena);
            }

            // 5. Online Lazy Cycle Detection (executed after releasing edge borrows).
            if !self.pending_lcd.is_empty() {
                self.run_online_lcd();
            }
        }
    }

    /// Fire newly added `Offset` constraints selectively against already-processed
    /// `old_pts` without wiping `old_pts` on hub nodes.
    fn drain_pending_new_offsets(&mut self, arena: &mut LocArena) {
        let pending = std::mem::take(&mut self.pending_new_offsets);
        let mut expanded: SmallVec<[LocId; 4]> = SmallVec::new();
        let mut max_proj = 0u32;
        let mut any_proj = false;
        for (src, dst, suffix) in pending {
            let rsrc = uf_find(&mut self.parent, src);
            let rdst = uf_find(&mut self.parent, dst);
            if self.old_pts[rsrc as usize].is_empty() {
                continue;
            }
            let has_wildcard = arena
                .path(suffix)
                .iter()
                .any(|e| matches!(e, ProjElem::Index));
            let old_objs: SmallVec<[LocId; 8]> = self.old_pts[rsrc as usize].iter().collect();
            let dst_set = &mut self.pts[rdst as usize];
            let before = dst_set.len();
            if !has_wildcard {
                for o in old_objs {
                    if let Some(proj) = arena.project(o, suffix) {
                        dst_set.insert(proj);
                        if proj > max_proj {
                            max_proj = proj;
                        }
                        any_proj = true;
                    }
                }
            } else {
                for o in old_objs {
                    expanded.clear();
                    expand_wildcard_offset(
                        arena,
                        o,
                        suffix,
                        rdst,
                        &mut self.wildcard_index_watchers,
                        &mut expanded,
                    );
                    for &proj in &expanded {
                        dst_set.insert(proj);
                        if proj > max_proj {
                            max_proj = proj;
                        }
                        any_proj = true;
                    }
                }
            }
            if dst_set.len() > before {
                enqueue(&mut self.worklist, &mut self.in_wl, rdst);
            }
        }
        let needed = arena.loc_count().max(if any_proj {
            max_proj as usize + 1
        } else {
            0
        });
        if needed > self.parent.len() {
            self.ensure_len(needed);
        }
    }

    /// Notify active wildcard `Index` watchers whenever new `ConstIndex(k)`
    /// children are materialized in `arena` (handles arbitrary solve order
    /// between constant and dynamic array accesses).
    fn drain_const_index_events(&mut self, arena: &mut LocArena) {
        let mut expanded: SmallVec<[LocId; 4]> = SmallVec::new();
        let mut max_proj = 0u32;
        let mut any_proj = false;
        while self.synced_const_index_events < arena.const_index_events_len() {
            let events: SmallVec<[(LocId, LocId); 8]> = arena
                .const_index_events_from(self.synced_const_index_events)
                .iter()
                .copied()
                .collect();
            self.synced_const_index_events = arena.const_index_events_len();
            for (parent_obj, child_ci) in events {
                let Some(watchers) = self.wildcard_index_watchers.get(&parent_obj).cloned() else {
                    continue;
                };
                for (dst, rest_suffix) in watchers {
                    let rdst = uf_find(&mut self.parent, dst);
                    expanded.clear();
                    expand_wildcard_offset(
                        arena,
                        child_ci,
                        rest_suffix,
                        rdst,
                        &mut self.wildcard_index_watchers,
                        &mut expanded,
                    );
                    let dst_set = &mut self.pts[rdst as usize];
                    let before = dst_set.len();
                    for &proj in &expanded {
                        dst_set.insert(proj);
                        if proj > max_proj {
                            max_proj = proj;
                        }
                        any_proj = true;
                    }
                    if dst_set.len() > before {
                        enqueue(&mut self.worklist, &mut self.in_wl, rdst);
                    }
                }
            }
        }
        let needed = arena.loc_count().max(if any_proj {
            max_proj as usize + 1
        } else {
            0
        });
        if needed > self.parent.len() {
            self.ensure_len(needed);
        }
    }

    /// Zero-copy read-only lookup of a node's current points-to set.
    #[inline]
    pub fn points_to(&self, n: LocId) -> &PtsSet {
        static EMPTY: PtsSet = PtsSet::Empty;
        if (n as usize) >= self.parent.len() {
            return &EMPTY;
        }
        let mut r = n;
        while self.parent[r as usize] != r {
            r = self.parent[r as usize];
        }
        self.pts.get(r as usize).unwrap_or(&EMPTY)
    }

    /// Zero-copy iteration over all nodes with non-empty points-to sets.
    pub fn iter_non_empty(&self) -> impl Iterator<Item = (LocId, &PtsSet)> {
        (0..self.parent.len()).filter_map(|i| {
            let mut r = i as LocId;
            while self.parent[r as usize] != r {
                r = self.parent[r as usize];
            }
            let set = &self.pts[r as usize];
            (!set.is_empty()).then_some((i as LocId, set))
        })
    }

    /// Snapshot the solved state into an immutable [`PointsTo`] relation.
    pub fn snapshot(&mut self) -> PointsTo {
        let n = self.parent.len();
        let mut rep = Vec::with_capacity(n);
        for i in 0..n {
            rep.push(uf_find(&mut self.parent, i as LocId));
        }
        PointsTo {
            rep,
            sets: self.pts.clone(),
        }
    }

    /// Offline iterative Tarjan SCC collapse over `copy_succ` followed by
    /// topological wave seeding of the worklist.
    fn collapse_copy_sccs_offline(&mut self) {
        self.needs_offline_scc = false;
        let n = self.parent.len();
        if n == 0 {
            return;
        }

        let mut index = vec![u32::MAX; n];
        let mut lowlink = vec![0u32; n];
        let mut on_stack = vec![false; n];
        let mut tarjan_stack: Vec<LocId> = Vec::new();
        let mut edge_pool: Vec<LocId> = Vec::new();
        let mut frames: Vec<(LocId, usize, usize, usize)> = Vec::new();
        let mut sccs_to_merge: Vec<SmallVec<[LocId; 4]>> = Vec::new();
        let mut topo_order_rev: Vec<LocId> = Vec::new();
        let mut next_idx = 0u32;

        for start_i in 0..n {
            let root = uf_find(&mut self.parent, start_i as LocId);
            if root != start_i as LocId
                || index[root as usize] != u32::MAX
                || self.copy_succ[root as usize].is_empty()
            {
                continue;
            }

            index[root as usize] = next_idx;
            lowlink[root as usize] = next_idx;
            next_idx += 1;
            tarjan_stack.push(root);
            on_stack[root as usize] = true;
            let e_start = edge_pool.len();
            self.copy_succ[root as usize].for_each(|dst| {
                let rdst = uf_find(&mut self.parent, dst);
                if rdst != root {
                    edge_pool.push(rdst);
                }
            });
            let e_end = edge_pool.len();
            frames.push((root, e_start, e_end, e_start));

            while let Some(&mut (v, fs, fe, ref mut cursor)) = frames.last_mut() {
                if *cursor < fe {
                    let w = edge_pool[*cursor];
                    *cursor += 1;
                    if index[w as usize] == u32::MAX {
                        index[w as usize] = next_idx;
                        lowlink[w as usize] = next_idx;
                        next_idx += 1;
                        tarjan_stack.push(w);
                        on_stack[w as usize] = true;
                        let ws = edge_pool.len();
                        self.copy_succ[w as usize].for_each(|dst| {
                            let rdst = uf_find(&mut self.parent, dst);
                            if rdst != w {
                                edge_pool.push(rdst);
                            }
                        });
                        let we = edge_pool.len();
                        frames.push((w, ws, we, ws));
                    } else if on_stack[w as usize] {
                        let w_idx = index[w as usize];
                        if w_idx < lowlink[v as usize] {
                            lowlink[v as usize] = w_idx;
                        }
                    }
                } else {
                    frames.pop();
                    edge_pool.truncate(fs);
                    let v_low = lowlink[v as usize];
                    if v_low == index[v as usize] {
                        let mut comp: SmallVec<[LocId; 4]> = SmallVec::new();
                        while let Some(w) = tarjan_stack.pop() {
                            on_stack[w as usize] = false;
                            comp.push(w);
                            if w == v {
                                break;
                            }
                        }
                        topo_order_rev.push(comp[0]);
                        if comp.len() > 1 {
                            sccs_to_merge.push(comp);
                        }
                    }
                    if let Some(&(parent_v, _, _, _)) = frames.last() {
                        if v_low < lowlink[parent_v as usize] {
                            lowlink[parent_v as usize] = v_low;
                        }
                    }
                }
            }
        }

        for comp in &sccs_to_merge {
            self.merge_scc(comp);
        }

        // Topological wave seeding: enqueue dirty copy-DAG reps from sources to
        // sinks first, then any remaining dirty reps not touched by copy edges.
        self.worklist.clear();
        self.in_wl.fill(false);
        for node in topo_order_rev.into_iter().rev() {
            let r = uf_find(&mut self.parent, node);
            if self.pts[r as usize].len() > self.old_pts[r as usize].len() {
                enqueue(&mut self.worklist, &mut self.in_wl, r);
            }
        }
        for i in 0..n {
            if self.parent[i] == i as LocId && self.pts[i].len() > self.old_pts[i].len() {
                enqueue(&mut self.worklist, &mut self.in_wl, i as LocId);
            }
        }
    }

    /// Online Lazy Cycle Detection: for each pending candidate `(u, v)` with
    /// equal non-empty points-to sets, run bounded iterative Tarjan from `v`
    /// using reusable epoch-stamped flat arrays (zero heap allocation per search)
    /// and collapse any discovered strongly connected components.
    fn run_online_lcd(&mut self) {
        let candidates = std::mem::take(&mut self.pending_lcd);
        let mut sccs = std::mem::take(&mut self.lcd_sccs);
        for (u0, v0) in candidates {
            let u = uf_find(&mut self.parent, u0);
            let v = uf_find(&mut self.parent, v0);
            if u == v || self.copy_succ[v as usize].is_empty() {
                continue;
            }

            if self.lcd_epoch == u32::MAX {
                self.lcd_visit.fill(0);
                self.lcd_on_stack.fill(0);
                self.lcd_epoch = 0;
            }
            self.lcd_epoch += 1;
            let epoch = self.lcd_epoch;

            self.lcd_stack.clear();
            self.lcd_edge_pool.clear();
            self.lcd_frames.clear();
            sccs.clear();
            let mut next_idx = 0u32;

            let vu = v as usize;
            self.lcd_visit[vu] = epoch;
            self.lcd_index[vu] = next_idx;
            self.lcd_lowlink[vu] = next_idx;
            self.lcd_on_stack[vu] = epoch;
            next_idx += 1;
            self.lcd_stack.push(v);
            let e_start = self.lcd_edge_pool.len();
            self.copy_succ[vu].for_each(|dst| {
                let rdst = uf_find(&mut self.parent, dst);
                if rdst != v {
                    self.lcd_edge_pool.push(rdst);
                }
            });
            let e_end = self.lcd_edge_pool.len();
            self.lcd_frames.push((v, e_start, e_end, e_start));

            'dfs: while let Some(&mut (cur, fs, fe, ref mut cursor)) = self.lcd_frames.last_mut() {
                if *cursor < fe {
                    let w = self.lcd_edge_pool[*cursor];
                    *cursor += 1;
                    let wu = w as usize;
                    if self.lcd_visit[wu] != epoch {
                        if next_idx as usize >= LCD_VISIT_BUDGET {
                            break 'dfs;
                        }
                        self.lcd_visit[wu] = epoch;
                        self.lcd_index[wu] = next_idx;
                        self.lcd_lowlink[wu] = next_idx;
                        self.lcd_on_stack[wu] = epoch;
                        next_idx += 1;
                        self.lcd_stack.push(w);
                        let ws = self.lcd_edge_pool.len();
                        self.copy_succ[wu].for_each(|dst| {
                            let rdst = uf_find(&mut self.parent, dst);
                            if rdst != w {
                                self.lcd_edge_pool.push(rdst);
                            }
                        });
                        let we = self.lcd_edge_pool.len();
                        self.lcd_frames.push((w, ws, we, ws));
                    } else if self.lcd_on_stack[wu] == epoch {
                        let w_idx = self.lcd_index[wu];
                        if w_idx < self.lcd_lowlink[cur as usize] {
                            self.lcd_lowlink[cur as usize] = w_idx;
                        }
                    }
                } else {
                    self.lcd_frames.pop();
                    self.lcd_edge_pool.truncate(fs);
                    let cur_low = self.lcd_lowlink[cur as usize];
                    if cur_low == self.lcd_index[cur as usize] {
                        let mut comp: SmallVec<[LocId; 4]> = SmallVec::new();
                        while let Some(w) = self.lcd_stack.pop() {
                            self.lcd_on_stack[w as usize] = 0;
                            comp.push(w);
                            if w == cur {
                                break;
                            }
                        }
                        if comp.len() > 1 {
                            sccs.push(comp);
                        }
                    }
                    if let Some(&(parent_v, _, _, _)) = self.lcd_frames.last() {
                        if cur_low < self.lcd_lowlink[parent_v as usize] {
                            self.lcd_lowlink[parent_v as usize] = cur_low;
                        }
                    }
                }
            }

            for comp in &sccs {
                self.merge_scc(comp);
            }
        }
        sccs.clear();
        self.lcd_sccs = sccs;
    }

    /// Collapse all nodes in `comp` into a single Union-Find representative,
    /// intersecting `old_pts` so any element not yet propagated across BOTH
    /// sides' outgoing constraints re-enters the representative's delta.
    fn merge_scc(&mut self, comp: &[LocId]) {
        if comp.len() <= 1 {
            return;
        }
        let rep = uf_find(&mut self.parent, comp[0]);
        let mut merged_any = false;
        for &raw_m in &comp[1..] {
            let m = uf_find(&mut self.parent, raw_m);
            if m == rep {
                continue;
            }
            merged_any = true;
            self.parent[m as usize] = rep;

            let m_pts = std::mem::take(&mut self.pts[m as usize]);
            let m_old = std::mem::take(&mut self.old_pts[m as usize]);
            self.pts[rep as usize].union_from_owned(m_pts);
            self.old_pts[rep as usize].intersect_assign(&m_old);

            let m_copy = self.copy_succ[m as usize].take();
            self.copy_succ[rep as usize].extend_from(m_copy, Some(rep));

            // Loads, stores, and offsets keep self-targets (`rep`), because
            // `rep ⊇ *rep`, `*rep ⊇ rep`, and `rep ⊇ rep·f` are non-trivial.
            let m_loads = self.loads[m as usize].take();
            self.loads[rep as usize].extend_from(m_loads, None);

            let m_stores = self.stores[m as usize].take();
            self.stores[rep as usize].extend_from(m_stores, None);

            let m_offsets = std::mem::take(&mut self.offsets[m as usize]);
            for (dst, suffix) in m_offsets {
                self.offsets[rep as usize].push((dst, suffix));
            }
        }

        if merged_any {
            // Canonicalize `copy_succ[rep]` and `offsets[rep]` after all
            // members of `comp` have been reparented to `rep`.
            let raw_copy = self.copy_succ[rep as usize].take();
            raw_copy.for_each(|dst| {
                let rdst = uf_find(&mut self.parent, dst);
                if rdst != rep {
                    self.copy_succ[rep as usize].insert(rdst);
                }
            });
            if !self.offsets[rep as usize].is_empty() {
                let raw_offsets = std::mem::take(&mut self.offsets[rep as usize]);
                for (dst, suffix) in raw_offsets {
                    let rdst = uf_find(&mut self.parent, dst);
                    if !self.offsets[rep as usize].contains(&(rdst, suffix)) {
                        self.offsets[rep as usize].push((rdst, suffix));
                    }
                }
            }
            if self.pts[rep as usize].len() > self.old_pts[rep as usize].len() {
                enqueue(&mut self.worklist, &mut self.in_wl, rep);
            }
        }
    }
}

/// Project `obj` by `suffix`, expanding any wildcard `ProjElem::Index` steps
/// to BOTH the wildcard slot (`obj·Index`) AND every `ProjElem::ConstIndex(k)`
/// child of the indexed base object (registering a watcher for children created
/// later). When `rest_path` contains further `ProjElem::Index` steps (e.g. 2D
/// arrays `arr[i][j]` or `slices[i].arr[j]`), also recurses through the
/// wildcard child `base_obj·Index` so nested `ConstIndex` slots under `Index`
/// (e.g. `arr[i][0]`) are soundly matched and watched.
fn expand_wildcard_offset(
    arena: &mut LocArena,
    obj: LocId,
    suffix: FieldPath,
    rdst: LocId,
    watchers: &mut FxHashMap<LocId, SmallVec<[(LocId, FieldPath); 2]>>,
    out: &mut SmallVec<[LocId; 4]>,
) {
    let elems: SmallVec<[ProjElem; FIELD_DEPTH_CAP]> = SmallVec::from_slice(arena.path(suffix));
    let Some(idx_pos) = elems.iter().position(|e| matches!(e, ProjElem::Index)) else {
        if let Some(p) = arena.project(obj, suffix) {
            out.push(p);
        }
        return;
    };
    // 1. Always emit the exact wildcard projection itself (`obj·prefix·Index·rest`),
    //    preserving `FIELD_DEPTH_CAP` over-approximation behavior.
    if let Some(p) = arena.project(obj, suffix) {
        out.push(p);
    }
    // 2. Locate the base object immediately before `Index`, register a watcher
    //    for future `ConstIndex(k)` children, and expand all existing children.
    let prefix_path = arena.intern_path_slice(&elems[..idx_pos]);
    let rest_elems = &elems[idx_pos + 1..];
    let rest_path = arena.intern_path_slice(rest_elems);
    let Some(base_obj) = arena.project(obj, prefix_path) else {
        return;
    };
    let entry = watchers.entry(base_obj).or_default();
    if !entry.contains(&(rdst, rest_path)) {
        entry.push((rdst, rest_path));
    }
    let children: SmallVec<[LocId; 4]> = arena
        .const_index_children(base_obj)
        .iter()
        .copied()
        .collect();
    for child in children {
        expand_wildcard_offset(arena, child, rest_path, rdst, watchers, out);
    }
    // 3. If `rest_elems` contains another wildcard `Index` (nested arrays /
    //    slices of arrays), recurse through `base_obj·Index` so `O[*][0]` or
    //    `O[*].f[0]` is both expanded and watched for future `ConstIndex` nodes.
    if rest_elems.iter().any(|e| matches!(e, ProjElem::Index)) {
        let index_only = arena.intern_path_slice(&[ProjElem::Index]);
        if let Some(wildcard_child) = arena.project(base_obj, index_only)
            && wildcard_child != base_obj
        {
            expand_wildcard_offset(arena, wildcard_child, rest_path, rdst, watchers, out);
        }
    }
}

/// One-shot convenience wrapper around [`SolverState`] for standalone solves and tests.
pub struct Solver {
    loc_count: usize,
}

impl Solver {
    pub fn new(loc_count: usize) -> Self {
        Self { loc_count }
    }

    pub fn solve(&self, constraints: &ConstraintSet, arena: &mut LocArena) -> PointsTo {
        let cap = self.loc_count.max(arena.loc_count());
        let mut state = SolverState::with_capacity(cap);
        state.add_constraints(constraints.slice_from(0), cap);
        state.solve(arena);
        state.snapshot()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::memory::pta::constraint::{Constraint, ConstraintSet};
    use crate::memory::pta::loc::{AllocSite, FIELD_DEPTH_CAP, LocArena, ProjElem};

    /// Naive uncollapsed fixed-point reference Andersen solver for differential
    /// equivalence testing against [`SolverState`].
    fn naive_reference_solve(
        constraints: &ConstraintSet,
        arena: &mut LocArena,
    ) -> FxHashMap<LocId, FxHashSet<LocId>> {
        let mut pts: FxHashMap<LocId, FxHashSet<LocId>> = FxHashMap::default();
        let mut copies: FxHashSet<(LocId, LocId)> = FxHashSet::default();
        let mut loads: Vec<(LocId, LocId)> = Vec::new();
        let mut stores: Vec<(LocId, LocId)> = Vec::new();
        let mut offsets: Vec<(LocId, LocId, FieldPath)> = Vec::new();

        for c in constraints.iter() {
            match *c {
                Constraint::AddressOf { dst, obj } => {
                    pts.entry(dst).or_default().insert(obj);
                }
                Constraint::Copy { dst, src } => {
                    copies.insert((src, dst));
                }
                Constraint::Load { dst, src } => loads.push((dst, src)),
                Constraint::Store { dst, src } => stores.push((dst, src)),
                Constraint::Offset { dst, src, suffix } => offsets.push((dst, src, suffix)),
            }
        }

        loop {
            let mut changed = false;
            let cur_copies: Vec<(LocId, LocId)> = copies.iter().copied().collect();
            for (src, dst) in cur_copies {
                if let Some(s) = pts.get(&src).cloned() {
                    let d = pts.entry(dst).or_default();
                    for o in s {
                        changed |= d.insert(o);
                    }
                }
            }
            for &(dst, src) in &loads {
                if let Some(s) = pts.get(&src).cloned() {
                    for o in s {
                        changed |= copies.insert((o, dst));
                    }
                }
            }
            for &(dst, src) in &stores {
                if let Some(s) = pts.get(&dst).cloned() {
                    for o in s {
                        changed |= copies.insert((src, o));
                    }
                }
            }
            for &(dst, src, suffix) in &offsets {
                if let Some(s) = pts.get(&src).cloned() {
                    let d = pts.entry(dst).or_default();
                    for o in s {
                        if let Some(proj) = arena.project(o, suffix) {
                            changed |= d.insert(proj);
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }
        pts
    }

    #[test]
    fn copy_propagates_points_to() {
        let mut arena = LocArena::default();
        let (p, q, a) = (0u32, 1u32, 2u32);
        let mut cs = ConstraintSet::default();
        cs.add(Constraint::AddressOf { dst: p, obj: a });
        cs.add(Constraint::Copy { dst: q, src: p });
        let pts = Solver::new(3).solve(&cs, &mut arena);
        assert!(pts.points_to(q).contains(a));
    }

    #[test]
    fn load_store_through_pointer() {
        let mut arena = LocArena::default();
        let (p, r, a, b) = (0u32, 1u32, 2u32, 3u32);
        let tb = 4u32;
        let mut cs = ConstraintSet::default();
        cs.add(Constraint::AddressOf { dst: p, obj: a });
        cs.add(Constraint::AddressOf { dst: tb, obj: b });
        cs.add(Constraint::Store { dst: p, src: tb });
        cs.add(Constraint::Load { dst: r, src: p });
        let pts = Solver::new(5).solve(&cs, &mut arena);
        assert!(pts.points_to(a).contains(b));
        assert!(pts.points_to(r).contains(b));
    }

    #[test]
    fn offset_projects_pointees_field_sensitively() {
        let mut arena = LocArena::default();
        let empty = arena.empty_path();
        let f0 = arena.extend_path(empty, ProjElem::Field(0));

        let o = arena.heap(AllocSite { func: 0, bb: 0, idx: 0 }, empty);
        let p = arena.var(0, 1, empty);
        let q = arena.var(0, 2, empty);
        let o_f0 = arena.heap(AllocSite { func: 0, bb: 0, idx: 0 }, f0);

        let mut cs = ConstraintSet::default();
        cs.add(Constraint::AddressOf { dst: p, obj: o });
        cs.add(Constraint::Offset { dst: q, src: p, suffix: f0 });

        let pts = Solver::new(0).solve(&cs, &mut arena);
        assert!(pts.points_to(q).contains(o_f0));
    }

    #[test]
    fn offset_after_load_models_field_through_deref() {
        let mut arena = LocArena::default();
        let empty = arena.empty_path();
        let f0 = arena.extend_path(empty, ProjElem::Field(0));

        let o = arena.heap(AllocSite { func: 0, bb: 9, idx: 0 }, empty);
        let self_slot = arena.var(0, 1, empty);
        let addr_self = arena.var(0, 100, empty);
        let derefed = arena.var(0, 101, empty);
        let field = arena.var(0, 102, empty);
        let o_f0 = arena.heap(AllocSite { func: 0, bb: 9, idx: 0 }, f0);

        let mut cs = ConstraintSet::default();
        cs.add(Constraint::AddressOf { dst: self_slot, obj: o });
        cs.add(Constraint::AddressOf { dst: addr_self, obj: self_slot });
        cs.add(Constraint::Load { dst: derefed, src: addr_self });
        cs.add(Constraint::Offset { dst: field, src: derefed, suffix: f0 });

        let pts = Solver::new(0).solve(&cs, &mut arena);
        assert!(pts.points_to(field).contains(o_f0));
    }

    #[test]
    fn offline_scc_collapses_copy_cycle_preserving_distinct_pointee_offsets() {
        let mut arena = LocArena::default();
        let empty = arena.empty_path();
        let f0 = arena.extend_path(empty, ProjElem::Field(0));

        let a = arena.var(0, 1, empty);
        let b = arena.var(0, 2, empty);
        let c = arena.var(0, 3, empty);
        let o1 = arena.heap(AllocSite { func: 0, bb: 0, idx: 1 }, empty);
        let o2 = arena.heap(AllocSite { func: 0, bb: 0, idx: 2 }, empty);
        let ref_a = arena.var(0, 4, empty);
        let ref_b = arena.var(0, 5, empty);
        let off_a = arena.var(0, 6, empty);
        let off_b = arena.var(0, 7, empty);
        let out = arena.var(0, 8, empty);

        let mut cs = ConstraintSet::default();
        cs.add(Constraint::AddressOf { dst: a, obj: o1 });
        cs.add(Constraint::AddressOf { dst: c, obj: o2 });
        cs.add(Constraint::Copy { dst: b, src: a });
        cs.add(Constraint::Copy { dst: c, src: b });
        cs.add(Constraint::Copy { dst: a, src: c });
        cs.add(Constraint::Copy { dst: out, src: b });
        cs.add(Constraint::AddressOf { dst: ref_a, obj: a });
        cs.add(Constraint::AddressOf { dst: ref_b, obj: b });
        cs.add(Constraint::Offset { dst: off_a, src: ref_a, suffix: f0 });
        cs.add(Constraint::Offset { dst: off_b, src: ref_b, suffix: f0 });

        let pts = Solver::new(arena.loc_count()).solve(&cs, &mut arena);
        for n in [a, b, c, out] {
            assert!(pts.points_to(n).contains(o1));
            assert!(pts.points_to(n).contains(o2));
        }
        let a_f0 = arena.var(0, 1, f0);
        let b_f0 = arena.var(0, 2, f0);
        assert!(pts.points_to(off_a).contains(a_f0));
        assert!(!pts.points_to(off_a).contains(b_f0));
        assert!(pts.points_to(off_b).contains(b_f0));
        assert!(!pts.points_to(off_b).contains(a_f0));
        assert!(!pts.may_alias(off_a, off_b));
    }

    #[test]
    fn online_lcd_collapses_dynamic_load_store_cycle_and_preserves_self_load() {
        let mut arena = LocArena::default();
        let empty = arena.empty_path();
        let x = arena.var(0, 1, empty);
        let y = arena.var(0, 2, empty);
        let z = arena.var(0, 3, empty);
        let px = arena.var(0, 4, empty);
        let py = arena.var(0, 5, empty);
        let o1 = arena.heap(AllocSite { func: 0, bb: 0, idx: 1 }, empty);
        let o2 = arena.heap(AllocSite { func: 0, bb: 0, idx: 2 }, empty);
        let nested = arena.heap(AllocSite { func: 0, bb: 1, idx: 1 }, empty);
        let deref_out = arena.var(0, 6, empty);

        let mut cs = ConstraintSet::default();
        cs.add(Constraint::AddressOf { dst: px, obj: x });
        cs.add(Constraint::AddressOf { dst: py, obj: y });
        cs.add(Constraint::AddressOf { dst: x, obj: o1 });
        cs.add(Constraint::AddressOf { dst: z, obj: o2 });
        cs.add(Constraint::Copy { dst: y, src: x });
        cs.add(Constraint::Store { dst: px, src: z });
        cs.add(Constraint::Load { dst: z, src: py });
        cs.add(Constraint::AddressOf { dst: o1, obj: nested });
        cs.add(Constraint::Load { dst: x, src: x });
        cs.add(Constraint::Load { dst: deref_out, src: y });

        let mut state = SolverState::with_capacity(arena.loc_count());
        state.add_constraints(cs.slice_from(0), arena.loc_count());
        state.solve(&mut arena);
        let pts = state.snapshot();

        for n in [x, y, z] {
            assert!(pts.points_to(n).contains(o1));
            assert!(pts.points_to(n).contains(o2));
            assert!(pts.points_to(n).contains(nested));
        }
        assert!(pts.points_to(deref_out).contains(nested));
    }

    #[test]
    fn self_store_and_self_offset_survive_scc_merge_with_dynamic_arena_growth() {
        let mut arena = LocArena::default();
        let empty = arena.empty_path();
        let f0 = arena.extend_path(empty, ProjElem::Field(0));
        let a = arena.var(0, 1, empty);
        let b = arena.var(0, 2, empty);
        let c = arena.var(0, 3, empty);
        let h0 = arena.heap(AllocSite { func: 0, bb: 0, idx: 1 }, empty);
        let h1 = arena.heap(AllocSite { func: 0, bb: 0, idx: 2 }, empty);

        let mut cs = ConstraintSet::default();
        cs.add(Constraint::AddressOf { dst: a, obj: h0 });
        cs.add(Constraint::AddressOf { dst: c, obj: h1 });
        // 3-node copy cycle: a -> b -> c -> a
        cs.add(Constraint::Copy { dst: b, src: a });
        cs.add(Constraint::Copy { dst: c, src: b });
        cs.add(Constraint::Copy { dst: a, src: c });
        // Self-Store (`*a ⊇ b`) and Self-Offset (`c ⊇ { o·0 : o ∈ pts(b) }`),
        // which grow `LocArena` up to `FIELD_DEPTH_CAP` dynamically.
        cs.add(Constraint::Store { dst: a, src: b });
        cs.add(Constraint::Offset { dst: c, src: b, suffix: f0 });

        let pts = Solver::new(arena.loc_count()).solve(&cs, &mut arena);
        // Self-Store wrote {h0, h1, ...} into *h0 and *h1.
        assert!(pts.points_to(h0).contains(h1));
        assert!(pts.points_to(h1).contains(h0));
        // Self-Offset projected h0 along .0 up to FIELD_DEPTH_CAP.
        let mut cur_path = empty;
        for _ in 0..FIELD_DEPTH_CAP {
            cur_path = arena.extend_path(cur_path, ProjElem::Field(0));
            let expected = arena.heap(AllocSite { func: 0, bb: 0, idx: 1 }, cur_path);
            assert!(pts.points_to(a).contains(expected));
        }
    }

    #[test]
    fn incremental_solver_matches_batch_solve_across_rounds() {
        let mut arena_inc = LocArena::default();
        let mut arena_batch = LocArena::default();
        let empty_i = arena_inc.empty_path();
        let f0_i = arena_inc.extend_path(empty_i, ProjElem::Field(0));
        let empty_b = arena_batch.empty_path();
        let f0_b = arena_batch.extend_path(empty_b, ProjElem::Field(0));

        let mk_locs = |arena: &mut LocArena, empty: FieldPath| {
            let p = arena.var(0, 1, empty);
            let q = arena.var(0, 2, empty);
            let r = arena.var(0, 3, empty);
            let s = arena.var(0, 4, empty);
            let t = arena.var(0, 5, empty);
            let o1 = arena.heap(AllocSite { func: 0, bb: 0, idx: 1 }, empty);
            let o2 = arena.heap(AllocSite { func: 0, bb: 0, idx: 2 }, empty);
            let o3 = arena.heap(AllocSite { func: 0, bb: 0, idx: 3 }, empty);
            (p, q, r, s, t, o1, o2, o3)
        };
        let (p, q, r, s, t, o1, o2, o3) = mk_locs(&mut arena_inc, empty_i);
        let _ = mk_locs(&mut arena_batch, empty_b);

        let mut cs = ConstraintSet::default();
        cs.add(Constraint::AddressOf { dst: p, obj: o1 });
        cs.add(Constraint::Copy { dst: q, src: p });
        cs.add(Constraint::Copy { dst: p, src: q });

        let mut inc = SolverState::with_capacity(arena_inc.loc_count());
        inc.add_constraints(cs.slice_from(0), arena_inc.loc_count());
        let synced = cs.len();
        inc.solve(&mut arena_inc);
        assert!(inc.points_to(q).contains(o1));

        cs.add(Constraint::AddressOf { dst: r, obj: o2 });
        cs.add(Constraint::Store { dst: q, src: r });
        cs.add(Constraint::Load { dst: s, src: p });
        cs.add(Constraint::Offset { dst: t, src: q, suffix: f0_i });
        cs.add(Constraint::AddressOf { dst: p, obj: o3 });

        inc.add_constraints(cs.slice_from(synced), arena_inc.loc_count());
        inc.solve(&mut arena_inc);

        let pts_inc = inc.snapshot();
        let pts_batch = Solver::new(arena_batch.loc_count()).solve(&cs, &mut arena_batch);

        for n in [p, q, r, s, t, o1, o2, o3] {
            assert_eq!(
                pts_inc.points_to(n),
                pts_batch.points_to(n),
                "incremental mismatch at node {n}"
            );
        }
        let o1_f0 = arena_inc.heap(AllocSite { func: 0, bb: 0, idx: 1 }, f0_i);
        let o3_f0 = arena_inc.heap(AllocSite { func: 0, bb: 0, idx: 3 }, f0_i);
        assert!(pts_inc.points_to(s).contains(o2));
        assert!(pts_inc.points_to(t).contains(o1_f0));
        assert!(pts_inc.points_to(t).contains(o3_f0));
        let _ = f0_b;
    }

    #[test]
    fn differential_solver_matches_naive_reference_on_dense_cyclic_graph() {
        let mut arena_fast = LocArena::default();
        let mut arena_ref = LocArena::default();
        let init_arena = |arena: &mut LocArena| {
            let empty = arena.empty_path();
            let f0 = arena.extend_path(empty, ProjElem::Field(0));
            let f1 = arena.extend_path(empty, ProjElem::Field(1));
            let vars: Vec<LocId> = (0..12).map(|i| arena.var(0, i, empty)).collect();
            let heaps: Vec<LocId> = (0..10)
                .map(|i| arena.heap(AllocSite { func: 0, bb: 0, idx: i }, empty))
                .collect();
            (vars, heaps, f0, f1)
        };
        let (vars, heaps, f0, f1) = init_arena(&mut arena_fast);
        let _ = init_arena(&mut arena_ref);

        let mut cs = ConstraintSet::default();
        // Round 1: dense >4 pointees (forces PtsSet Small->Large upgrade) + copy cycles.
        for i in 0..8 {
            cs.add(Constraint::AddressOf { dst: vars[i % 4], obj: heaps[i] });
        }
        cs.add(Constraint::Copy { dst: vars[1], src: vars[0] });
        cs.add(Constraint::Copy { dst: vars[2], src: vars[1] });
        cs.add(Constraint::Copy { dst: vars[0], src: vars[2] });
        cs.add(Constraint::AddressOf { dst: vars[4], obj: vars[5] });
        cs.add(Constraint::AddressOf { dst: vars[5], obj: heaps[8] });
        cs.add(Constraint::Store { dst: vars[4], src: vars[0] });
        cs.add(Constraint::Load { dst: vars[6], src: vars[4] });
        cs.add(Constraint::Offset { dst: vars[7], src: vars[6], suffix: f0 });

        let mut state = SolverState::with_capacity(arena_fast.loc_count());
        state.add_constraints(cs.slice_from(0), arena_fast.loc_count());
        let synced = cs.len();
        state.solve(&mut arena_fast);

        // Round 2: dynamic Load/Store cycle + extra offsets + new AddressOf.
        cs.add(Constraint::AddressOf { dst: vars[8], obj: vars[9] });
        cs.add(Constraint::AddressOf { dst: vars[9], obj: heaps[9] });
        cs.add(Constraint::Copy { dst: vars[10], src: vars[9] });
        cs.add(Constraint::Store { dst: vars[8], src: vars[11] });
        cs.add(Constraint::Load { dst: vars[11], src: vars[8] });
        cs.add(Constraint::Copy { dst: vars[11], src: vars[10] });
        cs.add(Constraint::Offset { dst: vars[11], src: vars[7], suffix: f1 });
        cs.add(Constraint::Copy { dst: vars[3], src: vars[11] });

        state.add_constraints(cs.slice_from(synced), arena_fast.loc_count());
        state.solve(&mut arena_fast);
        let fast = state.snapshot();
        let expected = naive_reference_solve(&cs, &mut arena_ref);

        assert_eq!(arena_fast.loc_count(), arena_ref.loc_count());
        // Compare by semantic `AbstractLoc` identity (since `arena.project` may
        // intern projected `LocId`s in a different order across incremental vs
        // batch solves).
        let empty_ref = arena_ref.empty_path();
        for &(v_idx, var_fast) in &vars.iter().enumerate().collect::<Vec<_>>() {
            let var_ref = arena_ref.var(0, v_idx as u32, empty_ref);
            let actual_locs: FxHashSet<_> = fast
                .points_to(*var_fast)
                .iter()
                .map(|id| *arena_fast.loc(id))
                .collect();
            let exp_locs: FxHashSet<_> = expected
                .get(&var_ref)
                .into_iter()
                .flat_map(|s| s.iter().copied())
                .map(|id| *arena_ref.loc(id))
                .collect();
            assert_eq!(
                actual_locs, exp_locs,
                "differential mismatch at var {v_idx}"
            );
        }
    }

    #[test]
    fn const_index_separates_siblings_and_soundly_intersects_dynamic_index() {
        let mut arena = LocArena::default();
        let empty = arena.empty_path();
        let ci0 = arena.extend_path(empty, ProjElem::ConstIndex(0));
        let ci1 = arena.extend_path(empty, ProjElem::ConstIndex(1));
        let dyn_idx = arena.extend_path(empty, ProjElem::Index);
        let f0 = arena.extend_path(empty, ProjElem::Field(0));
        let ci0_f0 = arena.extend_path(ci0, ProjElem::Field(0));
        let dyn_f0 = arena.extend_path(dyn_idx, ProjElem::Field(0));

        let arr = arena.var(0, 1, empty);
        let arr_ref = arena.var(0, 2, empty);
        let p0 = arena.var(0, 3, empty);
        let p1 = arena.var(0, 4, empty);
        let p_dyn = arena.var(0, 5, empty);
        let p_dyn_f0 = arena.var(0, 6, empty);
        let val0 = arena.var(0, 7, empty);
        let val_dyn = arena.var(0, 8, empty);
        let read0 = arena.var(0, 9, empty);
        let read_dyn = arena.var(0, 10, empty);
        let h0 = arena.heap(AllocSite { func: 0, bb: 0, idx: 1 }, empty);
        let h_dyn = arena.heap(AllocSite { func: 0, bb: 0, idx: 2 }, empty);

        // Phase A: dynamic `Offset(Index)` solved FIRST before `ConstIndex` exists,
        // verifying watcher backfill when `ConstIndex(0)`/`ConstIndex(1)` appear later!
        let mut cs = ConstraintSet::default();
        cs.add(Constraint::AddressOf { dst: arr_ref, obj: arr });
        cs.add(Constraint::Offset { dst: p_dyn, src: arr_ref, suffix: dyn_idx });
        cs.add(Constraint::Offset { dst: p_dyn_f0, src: arr_ref, suffix: dyn_f0 });

        let mut state = SolverState::with_capacity(arena.loc_count());
        state.add_constraints(cs.slice_from(0), arena.loc_count());
        let synced = cs.len();
        state.solve(&mut arena);

        // Phase B: constant index accesses + stores (both constant and dynamic).
        cs.add(Constraint::Offset { dst: p0, src: arr_ref, suffix: ci0 });
        cs.add(Constraint::Offset { dst: p1, src: arr_ref, suffix: ci1 });
        cs.add(Constraint::AddressOf { dst: val0, obj: h0 });
        cs.add(Constraint::AddressOf { dst: val_dyn, obj: h_dyn });
        cs.add(Constraint::Store { dst: p0, src: val0 });
        cs.add(Constraint::Store { dst: p_dyn, src: val_dyn });
        cs.add(Constraint::Load { dst: read0, src: p0 });
        cs.add(Constraint::Load { dst: read_dyn, src: p_dyn });

        state.add_constraints(cs.slice_from(synced), arena.loc_count());
        state.solve(&mut arena);
        let pts = state.snapshot();

        // Constant indices 0 and 1 stay strictly disjoint.
        assert!(!pts.may_alias(p0, p1));
        // Dynamic index aliases BOTH constant indices (sound!).
        assert!(pts.may_alias(p_dyn, p0));
        assert!(pts.may_alias(p_dyn, p1));
        // Dynamic write (`*p_dyn = h_dyn`) reaches constant read (`*p0`)!
        assert!(pts.points_to(read0).contains(h0));
        assert!(pts.points_to(read0).contains(h_dyn));
        // Constant write (`*p0 = h0`) reaches dynamic read (`*p_dyn`)!
        assert!(pts.points_to(read_dyn).contains(h0));
        assert!(pts.points_to(read_dyn).contains(h_dyn));
        // Nested wildcard `arr[*].0` includes `arr[0].0`!
        let expected_ci0_f0 = arena.var(0, 1, ci0_f0);
        let _ = f0;
        assert!(pts.points_to(p_dyn_f0).contains(expected_ci0_f0));
    }

    #[test]
    fn nested_wildcard_offset_matches_const_index_under_dynamic_index_in_both_orders() {
        // Test BOTH `arr[i][0] = m; arr[i][j]` AND `slices[i].arr[0] = m; slices[i].arr[j]`
        // in BOTH solve orders (dynamic-dynamic first, then dynamic-const; and reverse).
        for dyn_first in [true, false] {
            let mut arena = LocArena::default();
            let empty = arena.empty_path();
            let idx_idx = arena.intern_path_slice(&[ProjElem::Index, ProjElem::Index]);
            let idx_c0 = arena.intern_path_slice(&[ProjElem::Index, ProjElem::ConstIndex(0)]);
            let idx_f0_idx = arena.intern_path_slice(&[
                ProjElem::Index,
                ProjElem::Field(0),
                ProjElem::Index,
            ]);
            let idx_f0_c0 = arena.intern_path_slice(&[
                ProjElem::Index,
                ProjElem::Field(0),
                ProjElem::ConstIndex(0),
            ]);

            let obj = arena.heap(AllocSite { func: 0, bb: 0, idx: 0 }, empty);
            let m_obj = arena.heap(AllocSite { func: 0, bb: 1, idx: 0 }, empty);
            let p_root = arena.var(0, 1, empty);
            let p_val = arena.var(0, 2, empty);
            let p_ij = arena.var(0, 3, empty);
            let p_i0 = arena.var(0, 4, empty);
            let read_ij = arena.var(0, 5, empty);
            let p_sf_ij = arena.var(0, 6, empty);
            let p_sf_i0 = arena.var(0, 7, empty);
            let read_sf_ij = arena.var(0, 8, empty);

            let mut cs = ConstraintSet::default();
            cs.add(Constraint::AddressOf { dst: p_root, obj });
            cs.add(Constraint::AddressOf { dst: p_val, obj: m_obj });

            let mut state = SolverState::with_capacity(arena.loc_count());
            if dyn_first {
                cs.add(Constraint::Offset { dst: p_ij, src: p_root, suffix: idx_idx });
                cs.add(Constraint::Load { dst: read_ij, src: p_ij });
                cs.add(Constraint::Offset { dst: p_sf_ij, src: p_root, suffix: idx_f0_idx });
                cs.add(Constraint::Load { dst: read_sf_ij, src: p_sf_ij });
                state.add_constraints(cs.slice_from(0), arena.loc_count());
                let synced = cs.len();
                state.solve(&mut arena);

                cs.add(Constraint::Offset { dst: p_i0, src: p_root, suffix: idx_c0 });
                cs.add(Constraint::Store { dst: p_i0, src: p_val });
                cs.add(Constraint::Offset { dst: p_sf_i0, src: p_root, suffix: idx_f0_c0 });
                cs.add(Constraint::Store { dst: p_sf_i0, src: p_val });
                state.add_constraints(cs.slice_from(synced), arena.loc_count());
                state.solve(&mut arena);
            } else {
                cs.add(Constraint::Offset { dst: p_i0, src: p_root, suffix: idx_c0 });
                cs.add(Constraint::Store { dst: p_i0, src: p_val });
                cs.add(Constraint::Offset { dst: p_sf_i0, src: p_root, suffix: idx_f0_c0 });
                cs.add(Constraint::Store { dst: p_sf_i0, src: p_val });
                state.add_constraints(cs.slice_from(0), arena.loc_count());
                let synced = cs.len();
                state.solve(&mut arena);

                cs.add(Constraint::Offset { dst: p_ij, src: p_root, suffix: idx_idx });
                cs.add(Constraint::Load { dst: read_ij, src: p_ij });
                cs.add(Constraint::Offset { dst: p_sf_ij, src: p_root, suffix: idx_f0_idx });
                cs.add(Constraint::Load { dst: read_sf_ij, src: p_sf_ij });
                state.add_constraints(cs.slice_from(synced), arena.loc_count());
                state.solve(&mut arena);
            }

            let pts = state.snapshot();
            assert!(
                pts.points_to(read_ij).contains(m_obj),
                "arr[i][0] write must reach arr[i][j] read (dyn_first={dyn_first})"
            );
            assert!(
                pts.points_to(read_sf_ij).contains(m_obj),
                "slices[i].arr[0] write must reach slices[i].arr[j] read (dyn_first={dyn_first})"
            );
        }
    }
}
