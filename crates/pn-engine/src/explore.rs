//! Reachability exploration engine (`explore`) and extended P/T net firing semantics.
//!
//! # Enabling & Saturating-Capacity Firing Rule (`CompiledEngineNet`)
//! A transition `t` is enabled at marking `M` iff for every arc incident to `t`:
//! 1. `Input(w)` / `Read(w)`: `M[p] >= w`, and
//! 2. `Inhibitor(w)`: `M[p] < w`.
//! Output place capacities do **not** block enabling (weak / saturating capacity semantics).
//!
//! When enabled, `fire_enabled_checked` updates `M -> M'` in three strictly ordered phases:
//! 1. **Consume inputs**: subtract `Input(w)` from 1-safe bitwords and multi-token slots.
//! 2. **Apply non-linear arcs** on the post-input, pre-output marking:
//!    - `Reset`: set `M[p] = 0`.
//!    - `BroadcastTo(dst)`: atomically move `k = M[src]` into `dst` (clamped at `cap(dst)`).
//! 3. **Produce outputs**: add `Output(w)` clamped to `cap(p)`. Whenever `pre + added > cap(p)`,
//!    a [`CapacityOverflowEvent`] is recorded into `CsrStateGraph::capacity_overflows`.

use std::collections::VecDeque;
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicUsize, Ordering};
use std::time::Instant;

use crossbeam_deque::{Injector, Steal, Worker};
use fixedbitset::FixedBitSet;
use foldhash::fast::FixedState;
use hashbrown::{HashMap, HashSet};
use pn_ir::{CompiledNet, NetArcKind, PlaceId, TransId};
use smallvec::SmallVec;

use crate::csr_graph::{CapacityOverflowEvent, CsrStateGraph};
use crate::marking::{CompactMarking, LayoutPos, NetLayout};
use crate::por::{PorMode, StaticPor};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum SearchStrategy {
    #[default]
    Bfs,
    Dfs,
}

#[derive(Debug, Clone)]
pub struct ExploreConfig {
    pub strategy: SearchStrategy,
    pub state_limit: Option<usize>,
    pub use_por: bool,
    pub por_mode: PorMode,
    pub threads: usize,
    pub fail_fast_deadlock: bool,
}

impl Default for ExploreConfig {
    fn default() -> Self {
        Self {
            strategy: SearchStrategy::Bfs,
            state_limit: Some(50_000),
            use_por: false,
            por_mode: PorMode::Auto,
            threads: 1,
            fail_fast_deadlock: false,
        }
    }
}

impl ExploreConfig {
    #[inline]
    pub fn effective_por_mode(&self) -> PorMode {
        match self.por_mode {
            PorMode::Auto => {
                if self.use_por {
                    PorMode::Branching
                } else {
                    PorMode::Off
                }
            }
            explicit => explicit,
        }
    }
}

#[derive(Debug, Clone)]
struct MultiArcOp {
    slot: usize,
    weight: u16,
    cap: Option<u16>,
}

#[derive(Debug, Clone)]
struct BroadcastOp {
    src: PlaceId,
    dst: PlaceId,
    dst_cap: Option<u16>,
}

#[derive(Debug, Clone)]
struct FastTrans {
    pre_words: SmallVec<[u64; 4]>,
    inhib_words: SmallVec<[u64; 4]>,
    clr_words: SmallVec<[u64; 4]>,
    set_words: SmallVec<[u64; 4]>,
    multi_in: SmallVec<[MultiArcOp; 2]>,
    multi_out: SmallVec<[MultiArcOp; 2]>,
    multi_read: SmallVec<[MultiArcOp; 2]>,
    multi_inhib: SmallVec<[MultiArcOp; 2]>,
    onesafe_read_words: SmallVec<[u64; 4]>,
    resets: SmallVec<[PlaceId; 2]>,
    broadcasts: SmallVec<[BroadcastOp; 2]>,
    /// Transitions whose enabling may change when this transition fires.
    watchers: SmallVec<[TransId; 8]>,
}

/// Precompiled net representation enabling bitmask transition checks and incremental updates.
pub struct CompiledEngineNet {
    pub layout: NetLayout,
    transitions: Vec<FastTrans>,
    pub por: StaticPor,
}

impl CompiledEngineNet {
    pub fn compile(net: &CompiledNet, extra_visible: &[TransId]) -> Self {
        let layout = NetLayout::from_net(net);
        let w = layout.num_words;
        let mut transitions = Vec::with_capacity(net.transitions.len());
        let mut touched_places: Vec<Vec<PlaceId>> = vec![Vec::new(); net.transitions.len()];
        let mut place_to_watchers: Vec<Vec<TransId>> = vec![Vec::new(); net.places.len()];

        for t in &net.transitions {
            let mut ft = FastTrans {
                pre_words: smallvec::smallvec![0u64; w],
                inhib_words: smallvec::smallvec![0u64; w],
                clr_words: smallvec::smallvec![0u64; w],
                set_words: smallvec::smallvec![0u64; w],
                onesafe_read_words: smallvec::smallvec![0u64; w],
                multi_in: SmallVec::new(),
                multi_out: SmallVec::new(),
                multi_read: SmallVec::new(),
                multi_inhib: SmallVec::new(),
                resets: SmallVec::new(),
                broadcasts: SmallVec::new(),
                watchers: SmallVec::new(),
            };

            let mut out_1safe_places = SmallVec::<[usize; 4]>::new();

            for arc in net.arcs_of_trans(t.id) {
                let p = arc.place;
                place_to_watchers[p.index()].push(t.id);
                let pos = layout.pos_of[p.index()];

                match arc.kind {
                    NetArcKind::Input(weight) => {
                        touched_places[t.id.index()].push(p);
                        match pos {
                            LayoutPos::OneSafe { bit_idx } if weight == 1 => {
                                let wi = bit_idx >> 6;
                                let bi = 1u64 << (bit_idx & 63);
                                ft.pre_words[wi] |= bi;
                                ft.clr_words[wi] |= bi;
                            }
                            LayoutPos::OneSafe { bit_idx } => {
                                // Weight > 1 on a 1-safe place is never enabled.
                                ft.multi_in.push(MultiArcOp {
                                    slot: usize::MAX,
                                    weight,
                                    cap: Some(1),
                                });
                                let _ = bit_idx;
                            }
                            LayoutPos::Multi { slot_idx } => {
                                ft.multi_in.push(MultiArcOp {
                                    slot: slot_idx,
                                    weight,
                                    cap: net.places[p.index()].capacity,
                                });
                            }
                        }
                    }
                    NetArcKind::Output(weight) => {
                        touched_places[t.id.index()].push(p);
                        match pos {
                            LayoutPos::OneSafe { bit_idx } if weight >= 1 => {
                                let wi = bit_idx >> 6;
                                let bi = 1u64 << (bit_idx & 63);
                                ft.set_words[wi] |= bi;
                                out_1safe_places.push(bit_idx);
                            }
                            LayoutPos::OneSafe { .. } => {}
                            LayoutPos::Multi { slot_idx } => {
                                ft.multi_out.push(MultiArcOp {
                                    slot: slot_idx,
                                    weight,
                                    cap: net.places[p.index()].capacity,
                                });
                            }
                        }
                    }
                    NetArcKind::Read(weight) => match pos {
                        LayoutPos::OneSafe { bit_idx } if weight == 1 => {
                            let wi = bit_idx >> 6;
                            let bi = 1u64 << (bit_idx & 63);
                            ft.onesafe_read_words[wi] |= bi;
                        }
                        LayoutPos::OneSafe { .. } => {
                            ft.multi_read.push(MultiArcOp {
                                slot: usize::MAX,
                                weight,
                                cap: Some(1),
                            });
                        }
                        LayoutPos::Multi { slot_idx } => {
                            ft.multi_read.push(MultiArcOp {
                                slot: slot_idx,
                                weight,
                                cap: net.places[p.index()].capacity,
                            });
                        }
                    },
                    NetArcKind::Inhibitor(weight) => match pos {
                        LayoutPos::OneSafe { bit_idx } if weight == 1 => {
                            let wi = bit_idx >> 6;
                            let bi = 1u64 << (bit_idx & 63);
                            ft.inhib_words[wi] |= bi;
                        }
                        LayoutPos::OneSafe { .. } => {}
                        LayoutPos::Multi { slot_idx } => {
                            ft.multi_inhib.push(MultiArcOp {
                                slot: slot_idx,
                                weight,
                                cap: net.places[p.index()].capacity,
                            });
                        }
                    },
                    NetArcKind::Reset => {
                        touched_places[t.id.index()].push(p);
                        ft.resets.push(p);
                    }
                    NetArcKind::BroadcastTo(dst) => {
                        touched_places[t.id.index()].push(p);
                        touched_places[t.id.index()].push(dst);
                        place_to_watchers[dst.index()].push(t.id);
                        ft.broadcasts.push(BroadcastOp {
                            src: p,
                            dst,
                            dst_cap: net.places[dst.index()].capacity,
                        });
                    }
                }
            }

            // If an arc is both Input and Output on the same 1-safe place, clr_words clears then set_words sets.
            let _ = out_1safe_places;
            transitions.push(ft);
        }

        for (tid, ft) in transitions.iter_mut().enumerate() {
            let mut wset: Vec<TransId> = Vec::new();
            for &p in &touched_places[tid] {
                wset.extend_from_slice(&place_to_watchers[p.index()]);
            }
            wset.sort_unstable_by_key(|x| x.0);
            wset.dedup();
            ft.watchers.extend(wset);
        }

        let por = StaticPor::build(net, extra_visible);
        Self {
            layout,
            transitions,
            por,
        }
    }

    #[inline]
    pub fn is_enabled(&self, m: &CompactMarking, tid: TransId) -> bool {
        let ft = &self.transitions[tid.index()];
        for i in 0..self.layout.num_words {
            let mw = m.bits[i];
            if (mw & ft.pre_words[i]) != ft.pre_words[i] {
                return false;
            }
            if (mw & ft.onesafe_read_words[i]) != ft.onesafe_read_words[i] {
                return false;
            }
            if (mw & ft.inhib_words[i]) != 0 {
                return false;
            }
        }
        for op in &ft.multi_in {
            if op.slot == usize::MAX || m.counts[op.slot] < op.weight {
                return false;
            }
        }
        for op in &ft.multi_read {
            if op.slot == usize::MAX || m.counts[op.slot] < op.weight {
                return false;
            }
        }
        for op in &ft.multi_inhib {
            if m.counts[op.slot] >= op.weight {
                return false;
            }
        }
        true
    }

    pub fn enabled_all(&self, m: &CompactMarking) -> Vec<TransId> {
        let mut out = Vec::new();
        for idx in 0..self.transitions.len() {
            let t = TransId(idx as u32);
            if self.is_enabled(m, t) {
                out.push(t);
            }
        }
        out
    }

    /// Incrementally update `enabled_bs` after firing `fired` from a marking whose
    /// enabled bitset was `prev_bs` into `next_marking`.
    pub fn update_enabled_bitset(
        &self,
        prev_bs: &FixedBitSet,
        fired: TransId,
        next_marking: &CompactMarking,
    ) -> FixedBitSet {
        let mut bs = prev_bs.clone();
        for &w in &self.transitions[fired.index()].watchers {
            bs.set(w.index(), self.is_enabled(next_marking, w));
        }
        bs
    }

    #[inline]
    pub fn fire_enabled(&self, m: &CompactMarking, tid: TransId) -> CompactMarking {
        self.fire_enabled_checked(m, 0, tid, None)
    }

    /// Fires an enabled transition and optionally records any capacity-clamping overflow events.
    #[inline]
    pub fn fire_enabled_checked(
        &self,
        m: &CompactMarking,
        src_state: u32,
        tid: TransId,
        mut overflow_sink: Option<&mut Vec<CapacityOverflowEvent>>,
    ) -> CompactMarking {
        let ft = &self.transitions[tid.index()];
        let mut next = m.clone();
        // 1. Consume inputs.
        for i in 0..self.layout.num_words {
            next.bits[i] &= !ft.clr_words[i];
        }
        for op in &ft.multi_in {
            next.counts[op.slot] -= op.weight;
        }
        // 2. Apply resets and broadcasts to pre-output tokens.
        for &p in &ft.resets {
            next.set_tokens(&self.layout, p, 0);
        }
        for b in &ft.broadcasts {
            let moved = next.tokens(&self.layout, b.src);
            if moved > 0 {
                next.set_tokens(&self.layout, b.src, 0);
                let cur_dst = next.tokens(&self.layout, b.dst);
                let raw_sum = cur_dst.saturating_add(moved);
                let next_val = if let Some(cap) = b.dst_cap {
                    if raw_sum > cap
                        && let Some(sink) = overflow_sink.as_deref_mut()
                    {
                        sink.push(CapacityOverflowEvent {
                            state: src_state,
                            trans: tid,
                            place: b.dst,
                            pre_tokens: cur_dst,
                            added: moved,
                            capacity: cap,
                        });
                    }
                    raw_sum.min(cap)
                } else {
                    raw_sum
                };
                next.set_tokens(&self.layout, b.dst, next_val);
            }
        }
        // 3. Produce outputs (clamped to place capacity, recording contact/overflow if requested).
        for i in 0..self.layout.num_words {
            let overlap = next.bits[i] & ft.set_words[i];
            if overlap != 0
                && let Some(sink) = overflow_sink.as_deref_mut()
            {
                let mut rem = overlap;
                while rem != 0 {
                    let bit = rem.trailing_zeros() as usize;
                    rem &= rem - 1;
                    let place = self.layout.one_safe_places[i * 64 + bit];
                    sink.push(CapacityOverflowEvent {
                        state: src_state,
                        trans: tid,
                        place,
                        pre_tokens: 1,
                        added: 1,
                        capacity: 1,
                    });
                }
            }
            next.bits[i] |= ft.set_words[i];
        }
        for op in &ft.multi_out {
            let pre = next.counts[op.slot];
            let sum = pre.saturating_add(op.weight);
            next.counts[op.slot] = match op.cap {
                Some(c) => {
                    if sum > c
                        && let Some(sink) = overflow_sink.as_deref_mut()
                    {
                        sink.push(CapacityOverflowEvent {
                            state: src_state,
                            trans: tid,
                            place: self.layout.multi_places[op.slot],
                            pre_tokens: pre,
                            added: op.weight,
                            capacity: c,
                        });
                    }
                    sum.min(c)
                }
                None => sum,
            };
        }
        next
    }
}

pub fn explore(
    net: &CompiledNet,
    config: &ExploreConfig,
    extra_visible: &[TransId],
) -> CsrStateGraph {
    if config.threads > 1
        && config.effective_por_mode() == PorMode::Off
        && !config.fail_fast_deadlock
    {
        explore_parallel(net, config, extra_visible)
    } else {
        explore_sequential(net, config, extra_visible)
    }
}

fn explore_sequential(
    net: &CompiledNet,
    config: &ExploreConfig,
    extra_visible: &[TransId],
) -> CsrStateGraph {
    let start = Instant::now();
    let engine = CompiledEngineNet::compile(net, extra_visible);
    let initial = CompactMarking::initial(net, &engine.layout);
    let por_mode = config.effective_por_mode();
    let use_sleep_sets = por_mode == PorMode::Safety;

    let mut states: Vec<CompactMarking> = Vec::new();
    let mut edges: Vec<(u32, u32, TransId)> = Vec::new();
    let mut bfs_parent: Vec<Option<(u32, TransId)>> = Vec::new();
    let mut blocked_states: Vec<u32> = Vec::new();
    let mut truncated_states: Vec<u32> = Vec::new();
    let mut capacity_overflows: Vec<CapacityOverflowEvent> = Vec::new();
    let mut seen_overflow_pairs: HashSet<(PlaceId, TransId), FixedState> =
        HashSet::with_hasher(FixedState::default());
    let mut step_overflows: Vec<CapacityOverflowEvent> = Vec::new();
    let mut seen: HashMap<CompactMarking, u32, FixedState> =
        HashMap::with_hasher(FixedState::default());

    // Maintain initial enabled bitset.
    let mut init_bs = FixedBitSet::with_capacity(net.transitions.len());
    for t in engine.enabled_all(&initial) {
        init_bs.insert(t.index());
    }

    seen.insert(initial.clone(), 0);
    states.push(initial);
    bfs_parent.push(None);

    let mut queue: VecDeque<(u32, FixedBitSet)> = VecDeque::from([(0u32, init_bs)]);
    let mut sleep_sets: HashMap<u32, HashSet<TransId>, FixedState> =
        HashMap::with_hasher(FixedState::default());
    let mut emitted_edges: HashSet<(u32, u32, TransId), FixedState> =
        HashSet::with_hasher(FixedState::default());
    if use_sleep_sets {
        sleep_sets.insert(0, HashSet::new());
    }
    let mut truncated = false;
    let mut unpack_buf = vec![0u16; engine.layout.num_places];

    while let Some((src_idx, enabled_bs)) = match config.strategy {
        SearchStrategy::Bfs => queue.pop_front(),
        SearchStrategy::Dfs => queue.pop_back(),
    } {
        let enabled: Vec<TransId> = enabled_bs.ones().map(|i| TransId(i as u32)).collect();
        if enabled.is_empty() {
            blocked_states.push(src_idx);
            if config.fail_fast_deadlock {
                states[src_idx as usize].unpack_into(&engine.layout, &mut unpack_buf);
                if net.is_deadlock_marking(&unpack_buf) {
                    break;
                }
            }
            continue;
        }

        let current_marking = states[src_idx as usize].clone();

        if por_mode == PorMode::Off {
            for tid in enabled {
                step_overflows.clear();
                let next_m = engine.fire_enabled_checked(
                    &current_marking,
                    src_idx,
                    tid,
                    Some(&mut step_overflows),
                );
                for ev in step_overflows.drain(..) {
                    if seen_overflow_pairs.insert((ev.place, ev.trans)) {
                        capacity_overflows.push(ev);
                    }
                }
                let target_idx = if let Some(&id) = seen.get(&next_m) {
                    id
                } else {
                    if config.state_limit.is_some_and(|lim| states.len() >= lim) {
                        truncated = true;
                        truncated_states.push(src_idx);
                        continue;
                    }
                    let id = states.len() as u32;
                    let next_bs = engine.update_enabled_bitset(&enabled_bs, tid, &next_m);
                    seen.insert(next_m.clone(), id);
                    states.push(next_m);
                    bfs_parent.push(Some((src_idx, tid)));
                    queue.push_back((id, next_bs));
                    id
                };
                if !use_sleep_sets || emitted_edges.insert((src_idx, target_idx, tid)) {
                    edges.push((src_idx, target_idx, tid));
                }
            }
        } else {
            // Ample-set selection tailored to `por_mode`, plus strong C3 cycle proviso for
            // `Branching`/`Liveness` (any cycle-closing hit triggers full expansion) and
            // optional sleep sets for `Safety` only.
            let mut ample = engine.por.select_ample_for_mode(&enabled, net, por_mode);
            let mut sleep = if use_sleep_sets {
                sleep_sets.get(&src_idx).cloned().unwrap_or_default()
            } else {
                HashSet::new()
            };

            let cycle_hit = ample.len() < enabled.len()
                && ample.iter().any(|&tid| {
                    let next_m = engine.fire_enabled(&current_marking, tid);
                    seen.contains_key(&next_m)
                });
            if cycle_hit {
                ample = enabled.clone();
            }

            let to_fire: Vec<TransId> = if use_sleep_sets {
                let filtered: Vec<TransId> = ample
                    .iter()
                    .copied()
                    .filter(|t| !sleep.contains(t))
                    .collect();
                if filtered.is_empty() && !ample.is_empty() {
                    ample
                } else {
                    filtered
                }
            } else {
                ample
            };

            for tid in to_fire {
                step_overflows.clear();
                let next_m = engine.fire_enabled_checked(
                    &current_marking,
                    src_idx,
                    tid,
                    Some(&mut step_overflows),
                );
                for ev in step_overflows.drain(..) {
                    if seen_overflow_pairs.insert((ev.place, ev.trans)) {
                        capacity_overflows.push(ev);
                    }
                }
                let next_bs = engine.update_enabled_bitset(&enabled_bs, tid, &next_m);

                let mut next_sleep = HashSet::new();
                if use_sleep_sets {
                    for &s in &sleep {
                        if s != tid
                            && next_bs.contains(s.index())
                            && engine.por.are_independent(tid, s)
                        {
                            next_sleep.insert(s);
                        }
                    }
                }

                let target_idx = if let Some(&old_id) = seen.get(&next_m) {
                    if use_sleep_sets {
                        let old_sleep = sleep_sets.get(&old_id).cloned().unwrap_or_default();
                        let merged: HashSet<TransId> =
                            old_sleep.intersection(&next_sleep).copied().collect();
                        if merged != old_sleep {
                            sleep_sets.insert(old_id, merged);
                            queue.push_back((old_id, next_bs));
                        }
                    }
                    old_id
                } else {
                    if config.state_limit.is_some_and(|lim| states.len() >= lim) {
                        truncated = true;
                        truncated_states.push(src_idx);
                        continue;
                    }
                    let id = states.len() as u32;
                    seen.insert(next_m.clone(), id);
                    states.push(next_m);
                    bfs_parent.push(Some((src_idx, tid)));
                    if use_sleep_sets {
                        sleep_sets.insert(id, next_sleep);
                    }
                    queue.push_back((id, next_bs));
                    id
                };
                if !use_sleep_sets || emitted_edges.insert((src_idx, target_idx, tid)) {
                    edges.push((src_idx, target_idx, tid));
                }
                if use_sleep_sets {
                    sleep.insert(tid);
                }
            }
        }
    }

    CsrStateGraph::from_raw(
        net,
        engine.layout,
        states,
        edges,
        bfs_parent,
        blocked_states,
        truncated_states,
        capacity_overflows,
        truncated,
        start.elapsed(),
    )
}

/// Lock-free parallel reachability using `papaya::HashMap` + `crossbeam_deque` work stealing.
fn explore_parallel(
    net: &CompiledNet,
    config: &ExploreConfig,
    extra_visible: &[TransId],
) -> CsrStateGraph {
    let start = Instant::now();
    let engine = CompiledEngineNet::compile(net, extra_visible);
    let initial = CompactMarking::initial(net, &engine.layout);

    let seen: papaya::HashMap<CompactMarking, u32, FixedState> =
        papaya::HashMap::with_hasher(FixedState::default());
    let next_id = AtomicU32::new(1);
    let inserted_count = AtomicUsize::new(1);
    let active_tasks = AtomicU32::new(1);
    let truncated = AtomicBool::new(false);
    let limit = config.state_limit.unwrap_or(usize::MAX);

    {
        let guard = seen.pin();
        guard.insert(initial.clone(), 0);
    }

    let injector: Injector<(u32, CompactMarking)> = Injector::new();
    injector.push((0, initial));

    let num_threads = config.threads.max(2);
    let workers: Vec<Worker<(u32, CompactMarking)>> =
        (0..num_threads).map(|_| Worker::new_fifo()).collect();
    let stealers: Vec<_> = workers.iter().map(|w| w.stealer()).collect();

    struct ThreadOut {
        local_states: Vec<(u32, CompactMarking)>,
        local_edges: Vec<(u32, u32, TransId)>,
        local_parents: Vec<(u32, (u32, TransId))>,
        local_blocked: Vec<u32>,
        local_truncated: Vec<u32>,
        local_overflows: Vec<CapacityOverflowEvent>,
    }

    let thread_outs: Vec<ThreadOut> = std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(num_threads);
        for (tid_idx, worker) in workers.into_iter().enumerate() {
            let injector = &injector;
            let stealers = &stealers;
            let seen = &seen;
            let engine = &engine;
            let next_id = &next_id;
            let inserted_count = &inserted_count;
            let active_tasks = &active_tasks;
            let truncated = &truncated;

            handles.push(scope.spawn(move || {
                let mut out = ThreadOut {
                    local_states: Vec::new(),
                    local_edges: Vec::new(),
                    local_parents: Vec::new(),
                    local_blocked: Vec::new(),
                    local_truncated: Vec::new(),
                    local_overflows: Vec::new(),
                };
                let mut local_seen_ov: HashSet<(PlaceId, TransId), FixedState> =
                    HashSet::with_hasher(FixedState::default());
                let mut step_ov: Vec<CapacityOverflowEvent> = Vec::new();
                loop {
                    let task = worker.pop().or_else(|| {
                        std::iter::repeat_with(|| {
                            injector.steal_batch_and_pop(&worker).or_else(|| {
                                stealers
                                    .iter()
                                    .enumerate()
                                    .filter(|(i, _)| *i != tid_idx)
                                    .map(|(_, s)| s.steal())
                                    .find(|res| !res.is_retry())
                                    .unwrap_or(Steal::Retry)
                            })
                        })
                        .find(|r| !r.is_retry())
                        .and_then(|r| r.success())
                    });

                    let Some((src_idx, marking)) = task else {
                        if active_tasks.load(Ordering::Acquire) == 0 {
                            break;
                        }
                        std::thread::yield_now();
                        continue;
                    };

                    let enabled = engine.enabled_all(&marking);
                    if enabled.is_empty() {
                        out.local_blocked.push(src_idx);
                    } else {
                        let guard = seen.pin();
                        for tr in enabled {
                            step_ov.clear();
                            let next_m = engine.fire_enabled_checked(
                                &marking,
                                src_idx,
                                tr,
                                Some(&mut step_ov),
                            );
                            for ev in step_ov.drain(..) {
                                if local_seen_ov.insert((ev.place, ev.trans)) {
                                    out.local_overflows.push(ev);
                                }
                            }
                            if let Some(&dst_idx) = guard.get(&next_m) {
                                out.local_edges.push((src_idx, dst_idx, tr));
                                continue;
                            }
                            let mut reserved = false;
                            loop {
                                let cur = inserted_count.load(Ordering::Acquire);
                                if cur >= limit {
                                    break;
                                }
                                if inserted_count
                                    .compare_exchange_weak(
                                        cur,
                                        cur + 1,
                                        Ordering::AcqRel,
                                        Ordering::Acquire,
                                    )
                                    .is_ok()
                                {
                                    reserved = true;
                                    break;
                                }
                            }
                            if !reserved {
                                truncated.store(true, Ordering::Relaxed);
                                out.local_truncated.push(src_idx);
                                continue;
                            }
                            let candidate_id = next_id.fetch_add(1, Ordering::AcqRel);
                            match guard.try_insert(next_m.clone(), candidate_id) {
                                Ok(_) => {
                                    out.local_states.push((candidate_id, next_m.clone()));
                                    out.local_parents.push((candidate_id, (src_idx, tr)));
                                    out.local_edges.push((src_idx, candidate_id, tr));
                                    active_tasks.fetch_add(1, Ordering::AcqRel);
                                    worker.push((candidate_id, next_m));
                                }
                                Err(err) => {
                                    inserted_count.fetch_sub(1, Ordering::AcqRel);
                                    out.local_edges.push((src_idx, *err.current, tr));
                                }
                            }
                        }
                    }
                    active_tasks.fetch_sub(1, Ordering::AcqRel);
                }
                out
            }));
        }
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });

    // Assemble dense state IDs (note: contended try_insert races may leave unused candidate_id holes,
    // so remap sparse IDs to dense [0..states.len())).
    let mut sparse_pairs: Vec<(u32, CompactMarking)> = vec![(0, CompactMarking::initial(net, &engine.layout))];
    let mut raw_edges = Vec::new();
    let mut sparse_parents = Vec::new();
    let mut raw_blocked = Vec::new();
    let mut raw_truncated = Vec::new();
    let mut raw_overflows = Vec::new();
    for t_out in thread_outs {
        sparse_pairs.extend(t_out.local_states);
        raw_edges.extend(t_out.local_edges);
        sparse_parents.extend(t_out.local_parents);
        raw_blocked.extend(t_out.local_blocked);
        raw_truncated.extend(t_out.local_truncated);
        raw_overflows.extend(t_out.local_overflows);
    }
    sparse_pairs.sort_unstable_by_key(|(id, _)| *id);

    let max_sparse = sparse_pairs.last().map_or(0, |(id, _)| *id as usize);
    let mut remap = vec![u32::MAX; max_sparse + 1];
    let mut states = Vec::with_capacity(sparse_pairs.len());
    for (dense_id, (sparse_id, m)) in sparse_pairs.into_iter().enumerate() {
        remap[sparse_id as usize] = dense_id as u32;
        states.push(m);
    }

    let edges: Vec<(u32, u32, TransId)> = raw_edges
        .into_iter()
        .filter_map(|(s, d, t)| {
            let ds = *remap.get(s as usize)?;
            let dd = *remap.get(d as usize)?;
            (ds != u32::MAX && dd != u32::MAX).then_some((ds, dd, t))
        })
        .collect();

    let mut bfs_parent = vec![None; states.len()];
    for (child, (par, t)) in sparse_parents {
        if let (Some(&dc), Some(&dp)) = (remap.get(child as usize), remap.get(par as usize)) {
            if dc != u32::MAX && dp != u32::MAX {
                bfs_parent[dc as usize] = Some((dp, t));
            }
        }
    }

    let blocked_states = raw_blocked
        .into_iter()
        .filter_map(|s| remap.get(s as usize).copied().filter(|&x| x != u32::MAX))
        .collect();
    let truncated_states = raw_truncated
        .into_iter()
        .filter_map(|s| remap.get(s as usize).copied().filter(|&x| x != u32::MAX))
        .collect();
    let mut seen_ov_global: HashSet<(PlaceId, TransId), FixedState> =
        HashSet::with_hasher(FixedState::default());
    let mut capacity_overflows = Vec::new();
    for mut ev in raw_overflows {
        if let Some(&ds) = remap.get(ev.state as usize)
            && ds != u32::MAX
            && seen_ov_global.insert((ev.place, ev.trans))
        {
            ev.state = ds;
            capacity_overflows.push(ev);
        }
    }

    CsrStateGraph::from_raw(
        net,
        engine.layout,
        states,
        edges,
        bfs_parent,
        blocked_states,
        truncated_states,
        capacity_overflows,
        truncated.load(Ordering::Relaxed),
        start.elapsed(),
    )
}
