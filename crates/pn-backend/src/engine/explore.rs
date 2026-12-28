//! Reachability exploration engine (`explore`) and extended P/T net firing semantics.
//!
//! # Enabling & Saturating-Capacity Firing Rule (`CompiledEngineNet`)
//! A transition `t` is enabled at marking `M` iff for every arc incident to `t`:
//! 1. `Input(w)` / `Read(w)`: `M[p] >= w`, and
//! 2. `Inhibitor(w)`: `M[p] < w`.
//! Output place capacities do **not** block enabling (weak / saturating capacity semantics).
//!
//! When enabled, [`CompiledEngineNet::fire_enabled_checked`] updates `M -> M'` in two
//! strictly ordered atomic phases matching UniPN's canonical LPN firing rule:
//! 1. **Pre-removals**:
//!    - Subtract `Input(w)` from 1-safe bitwords and multi-token slots.
//!    - Capture and zero each `BroadcastTo(dst)` source (`k = M[src]`, `M[src] = 0`).
//!    - Apply `Reset` (`M[p] = 0`).
//! 2. **Post-productions**:
//!    - Add `Output(w)` clamped to `cap(p)`. Whenever `pre + added > cap(p)` — including both
//!      `weight == 1` contact on already-marked 1-safe places and `weight >= 2` outputs onto
//!      empty or marked 1-safe places (`onesafe_heavy_out`) — record a [`CapacityOverflowEvent`]
//!      with the exact `(pre_tokens, added, capacity)` into `CsrStateGraph::capacity_overflows`.
//!    - Deliver each captured `BroadcastTo(dst)` token count `k` into `dst` (clamped at
//!      `cap(dst)`, recording a [`CapacityOverflowEvent`] if `cur_dst + k > cap(dst)`).
//!
//! # Exploration Modes & Soundness Invariants
//! - **Sequential (`explore_sequential`)**: Supports BFS/DFS, watcher-driven incremental
//!   enabling updates, `PorMode` ample-set selection with `C3` cycle proviso, `Safety` sleep
//!   sets, and `fail_fast_deadlock`. When `fail_fast_deadlock` breaks while unexpanded states
//!   remain in `queue`, it sets `truncated = true` and drains all remaining queued states into
//!   `truncated_states` so partial graphs never falsely claim completeness.
//! - **Parallel (`explore_parallel`)**: Lock-free reachability via `papaya::HashMap` and
//!   `crossbeam_deque` work stealing (using `Steal::from_iter` so workers probe all peers
//!   rather than stopping at the first empty deque). Bounded `state_limit` enforcement uses a
//!   single packed `AtomicU64` `(reserved, in_flight)` protocol so workers wait for brief
//!   in-flight `try_insert` windows before declaring truncation, guaranteeing zero dropped
//!   edges to discovered states and zero spurious truncation below `state_limit`.

use std::collections::VecDeque;
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, Ordering};
use std::time::Instant;

use crossbeam_deque::{Injector, Steal, Worker};
use fixedbitset::FixedBitSet;
use foldhash::fast::FixedState;
use hashbrown::{HashMap, HashSet};
use crate::ir::{CompiledNet, NetArcKind, PlaceId, TransId};
use smallvec::SmallVec;

use crate::engine::csr_graph::{CapacityOverflowEvent, CsrStateGraph};
use crate::engine::marking::{CompactMarking, LayoutPos, NetLayout};
use crate::engine::por::{PorMode, StaticPor};

/// Frontier traversal order for sequential state-space exploration.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum SearchStrategy {
    #[default]
    Bfs,
    Dfs,
}

/// Configuration knobs controlling state-space exploration, POR, parallelism, and limits.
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
    /// Resolves [`PorMode::Auto`] using `self.use_por`, or returns the explicit [`PorMode`].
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

/// Precompiled per-transition bitmasks, multi-token arc operations, and watcher list.
#[derive(Debug, Clone)]
struct FastTrans {
    pre_words: SmallVec<[u64; 4]>,
    inhib_words: SmallVec<[u64; 4]>,
    clr_words: SmallVec<[u64; 4]>,
    /// Bitmask of 1-safe outputs with aggregated weight `== 1` (overflows iff `pre == 1`).
    set_words: SmallVec<[u64; 4]>,
    /// 1-safe outputs with aggregated weight `>= 2` (`(bit_idx, total_weight)`).
    /// Always overflows `capacity == 1` even when `pre == 0`, recording exact `added = total_weight`.
    onesafe_heavy_out: SmallVec<[(usize, u16); 2]>,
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
    /// Compiles `net` into bit-packed transition descriptors, watcher adjacency lists, and
    /// [`StaticPor`] tables.
    pub fn compile(net: &CompiledNet, extra_visible: &[TransId]) -> Self {
        let layout = NetLayout::from_net(net);
        let w = layout.num_words;
        let mut transitions = Vec::with_capacity(net.num_transitions());
        let mut touched_places: Vec<Vec<PlaceId>> = vec![Vec::new(); net.num_transitions()];
        let mut place_to_watchers: Vec<Vec<TransId>> = vec![Vec::new(); net.num_places()];

        for t in net.transitions() {
            let tid = TransId(t.id.index() as u32);
            let mut ft = FastTrans {
                pre_words: smallvec::smallvec![0u64; w],
                inhib_words: smallvec::smallvec![0u64; w],
                clr_words: smallvec::smallvec![0u64; w],
                set_words: smallvec::smallvec![0u64; w],
                onesafe_heavy_out: SmallVec::new(),
                onesafe_read_words: smallvec::smallvec![0u64; w],
                multi_in: SmallVec::new(),
                multi_out: SmallVec::new(),
                multi_read: SmallVec::new(),
                multi_inhib: SmallVec::new(),
                resets: SmallVec::new(),
                broadcasts: SmallVec::new(),
                watchers: SmallVec::new(),
            };

            // Aggregate output weights per 1-safe bit_idx so both single `Output(w >= 2)`
            // arcs and unmerged parallel `Output(1)` arcs accurately track `added = total_w`.
            let mut onesafe_out_weights = SmallVec::<[(usize, u16); 4]>::new();

            for arc in net.arcs_of_trans(tid) {
                let p = arc.place;
                place_to_watchers[p.index()].push(tid);
                let pos = layout.pos_of[p.index()];

                match arc.kind {
                    NetArcKind::Input(weight) => {
                        touched_places[tid.index()].push(p);
                        match pos {
                            LayoutPos::OneSafe { bit_idx } if weight == 1 => {
                                let wi = bit_idx >> 6;
                                let bi = 1u64 << (bit_idx & 63);
                                ft.pre_words[wi] |= bi;
                                ft.clr_words[wi] |= bi;
                            }
                            LayoutPos::OneSafe { .. } if weight == 0 => {}
                            LayoutPos::OneSafe { .. } => {
                                // Weight > 1 on a 1-safe place is never enabled.
                                ft.multi_in.push(MultiArcOp {
                                    slot: usize::MAX,
                                    weight,
                                    cap: Some(1),
                                });
                            }
                            LayoutPos::Multi { slot_idx } => {
                                ft.multi_in.push(MultiArcOp {
                                    slot: slot_idx,
                                    weight,
                                    cap: net.place_capacity(p),
                                });
                            }
                        }
                    }
                    NetArcKind::Output(weight) => {
                        touched_places[tid.index()].push(p);
                        match pos {
                            LayoutPos::OneSafe { bit_idx } if weight >= 1 => {
                                if let Some(entry) =
                                    onesafe_out_weights.iter_mut().find(|(b, _)| *b == bit_idx)
                                {
                                    entry.1 = entry.1.saturating_add(weight);
                                } else {
                                    onesafe_out_weights.push((bit_idx, weight));
                                }
                            }
                            LayoutPos::OneSafe { .. } => {}
                            LayoutPos::Multi { slot_idx } => {
                                ft.multi_out.push(MultiArcOp {
                                    slot: slot_idx,
                                    weight,
                                    cap: net.place_capacity(p),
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
                        LayoutPos::OneSafe { .. } if weight == 0 => {}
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
                                cap: net.place_capacity(p),
                            });
                        }
                    },
                    NetArcKind::Inhibitor(weight) => match pos {
                        LayoutPos::OneSafe { bit_idx } if weight == 1 => {
                            let wi = bit_idx >> 6;
                            let bi = 1u64 << (bit_idx & 63);
                            ft.inhib_words[wi] |= bi;
                        }
                        LayoutPos::OneSafe { .. } if weight == 0 => {
                            // `M[p] < 0` is unsatisfiable.
                            ft.multi_inhib.push(MultiArcOp {
                                slot: usize::MAX,
                                weight: 0,
                                cap: Some(1),
                            });
                        }
                        LayoutPos::OneSafe { .. } => {
                            // On a 1-safe place (`M[p] <= 1`), `M[p] < w` holds for all `w >= 2`.
                        }
                        LayoutPos::Multi { slot_idx } => {
                            ft.multi_inhib.push(MultiArcOp {
                                slot: slot_idx,
                                weight,
                                cap: net.place_capacity(p),
                            });
                        }
                    },
                    NetArcKind::Reset => {
                        touched_places[tid.index()].push(p);
                        ft.resets.push(p);
                    }
                    NetArcKind::BroadcastTo(dst) => {
                        touched_places[tid.index()].push(p);
                        touched_places[tid.index()].push(dst);
                        place_to_watchers[dst.index()].push(tid);
                        ft.broadcasts.push(BroadcastOp {
                            src: p,
                            dst,
                            dst_cap: net.place_capacity(dst),
                        });
                    }
                }
            }

            // Route 1-safe outputs: weight == 1 uses the fast word bitmask `set_words`,
            // while weight >= 2 goes to `onesafe_heavy_out` so Phase 3 always records exact
            // `(pre_tokens, added = total_w, capacity = 1)` overflow events.
            for (bit_idx, total_w) in onesafe_out_weights {
                if total_w == 1 {
                    let wi = bit_idx >> 6;
                    let bi = 1u64 << (bit_idx & 63);
                    ft.set_words[wi] |= bi;
                } else {
                    ft.onesafe_heavy_out.push((bit_idx, total_w));
                }
            }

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

    /// Returns `true` iff transition `tid` is enabled at marking `m`.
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
            if op.slot == usize::MAX || m.counts[op.slot] >= op.weight {
                return false;
            }
        }
        true
    }

    /// Scans all transitions and returns those enabled at marking `m`.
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

    /// Incrementally updates `enabled_bs` after firing `fired` from a marking whose
    /// enabled bitset was `prev_bs` into `next_marking`, re-evaluating only `watchers[fired]`.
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

    /// Fires enabled transition `tid` from `m` without recording overflow diagnostics.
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
        // Phase 1a: Consume inputs.
        for i in 0..self.layout.num_words {
            next.bits[i] &= !ft.clr_words[i];
        }
        for op in &ft.multi_in {
            next.counts[op.slot] -= op.weight;
        }
        // Phase 1b: Capture and clear BroadcastTo sources before Reset (matching UniPN's
        // canonical two-phase firing semantics).
        let mut broadcast_moves: SmallVec<[(PlaceId, u16, Option<u16>); 2]> = SmallVec::new();
        for b in &ft.broadcasts {
            let moved = next.tokens(&self.layout, b.src);
            if moved > 0 {
                next.set_tokens(&self.layout, b.src, 0);
                broadcast_moves.push((b.dst, moved, b.dst_cap));
            }
        }
        // Phase 1c: Apply resets.
        for &p in &ft.resets {
            next.set_tokens(&self.layout, p, 0);
        }
        // Phase 2a: Produce 1-safe outputs with weight == 1 (overflows iff pre_tokens == 1).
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
        // Phase 2b: Produce 1-safe outputs with total weight >= 2 (always overflows capacity == 1).
        for &(bit_idx, weight) in &ft.onesafe_heavy_out {
            let wi = bit_idx >> 6;
            let bi = 1u64 << (bit_idx & 63);
            let pre = u16::from((next.bits[wi] & bi) != 0);
            if let Some(sink) = overflow_sink.as_deref_mut() {
                sink.push(CapacityOverflowEvent {
                    state: src_state,
                    trans: tid,
                    place: self.layout.one_safe_places[bit_idx],
                    pre_tokens: pre,
                    added: weight,
                    capacity: 1,
                });
            }
            next.bits[wi] |= bi;
        }
        // Phase 2c: Produce multi-token outputs (clamped to place capacity if finite).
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
        // Phase 2d: Deliver captured BroadcastTo moves (clamped to dst capacity if finite).
        for (dst, moved, dst_cap) in broadcast_moves {
            let cur_dst = next.tokens(&self.layout, dst);
            let raw_sum = cur_dst.saturating_add(moved);
            let next_val = if let Some(cap) = dst_cap {
                if raw_sum > cap
                    && let Some(sink) = overflow_sink.as_deref_mut()
                {
                    sink.push(CapacityOverflowEvent {
                        state: src_state,
                        trans: tid,
                        place: dst,
                        pre_tokens: cur_dst,
                        added: moved,
                        capacity: cap,
                    });
                }
                raw_sum.min(cap)
            } else {
                raw_sum
            };
            next.set_tokens(&self.layout, dst, next_val);
        }
        next
    }
}

/// Explores the reachable state space of `net` under `config` and builds a [`CsrStateGraph`].
///
/// Dispatches to the lock-free parallel explorer when `threads > 1`, POR is `Off`, and
/// `fail_fast_deadlock` is disabled; otherwise uses the sequential engine.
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
    explore_sequential_with_stop(net, config, extra_visible, &unipn::NeverStop)
}

fn explore_sequential_with_stop<SC: unipn::StopCondition<CompactMarking>>(
    net: &CompiledNet,
    config: &ExploreConfig,
    extra_visible: &[TransId],
    stop: &SC,
) -> CsrStateGraph {
    let start = Instant::now();
    let engine = CompiledEngineNet::compile(net, extra_visible);
    let initial = CompactMarking::initial(net, &engine.layout);
    let por_mode = config.effective_por_mode();
    let use_sleep_sets = por_mode == PorMode::Safety;

    let mut states: Vec<CompactMarking> = Vec::new();
    let mut edges: Vec<(u32, u32, TransId)> = Vec::new();
    let mut blocked_states: Vec<u32> = Vec::new();
    let mut truncated_states: Vec<u32> = Vec::new();
    let mut capacity_overflows: Vec<CapacityOverflowEvent> = Vec::new();
    let mut seen_overflow_pairs: HashSet<(PlaceId, TransId), FixedState> =
        HashSet::with_hasher(FixedState::default());
    let mut step_overflows: Vec<CapacityOverflowEvent> = Vec::new();
    let mut seen: HashMap<CompactMarking, u32, FixedState> =
        HashMap::with_hasher(FixedState::default());

    // Maintain initial enabled bitset.
    let mut init_bs = FixedBitSet::with_capacity(net.num_transitions());
    for t in engine.enabled_all(&initial) {
        init_bs.insert(t.index());
    }

    seen.insert(initial.clone(), 0);
    states.push(initial);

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
            let stop_now = stop.should_stop(&states[src_idx as usize], src_idx as usize, true)
                || (config.fail_fast_deadlock && {
                    states[src_idx as usize].unpack_into(&engine.layout, &mut unpack_buf);
                    net.is_deadlock_marking(&unpack_buf)
                });
            if stop_now {
                // Any states still queued have not been expanded; mark them as truncated
                // frontiers so downstream checkers do not treat the partial graph as complete.
                if !queue.is_empty() {
                    truncated = true;
                    for (pending_idx, _) in queue.drain(..) {
                        truncated_states.push(pending_idx);
                    }
                }
                break;
            }
            continue;
        }

        if stop.should_stop(&states[src_idx as usize], src_idx as usize, false) {
            truncated = true;
            truncated_states.push(src_idx);
            for (pending_idx, _) in queue.drain(..) {
                truncated_states.push(pending_idx);
            }
            break;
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
        Vec::new(),
        blocked_states,
        truncated_states,
        capacity_overflows,
        truncated,
        start.elapsed(),
    )
}

/// Lock-free parallel reachability using `papaya::HashMap` + `crossbeam_deque` work stealing.
///
/// When `config.state_limit` is finite, a single packed `AtomicU64` (`state_budget`) tracks
/// `(reserved: u32, in_flight: u32)` in its low/high halves:
/// - Reserving a slot atomically increments both `reserved` and `in_flight` while
///   `reserved < limit`.
/// - Completing `try_insert` decrements `in_flight` (on `Ok`, committing the slot) or both
///   `in_flight` and `reserved` (on `Err`, returning the duplicate slot).
/// - If a worker sees `reserved >= limit`, it re-checks `seen` and waits while `in_flight > 0`;
///   once `in_flight == 0`, the Acquire load happens-after every committed `try_insert` and the
///   state set in `seen` is frozen, guaranteeing zero dropped edges to discovered states and
///   zero spurious truncation below `state_limit`.
fn explore_parallel(
    net: &CompiledNet,
    config: &ExploreConfig,
    extra_visible: &[TransId],
) -> CsrStateGraph {
    const INFLIGHT_ONE: u64 = 1u64 << 32;
    const RESERVED_MASK: u64 = 0xFFFF_FFFF;

    let start = Instant::now();
    let engine = CompiledEngineNet::compile(net, extra_visible);
    let initial = CompactMarking::initial(net, &engine.layout);

    let seen: papaya::HashMap<CompactMarking, u32, FixedState> =
        papaya::HashMap::with_hasher(FixedState::default());
    let next_id = AtomicU32::new(1);
    let state_budget = AtomicU64::new(1); // reserved = 1 (initial state), in_flight = 0
    let active_tasks = AtomicU32::new(1);
    let truncated = AtomicBool::new(false);
    let has_limit = config.state_limit.is_some();
    let limit_u32 = config
        .state_limit
        .map_or(u32::MAX, |l| l.min(u32::MAX as usize) as u32);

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
            let state_budget = &state_budget;
            let active_tasks = &active_tasks;
            let truncated = &truncated;

            handles.push(scope.spawn(move || {
                let mut out = ThreadOut {
                    local_states: Vec::new(),
                    local_edges: Vec::new(),
                    local_blocked: Vec::new(),
                    local_truncated: Vec::new(),
                    local_overflows: Vec::new(),
                };
                let mut local_seen_ov: HashSet<(PlaceId, TransId), FixedState> =
                    HashSet::with_hasher(FixedState::default());
                let mut step_ov: Vec<CapacityOverflowEvent> = Vec::new();
                loop {
                    // Pop from local deque, else steal from global injector or ALL peer stealers
                    // (`Steal::from_iter` via `.collect::<Steal<_>>()` short-circuits on Success
                    // and probes every remaining peer when an earlier peer returns Empty).
                    let task = worker.pop().or_else(|| {
                        std::iter::repeat_with(|| {
                            injector.steal_batch_and_pop(&worker).or_else(|| {
                                (1..num_threads)
                                    .map(|offset| {
                                        stealers[(tid_idx + offset) % num_threads]
                                            .steal_batch_and_pop(&worker)
                                    })
                                    .collect::<Steal<_>>()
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

                            if !has_limit {
                                let candidate_id = next_id.fetch_add(1, Ordering::AcqRel);
                                match guard.try_insert(next_m.clone(), candidate_id) {
                                    Ok(_) => {
                                        out.local_states.push((candidate_id, next_m.clone()));
                                        out.local_edges.push((src_idx, candidate_id, tr));
                                        active_tasks.fetch_add(1, Ordering::AcqRel);
                                        worker.push((candidate_id, next_m));
                                    }
                                    Err(err) => {
                                        out.local_edges.push((src_idx, *err.current, tr));
                                    }
                                }
                                continue;
                            }

                            let mut spins = 0u32;
                            let mut resolved = false;
                            let mut reserved = false;
                            loop {
                                let cur = state_budget.load(Ordering::Acquire);
                                let cur_reserved = (cur & RESERVED_MASK) as u32;
                                let cur_inflight = (cur >> 32) as u32;
                                if cur_reserved < limit_u32 {
                                    let next_val = cur + 1 + INFLIGHT_ONE;
                                    if state_budget
                                        .compare_exchange_weak(
                                            cur,
                                            next_val,
                                            Ordering::AcqRel,
                                            Ordering::Acquire,
                                        )
                                        .is_ok()
                                    {
                                        reserved = true;
                                        break;
                                    }
                                    continue;
                                }
                                // Re-check `seen` after the Acquire load: when `cur_inflight == 0`,
                                // every committed `try_insert` happens-before this lookup and the
                                // state set in `seen` is permanently frozen.
                                if let Some(&dst_idx) = guard.get(&next_m) {
                                    out.local_edges.push((src_idx, dst_idx, tr));
                                    resolved = true;
                                    break;
                                }
                                if cur_inflight > 0 {
                                    spins = spins.wrapping_add(1);
                                    if spins < 32 {
                                        std::hint::spin_loop();
                                    } else {
                                        std::thread::yield_now();
                                    }
                                    continue;
                                }
                                break;
                            }

                            if resolved {
                                continue;
                            }
                            if !reserved {
                                truncated.store(true, Ordering::Relaxed);
                                out.local_truncated.push(src_idx);
                                continue;
                            }

                            let candidate_id = next_id.fetch_add(1, Ordering::AcqRel);
                            match guard.try_insert(next_m.clone(), candidate_id) {
                                Ok(_) => {
                                    state_budget.fetch_sub(INFLIGHT_ONE, Ordering::AcqRel);
                                    out.local_states.push((candidate_id, next_m.clone()));
                                    out.local_edges.push((src_idx, candidate_id, tr));
                                    active_tasks.fetch_add(1, Ordering::AcqRel);
                                    worker.push((candidate_id, next_m));
                                }
                                Err(err) => {
                                    state_budget.fetch_sub(INFLIGHT_ONE | 1, Ordering::AcqRel);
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

    // Assemble dense state IDs (contended `try_insert` races may leave unused candidate_id holes,
    // so remap sparse IDs to dense [0..states.len())).
    let mut sparse_pairs: Vec<(u32, CompactMarking)> =
        vec![(0, CompactMarking::initial(net, &engine.layout))];
    let mut raw_edges = Vec::new();
    let mut raw_blocked = Vec::new();
    let mut raw_truncated = Vec::new();
    let mut raw_overflows = Vec::new();
    for t_out in thread_outs {
        sparse_pairs.extend(t_out.local_states);
        raw_edges.extend(t_out.local_edges);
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
        Vec::new(),
        blocked_states,
        truncated_states,
        capacity_overflows,
        truncated.load(Ordering::Relaxed),
        start.elapsed(),
    )
}

/// UniPN [`unipn::TransitionSystem`] adapter backed by a bit-packed [`CompiledEngineNet`].
pub struct CompiledNetSystem<'a> {
    net: &'a CompiledNet,
    engine: CompiledEngineNet,
}

impl<'a> CompiledNetSystem<'a> {
    /// Compiles `net` into a [`unipn::TransitionSystem`] over compact bit-packed markings.
    pub fn new(net: &'a CompiledNet) -> Self {
        let engine = CompiledEngineNet::compile(net, &[]);
        Self { net, engine }
    }

    /// Borrow the underlying [`CompiledNet`].
    pub fn net(&self) -> &'a CompiledNet {
        self.net
    }

    /// Borrow the precompiled [`CompiledEngineNet`].
    pub fn engine(&self) -> &CompiledEngineNet {
        &self.engine
    }

    /// Returns the compact initial marking for [`Self::net`].
    pub fn initial_state(&self) -> CompactMarking {
        CompactMarking::initial(self.net, &self.engine.layout)
    }
}

impl unipn::TransitionSystem for CompiledNetSystem<'_> {
    type State = CompactMarking;
    type Action = unipn::TransitionId;

    fn enabled_actions(&self, state: &Self::State) -> Vec<Self::Action> {
        self.engine
            .enabled_all(state)
            .into_iter()
            .map(|tid| unipn::TransitionId(tid.index()))
            .collect()
    }

    fn fire_action(&self, state: &Self::State, action: &Self::Action) -> Option<Self::State> {
        let idx = action.index();
        if idx >= self.net.num_transitions() {
            return None;
        }
        let tid = TransId(idx as u32);
        if !self.engine.is_enabled(state, tid) {
            return None;
        }
        Some(self.engine.fire_enabled(state, tid))
    }
}

impl unipn::ObservableTransitionSystem for CompiledNetSystem<'_> {
    type Event = unipn::CapacityClampEvent;

    fn fire_observed<O: unipn::StepObserver<Self::Event>>(
        &self,
        state: &Self::State,
        action: &Self::Action,
        observer: &mut O,
    ) -> Option<Self::State> {
        let idx = action.index();
        if idx >= self.net.num_transitions() {
            return None;
        }
        let tid = TransId(idx as u32);
        if !self.engine.is_enabled(state, tid) {
            return None;
        }
        let mut sink = Vec::new();
        let next = self
            .engine
            .fire_enabled_checked(state, 0, tid, Some(&mut sink));
        for ev in sink {
            observer.on_event(unipn::CapacityClampEvent {
                place: unipn::PlaceId(ev.place.index()),
                transition: unipn::TransitionId(ev.trans.index()),
                pre_tokens: usize::from(ev.pre_tokens),
                added: usize::from(ev.added),
                capacity: usize::from(ev.capacity),
            });
        }
        Some(next)
    }
}

/// Pluggable [`unipn::StateExplorer`] backed by `pn-engine`'s compact bit-packed,
/// POR-enabled, and parallel reachability explorer returning [`CsrStateGraph`].
#[derive(Debug, Clone, Default)]
pub struct PnEngineExplorer {
    pub config: ExploreConfig,
    pub extra_visible: Vec<TransId>,
}

impl PnEngineExplorer {
    /// Creates a [`PnEngineExplorer`] with `config` and optional extra POR-visible transitions.
    pub fn new(config: ExploreConfig, extra_visible: Vec<TransId>) -> Self {
        Self {
            config,
            extra_visible,
        }
    }

    /// Explores `sys` from `initial`, halting early whenever `stop` returns `true`
    /// and recording `src_idx` (when unexpanded) plus queued states in
    /// [`CsrStateGraph::truncated_states`].
    pub fn explore_with_stop<'a, SC: unipn::StopCondition<CompactMarking>>(
        &self,
        sys: &CompiledNetSystem<'a>,
        initial: CompactMarking,
        stop: &SC,
    ) -> CsrStateGraph {
        if initial == sys.initial_state() {
            return explore_sequential_with_stop(
                sys.net(),
                &self.config,
                &self.extra_visible,
                stop,
            );
        }
        let mut buf = vec![0u16; sys.engine().layout.num_places];
        initial.unpack_into(&sys.engine().layout, &mut buf);
        let mut custom_net = sys.net().clone();
        for (idx, &tok) in buf.iter().enumerate() {
            custom_net.set_place_initial(PlaceId(idx as u32), tok);
        }
        explore_sequential_with_stop(&custom_net, &self.config, &self.extra_visible, stop)
    }
}

impl<'a> unipn::StateExplorer<CompiledNetSystem<'a>> for PnEngineExplorer {
    type Graph = CsrStateGraph;
    type Error = std::convert::Infallible;

    fn explore(
        &self,
        sys: &CompiledNetSystem<'a>,
        initial: CompactMarking,
    ) -> Result<Self::Graph, Self::Error> {
        if initial == sys.initial_state() {
            return Ok(explore(sys.net(), &self.config, &self.extra_visible));
        }
        // Honor caller-supplied custom initial marking faithfully.
        let mut buf = vec![0u16; sys.engine().layout.num_places];
        initial.unpack_into(&sys.engine().layout, &mut buf);
        let mut custom_net = sys.net().clone();
        for (idx, &tok) in buf.iter().enumerate() {
            custom_net.set_place_initial(PlaceId(idx as u32), tok);
        }
        Ok(explore(&custom_net, &self.config, &self.extra_visible))
    }
}
