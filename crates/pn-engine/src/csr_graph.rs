//! Compressed Sparse Row (CSR) reachability state graph and structural graph queries.
//!
//! # Data Layout & Complexity
//! [`CsrStateGraph`] stores both forward (`out_offsets` / `out_targets` / `out_trans`) and
//! reverse (`in_offsets` / `in_sources` / `in_trans`) adjacency lists in flat contiguous
//! `Vec`s, providing `O(1)` slice iteration over outgoing and incoming edges with zero
//! per-edge heap allocations.
//!
//! # Key Invariants
//! - **Exact BFS Shortest-Path Tree**: [`CsrStateGraph::from_raw`] computes `bfs_parent`
//!   via an `O(|V| + |E|)` BFS over the finalized CSR outgoing edges rooted at `initial = 0`.
//!   As a result, [`CsrStateGraph::shortest_trace_to`] is guaranteed to return a genuine
//!   minimum-hop trace regardless of whether states were explored with BFS, DFS, POR, or
//!   parallel work-stealing.
//! - **Frontier vs. Blocked Separation**: `blocked_states` (zero enabled transitions) and
//!   `truncated_states` (unexpanded frontier states caused by `state_limit` or
//!   `fail_fast_deadlock`) are stored sorted and deduplicated for `O(log N)` membership
//!   tests. `deadlock_states` is the subset of `blocked_states` satisfying
//!   [`CompiledNet::is_deadlock_marking`].
//! - **SCC Condensation**: [`CsrStateGraph::compute_sccs`] runs iterative Tarjan's algorithm
//!   in `O(|V| + |E|)` without risking recursion-stack overflow on deep state graphs.

use std::collections::VecDeque;
use std::fs;
use std::path::Path;
use std::time::Duration;

use fixedbitset::FixedBitSet;
use pn_ir::{CompiledNet, PlaceId, TransId};
use serde::{Deserialize, Serialize};

use crate::marking::{CompactMarking, NetLayout};

/// Recorded capacity-clamping event where firing `trans` from `state` would push
/// `place` above its declared finite capacity (`pre_tokens + added > capacity`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct CapacityOverflowEvent {
    pub state: u32,
    pub trans: TransId,
    pub place: PlaceId,
    pub pre_tokens: u16,
    pub added: u16,
    pub capacity: u16,
}

/// Strongly Connected Component (SCC) condensation and structural liveness properties
/// of a [`CsrStateGraph`].
#[derive(Debug, Clone)]
pub struct SccSummary {
    /// All SCCs discovered by iterative Tarjan's algorithm (each non-empty).
    pub sccs: Vec<Vec<u32>>,
    /// Maps `state_id -> scc_index`.
    pub state_to_scc: Vec<u32>,
    /// Indices into `sccs` with zero outgoing edges to any other SCC (Bottom SCCs).
    pub bsccs: Vec<usize>,
    /// Indices into `sccs` that are Bottom SCCs AND nontrivial (len > 1 or explicit self-loop).
    pub nontrivial_bsccs: Vec<usize>,
    /// True iff the state graph is non-truncated and consists of a single SCC (reversible).
    pub is_reversible: bool,
    /// True iff the state graph is non-truncated and has a unique BSCC (home states exist).
    pub has_home_state: bool,
}

/// Compact Static Compressed Sparse Row (CSR) reachability graph.
/// Outgoing and incoming edge queries are `O(1)` slice accesses with zero per-edge String clones.
#[derive(Debug, Clone)]
pub struct CsrStateGraph {
    pub states: Vec<CompactMarking>,
    pub layout: NetLayout,
    pub initial: u32,
    pub out_offsets: Vec<u32>,
    pub out_targets: Vec<u32>,
    pub out_trans: Vec<TransId>,
    pub in_offsets: Vec<u32>,
    pub in_sources: Vec<u32>,
    pub in_trans: Vec<TransId>,
    /// True shortest-path parent pointers `(parent_state, trans)` rooted at `initial = 0`.
    pub bfs_parent: Vec<Option<(u32, TransId)>>,
    pub blocked_states: Vec<u32>,
    /// Mirror of `blocked_states` as `usize` for zero-allocation [`unipn::StateGraph::blocked_states`].
    pub blocked_states_usize: Vec<usize>,
    pub truncated_states: Vec<u32>,
    /// Mirror of `truncated_states` as `usize` for zero-allocation [`unipn::StateGraph::truncated_states`].
    pub truncated_states_usize: Vec<usize>,
    pub deadlock_states: Vec<u32>,
    pub capacity_overflows: Vec<CapacityOverflowEvent>,
    pub truncated: bool,
    pub build_time: Duration,
}

impl CsrStateGraph {
    /// Builds a [`CsrStateGraph`] from raw states, edges, and exploration metadata.
    ///
    /// Recomputes `bfs_parent` by running an `O(|V| + |E|)` BFS over the assembled CSR
    /// outgoing edges from state `0`, ignoring the caller-supplied `_bfs_parent` hint so
    /// [`Self::shortest_trace_to`] always returns an exact minimum-hop path even when
    /// exploration ran under DFS, sleep-set re-expansion, or multi-threaded execution.
    #[allow(clippy::too_many_arguments)]
    pub fn from_raw(
        net: &CompiledNet,
        layout: NetLayout,
        states: Vec<CompactMarking>,
        raw_edges: Vec<(u32, u32, TransId)>,
        _bfs_parent: Vec<Option<(u32, TransId)>>,
        mut blocked_states: Vec<u32>,
        mut truncated_states: Vec<u32>,
        capacity_overflows: Vec<CapacityOverflowEvent>,
        truncated: bool,
        build_time: Duration,
    ) -> Self {
        let n = states.len();
        let m = raw_edges.len();

        let mut out_counts = vec![0u32; n];
        let mut in_counts = vec![0u32; n];
        for &(s, d, _) in &raw_edges {
            out_counts[s as usize] += 1;
            in_counts[d as usize] += 1;
        }

        let mut out_offsets = vec![0u32; n + 1];
        let mut in_offsets = vec![0u32; n + 1];
        for i in 0..n {
            out_offsets[i + 1] = out_offsets[i] + out_counts[i];
            in_offsets[i + 1] = in_offsets[i] + in_counts[i];
        }

        let mut out_targets = vec![0u32; m];
        let mut out_trans = vec![TransId(0); m];
        let mut in_sources = vec![0u32; m];
        let mut in_trans = vec![TransId(0); m];

        let mut out_cursor = out_offsets[..n].to_vec();
        let mut in_cursor = in_offsets[..n].to_vec();
        for &(s, d, t) in &raw_edges {
            let oi = out_cursor[s as usize] as usize;
            out_cursor[s as usize] += 1;
            out_targets[oi] = d;
            out_trans[oi] = t;

            let ii = in_cursor[d as usize] as usize;
            in_cursor[d as usize] += 1;
            in_sources[ii] = s;
            in_trans[ii] = t;
        }

        // Compute an exact minimum-hop BFS spanning tree rooted at initial state `0`
        // directly over the finalized CSR slices so DFS and parallel explorers still
        // yield true shortest counterexample traces.
        let mut bfs_parent = vec![None; n];
        if n > 0 {
            let mut visited = vec![false; n];
            let mut q = VecDeque::with_capacity(n.min(1024));
            visited[0] = true;
            q.push_back(0u32);
            while let Some(u) = q.pop_front() {
                let start = out_offsets[u as usize] as usize;
                let end = out_offsets[u as usize + 1] as usize;
                for ei in start..end {
                    let v = out_targets[ei];
                    let vu = v as usize;
                    if vu < n && !visited[vu] {
                        visited[vu] = true;
                        bfs_parent[vu] = Some((u, out_trans[ei]));
                        q.push_back(v);
                    }
                }
            }
        }

        blocked_states.sort_unstable();
        blocked_states.dedup();
        let blocked_states_usize: Vec<usize> =
            blocked_states.iter().map(|&s| s as usize).collect();
        truncated_states.sort_unstable();
        truncated_states.dedup();
        let truncated_states_usize: Vec<usize> =
            truncated_states.iter().map(|&s| s as usize).collect();

        let mut buf = vec![0u16; layout.num_places];
        let mut deadlock_states = Vec::new();
        for &s in &blocked_states {
            states[s as usize].unpack_into(&layout, &mut buf);
            if net.is_deadlock_marking(&buf) {
                deadlock_states.push(s);
            }
        }

        Self {
            states,
            layout,
            initial: 0,
            out_offsets,
            out_targets,
            out_trans,
            in_offsets,
            in_sources,
            in_trans,
            bfs_parent,
            blocked_states,
            blocked_states_usize,
            truncated_states,
            truncated_states_usize,
            deadlock_states,
            capacity_overflows,
            truncated,
            build_time,
        }
    }

    /// Computes all Strongly Connected Components (SCCs), Bottom SCCs (BSCCs),
    /// reversibility, and home-state existence in `O(|V| + |E|)` using iterative Tarjan's algorithm.
    pub fn compute_sccs(&self) -> SccSummary {
        let n = self.states.len();
        let mut index = vec![u32::MAX; n];
        let mut lowlink = vec![u32::MAX; n];
        let mut on_stack = vec![false; n];
        let mut stack: Vec<u32> = Vec::new();
        let mut next_idx = 0u32;
        let mut sccs: Vec<Vec<u32>> = Vec::new();
        let mut state_to_scc = vec![u32::MAX; n];

        struct Frame {
            v: u32,
            edge_cursor: usize,
            edge_end: usize,
        }

        for start in 0..n {
            if index[start] != u32::MAX {
                continue;
            }
            let start_u = start as u32;
            index[start] = next_idx;
            lowlink[start] = next_idx;
            next_idx += 1;
            stack.push(start_u);
            on_stack[start] = true;

            let mut call_stack = vec![Frame {
                v: start_u,
                edge_cursor: self.out_offsets[start] as usize,
                edge_end: self.out_offsets[start + 1] as usize,
            }];

            while let Some(top) = call_stack.last_mut() {
                if top.edge_cursor < top.edge_end {
                    let w = self.out_targets[top.edge_cursor];
                    top.edge_cursor += 1;
                    let wu = w as usize;
                    if index[wu] == u32::MAX {
                        index[wu] = next_idx;
                        lowlink[wu] = next_idx;
                        next_idx += 1;
                        stack.push(w);
                        on_stack[wu] = true;
                        call_stack.push(Frame {
                            v: w,
                            edge_cursor: self.out_offsets[wu] as usize,
                            edge_end: self.out_offsets[wu + 1] as usize,
                        });
                    } else if on_stack[wu] {
                        let vu = top.v as usize;
                        if index[wu] < lowlink[vu] {
                            lowlink[vu] = index[wu];
                        }
                    }
                } else {
                    let finished = call_stack.pop().unwrap();
                    let vu = finished.v as usize;
                    if let Some(parent) = call_stack.last() {
                        let pu = parent.v as usize;
                        if lowlink[vu] < lowlink[pu] {
                            lowlink[pu] = lowlink[vu];
                        }
                    }
                    if lowlink[vu] == index[vu] {
                        let cid = sccs.len() as u32;
                        let mut comp = Vec::new();
                        while let Some(w) = stack.pop() {
                            on_stack[w as usize] = false;
                            state_to_scc[w as usize] = cid;
                            comp.push(w);
                            if w == finished.v {
                                break;
                            }
                        }
                        sccs.push(comp);
                    }
                }
            }
        }

        let mut bsccs = Vec::new();
        let mut nontrivial_bsccs = Vec::new();
        for (ci, comp) in sccs.iter().enumerate() {
            let cid = ci as u32;
            let mut has_external = false;
            let mut has_self_loop = false;
            for &s in comp {
                for (dst, _) in self.out_edges(s) {
                    if state_to_scc[dst as usize] != cid {
                        has_external = true;
                        break;
                    }
                    if dst == s {
                        has_self_loop = true;
                    }
                }
                if has_external {
                    break;
                }
            }
            if !has_external {
                bsccs.push(ci);
                if comp.len() > 1 || has_self_loop {
                    nontrivial_bsccs.push(ci);
                }
            }
        }

        let is_reversible = !self.truncated && sccs.len() == 1;
        let has_home_state = !self.truncated && bsccs.len() == 1;
        SccSummary {
            sccs,
            state_to_scc,
            bsccs,
            nontrivial_bsccs,
            is_reversible,
            has_home_state,
        }
    }

    /// Returns a bitset of every `TransId` that fired along at least one edge of this graph.
    pub fn fired_transitions(&self, num_trans: usize) -> FixedBitSet {
        let mut fired = FixedBitSet::with_capacity(num_trans);
        for &tid in &self.out_trans {
            if tid.index() < num_trans {
                fired.insert(tid.index());
            }
        }
        fired
    }

    /// Returns `true` iff state `s` had zero enabled transitions (deadlock or clean termination).
    #[inline]
    pub fn is_blocked(&self, s: u32) -> bool {
        self.blocked_states.binary_search(&s).is_ok()
    }

    /// Returns `true` iff state `s` is an unexpanded or partially expanded truncation frontier.
    #[inline]
    pub fn is_truncated_frontier(&self, s: u32) -> bool {
        self.truncated_states.binary_search(&s).is_ok()
    }

    /// Returns `true` iff `start` can reach any state in `truncated_states` along forward edges.
    pub fn can_reach_truncated_frontier(&self, start: u32) -> bool {
        if !self.truncated || self.truncated_states.is_empty() {
            return false;
        }
        if self.is_truncated_frontier(start) {
            return true;
        }
        let mut seen = vec![false; self.states.len()];
        let mut q = VecDeque::new();
        if (start as usize) < seen.len() {
            seen[start as usize] = true;
            q.push_back(start);
        }
        while let Some(cur) = q.pop_front() {
            for (d, _) in self.out_edges(cur) {
                if self.is_truncated_frontier(d) {
                    return true;
                }
                if (d as usize) < seen.len() && !seen[d as usize] {
                    seen[d as usize] = true;
                    q.push_back(d);
                }
            }
        }
        false
    }

    /// Total number of discovered states in this reachability graph.
    #[inline]
    pub fn state_count(&self) -> usize {
        self.states.len()
    }

    /// Total number of directed transition edges in this reachability graph.
    #[inline]
    pub fn edge_count(&self) -> usize {
        self.out_targets.len()
    }

    /// Out-degree of state `s` in `O(1)`.
    #[inline]
    pub fn out_degree(&self, s: u32) -> usize {
        let idx = s as usize;
        (self.out_offsets[idx + 1] - self.out_offsets[idx]) as usize
    }

    /// Iterates over `(target_state, transition)` outgoing edges of `s` in `O(1)` setup.
    #[inline]
    pub fn out_edges(&self, s: u32) -> impl Iterator<Item = (u32, TransId)> + '_ {
        let start = self.out_offsets[s as usize] as usize;
        let end = self.out_offsets[s as usize + 1] as usize;
        self.out_targets[start..end]
            .iter()
            .copied()
            .zip(self.out_trans[start..end].iter().copied())
    }

    /// Iterates over `(source_state, transition)` incoming edges of `s` in `O(1)` setup.
    #[inline]
    pub fn in_edges(&self, s: u32) -> impl Iterator<Item = (u32, TransId)> + '_ {
        let start = self.in_offsets[s as usize] as usize;
        let end = self.in_offsets[s as usize + 1] as usize;
        self.in_sources[start..end]
            .iter()
            .copied()
            .zip(self.in_trans[start..end].iter().copied())
    }

    /// Unpacks the token vector of state `s` indexed by `PlaceId::index()`.
    #[inline]
    pub fn state_tokens(&self, s: u32) -> Vec<u16> {
        self.states[s as usize].to_vec(&self.layout)
    }

    /// Reconstructs a true shortest edge path `(src, trans, dst)` from `initial` to `target`.
    pub fn shortest_trace_to(&self, target: u32) -> Vec<(u32, TransId, u32)> {
        let mut path = Vec::new();
        let mut cur = target;
        while cur != self.initial {
            let Some((parent, trans)) = self.bfs_parent.get(cur as usize).copied().flatten() else {
                break;
            };
            path.push((parent, trans, cur));
            cur = parent;
        }
        path.reverse();
        path
    }

    /// Renders this state graph in Graphviz DOT format, highlighting deadlock states in red.
    pub fn to_dot(&self, net: &CompiledNet) -> String {
        let mut out = String::from("digraph StateGraph {\n  rankdir=LR;\n");
        let mut buf = vec![0u16; self.layout.num_places];
        for (idx, m) in self.states.iter().enumerate() {
            m.unpack_into(&self.layout, &mut buf);
            let marked: Vec<String> = buf
                .iter()
                .enumerate()
                .filter(|(_, c)| **c > 0)
                .map(|(pi, c)| format!("{}:{}", net.places[pi].name, c))
                .collect();
            let label = CompiledNet::dot_escape(&format!("s{idx}\\n{}", marked.join(", ")));
            let is_dl = self.deadlock_states.binary_search(&(idx as u32)).is_ok();
            let color = if is_dl { ", color=red, penwidth=2" } else { "" };
            out.push_str(&format!("  s{idx} [label=\"{label}\"{color}];\n"));
        }
        for s in 0..self.states.len() {
            for (dst, tr) in self.out_edges(s as u32) {
                let tname = CompiledNet::dot_escape(&net.transitions[tr.index()].name);
                out.push_str(&format!("  s{s} -> s{dst} [label=\"{tname}\"];\n"));
            }
        }
        out.push_str("}\n");
        out
    }

    pub fn write_dot(&self, net: &CompiledNet, path: impl AsRef<Path>) -> std::io::Result<()> {
        let path = path.as_ref();
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent)?;
        }
        fs::write(path, self.to_dot(net))
    }
}

impl unipn::StateGraph for CsrStateGraph {
    type State = CompactMarking;
    type Action = unipn::TransitionId;

    fn state_count(&self) -> usize {
        self.states.len()
    }

    fn edge_count(&self) -> usize {
        self.out_targets.len()
    }

    fn initial_state(&self) -> usize {
        self.initial as usize
    }

    fn state(&self, index: usize) -> Option<&Self::State> {
        self.states.get(index)
    }

    fn for_each_out_edge(&self, state: usize, mut f: impl FnMut(usize, Self::Action)) {
        if state >= self.states.len() {
            return;
        }
        for (dst, tid) in self.out_edges(state as u32) {
            f(dst as usize, unipn::TransitionId(tid.index()));
        }
    }

    fn blocked_states(&self) -> &[usize] {
        &self.blocked_states_usize
    }

    fn truncated_states(&self) -> &[usize] {
        &self.truncated_states_usize
    }

    fn is_truncated(&self) -> bool {
        self.truncated
    }

    fn is_truncated_frontier(&self, state: usize) -> bool {
        u32::try_from(state).is_ok_and(|s| CsrStateGraph::is_truncated_frontier(self, s))
    }

    fn trace_to(&self, target: usize) -> Vec<Self::Action> {
        let Ok(target_u32) = u32::try_from(target) else {
            return Vec::new();
        };
        self.shortest_trace_to(target_u32)
            .into_iter()
            .map(|(_, tid, _)| unipn::TransitionId(tid.index()))
            .collect()
    }
}

impl unipn::BidirStateGraph for CsrStateGraph {
    fn for_each_in_edge(&self, state: usize, mut f: impl FnMut(usize, Self::Action)) {
        if state >= self.states.len() {
            return;
        }
        for (src, tid) in self.in_edges(state as u32) {
            f(src as usize, unipn::TransitionId(tid.index()));
        }
    }
}
