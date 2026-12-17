use std::fs;
use std::path::Path;
use std::time::Duration;

use pn_ir::{CompiledNet, TransId};

use crate::marking::{CompactMarking, NetLayout};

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
    pub bfs_parent: Vec<Option<(u32, TransId)>>,
    pub blocked_states: Vec<u32>,
    pub truncated_states: Vec<u32>,
    pub deadlock_states: Vec<u32>,
    pub truncated: bool,
    pub build_time: Duration,
}

impl CsrStateGraph {
    #[allow(clippy::too_many_arguments)]
    pub fn from_raw(
        net: &CompiledNet,
        layout: NetLayout,
        states: Vec<CompactMarking>,
        raw_edges: Vec<(u32, u32, TransId)>,
        bfs_parent: Vec<Option<(u32, TransId)>>,
        mut blocked_states: Vec<u32>,
        mut truncated_states: Vec<u32>,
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

        blocked_states.sort_unstable();
        blocked_states.dedup();
        truncated_states.sort_unstable();
        truncated_states.dedup();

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
            truncated_states,
            deadlock_states,
            truncated,
            build_time,
        }
    }

    #[inline]
    pub fn is_blocked(&self, s: u32) -> bool {
        self.blocked_states.binary_search(&s).is_ok()
    }

    #[inline]
    pub fn is_truncated_frontier(&self, s: u32) -> bool {
        self.truncated_states.binary_search(&s).is_ok()
    }

    pub fn can_reach_truncated_frontier(&self, start: u32) -> bool {
        if !self.truncated || self.truncated_states.is_empty() {
            return false;
        }
        if self.is_truncated_frontier(start) {
            return true;
        }
        let mut seen = vec![false; self.states.len()];
        let mut q = std::collections::VecDeque::new();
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

    #[inline]
    pub fn state_count(&self) -> usize {
        self.states.len()
    }

    #[inline]
    pub fn edge_count(&self) -> usize {
        self.out_targets.len()
    }

    #[inline]
    pub fn out_degree(&self, s: u32) -> usize {
        let idx = s as usize;
        (self.out_offsets[idx + 1] - self.out_offsets[idx]) as usize
    }

    #[inline]
    pub fn out_edges(&self, s: u32) -> impl Iterator<Item = (u32, TransId)> + '_ {
        let start = self.out_offsets[s as usize] as usize;
        let end = self.out_offsets[s as usize + 1] as usize;
        self.out_targets[start..end]
            .iter()
            .copied()
            .zip(self.out_trans[start..end].iter().copied())
    }

    #[inline]
    pub fn in_edges(&self, s: u32) -> impl Iterator<Item = (u32, TransId)> + '_ {
        let start = self.in_offsets[s as usize] as usize;
        let end = self.in_offsets[s as usize + 1] as usize;
        self.in_sources[start..end]
            .iter()
            .copied()
            .zip(self.in_trans[start..end].iter().copied())
    }

    #[inline]
    pub fn state_tokens(&self, s: u32) -> Vec<u16> {
        self.states[s as usize].to_vec(&self.layout)
    }

    /// Reconstruct shortest edge path `(src, trans, dst)` from initial state `0` to `target`.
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
