//! Two-Stage Library Audit: lightweight CIR screening + targeted Petri-net slicing.
//!
//! Libraries without a `main()` entry point have no whole-program task graph.
//! Stage 1 (`screen_library_candidates`) performs fast interprocedural lock-order,
//! resource-sharing, and single-function hazard screening over `CirProgram` in O(F * B),
//! obeying Rust visibility (`is_public`) and `&self` / `&mut self` borrow compatibility.
//! Stage 2 (`build_audit_slice`) carves each candidate into a minimal executable
//! `CirProgram` slice (using a synthetic `RayonJoin` wrapper for concurrent pairs)
//! suitable for full Petri-net compilation, state-space exploration, and CTL/LTL checks.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use pn_ir::{
    AliasKey, AtomicOpKind, CirBlock, CirCoroutineDropVariant, CirDropRelease, CirFunc, CirLocal,
    CirProgram, CirSelectBranch, CirStmtOp, CirTerminator, DiagnosticDb, PointsToIndex,
    PrimitiveLocalTag, ReceiverMutability, SourceAnchorId, Spur,
};
use rustc_hash::{FxHashMap, FxHashSet};

use crate::alias_unifier::unify_alias_keys;

/// Maximum held locks tracked per basic-block state during Stage 1 lock-order analysis.
const MAX_HELD_LOCKS_STAGE1: usize = 8;
/// Maximum call-graph propagation rounds for Stage 1 bottom-up summary propagation.
const MAX_PROPAGATION_ITERS: usize = 16;

/// Kind of verification target emitted by Stage 1 screening.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum AuditTargetKind {
    /// Run a single function as entry (reentrancy, async lock-across-await,
    /// blocking syscall in async, cancel-unsafe select!, channel close, internal spawns).
    SingleEntry { func_id: u32 },
    /// Run two public, borrow-compatible functions concurrently under a synthetic
    /// `RayonJoin` root because Stage 1 detected an AB-BA lock-order cycle between them.
    LockOrderPair { func_a: u32, func_b: u32 },
    /// Run two public, borrow-compatible functions concurrently under a synthetic
    /// `RayonJoin` root because Stage 1 detected shared write/sync interaction between them.
    SharedResourcePair { func_a: u32, func_b: u32 },
}

/// Prioritized candidate slice produced by Stage 1 screening.
#[derive(Debug, Clone)]
pub struct AuditTarget {
    pub kind: AuditTargetKind,
    /// Higher priority is verified first when capped by `--lib-audit-max-targets`.
    pub priority: u32,
    pub reason: String,
}

/// Summary statistics from Stage 1 library screening.
#[derive(Debug, Clone, Default)]
pub struct LibAuditScreenStats {
    pub total_funcs: usize,
    pub public_funcs: usize,
    pub single_entries: usize,
    pub lock_order_pairs: usize,
    pub shared_resource_pairs: usize,
    pub pairs_filtered_private: usize,
    pub pairs_filtered_borrow: usize,
    pub targets_selected: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
struct AccessFlags {
    read: bool,
    write: bool,
}

impl AccessFlags {
    fn merge(&mut self, other: Self) {
        self.read |= other.read;
        self.write |= other.write;
    }

    fn conflicts_with(self, other: Self) -> bool {
        (self.write && (other.read || other.write)) || (other.write && (self.read || self.write))
    }
}

#[derive(Debug, Clone, Default)]
struct FuncFacts {
    locks_acquired: BTreeSet<u32>,
    lock_edges: BTreeSet<(u32, u32)>,
    call_sites_with_held: Vec<(u32, BTreeSet<u32>)>,
    callees: BTreeSet<u32>,
    atomics: BTreeMap<u32, AccessFlags>,
    shared_mem: BTreeMap<u32, AccessFlags>,
    condvars: BTreeSet<u32>,
    notifies: BTreeSet<u32>,
    semaphores: BTreeSet<u32>,
    onces: BTreeSet<u32>,
    channels: BTreeSet<u32>,
    channel_pairs: BTreeSet<Spur>,
    self_reentrant: bool,
    has_spawn: bool,
    has_async_hazard: bool,
    has_channel_hazard: bool,
}

struct AliasClassMap {
    class_of: FxHashMap<AliasKey, u32>,
}

impl AliasClassMap {
    fn build(cir: &CirProgram) -> Self {
        let mut keys = Vec::new();
        for func in &cir.funcs {
            for blk in &func.blocks {
                for op in &blk.ops {
                    if let CirStmtOp::SharedMemAccess { alias, .. } = op {
                        keys.push(*alias);
                    }
                }
                collect_term_keys(&blk.term, &mut keys);
            }
            for loc in &func.locals {
                match &loc.tag {
                    Some(PrimitiveLocalTag::LockGuard { receiver: Some(r), .. })
                    | Some(PrimitiveLocalTag::SemaphorePermit { receiver: Some(r), .. }) => {
                        keys.push(*r);
                    }
                    _ => {}
                }
            }
            for variant in &func.coroutine_drops {
                for rel in &variant.releases {
                    match rel {
                        CirDropRelease::Lock { guard_key, .. } => keys.push(*guard_key),
                        CirDropRelease::Semaphore { permit_key, .. } => keys.push(*permit_key),
                    }
                }
            }
        }
        keys.sort_unstable();
        keys.dedup();

        // Use conservative_on_empty = false in Stage 1 so unrelated unknown locals across
        // distinct methods do not collapse into a single giant equivalence class.
        let groups = unify_alias_keys(&keys, &cir.pts, false);
        let mut class_of = FxHashMap::default();
        for (class_id, members) in groups.into_iter().enumerate() {
            for idx in members {
                class_of.insert(keys[idx], class_id as u32);
            }
        }
        Self { class_of }
    }

    fn get(&self, key: AliasKey) -> Option<u32> {
        self.class_of.get(&key).copied()
    }
}

fn collect_term_keys(term: &CirTerminator, out: &mut Vec<AliasKey>) {
    match term {
        CirTerminator::LockAcquire {
            guard_key,
            receiver_key,
            ..
        } => {
            out.push(*guard_key);
            out.push(*receiver_key);
        }
        CirTerminator::LockRelease { guard_key, .. } => out.push(*guard_key),
        CirTerminator::SemaphoreAcquire {
            sem_key,
            permit_key,
            ..
        } => {
            out.push(*sem_key);
            out.push(*permit_key);
        }
        CirTerminator::SemaphoreRelease { permit_key, .. } => out.push(*permit_key),
        CirTerminator::CondvarWait {
            condvar_key,
            guard_key,
            ..
        } => {
            out.push(*condvar_key);
            out.push(*guard_key);
        }
        CirTerminator::CondvarNotify { condvar_key, .. } => out.push(*condvar_key),
        CirTerminator::TokioNotifyWait { notify_key, .. }
        | CirTerminator::TokioNotifySignal { notify_key, .. } => out.push(*notify_key),
        CirTerminator::ChannelSend { chan_key, .. }
        | CirTerminator::ChannelRecv { chan_key, .. }
        | CirTerminator::ChannelClose { chan_key, .. }
        | CirTerminator::ChannelClone { chan_key, .. } => out.push(*chan_key),
        CirTerminator::BarrierWait { barrier_key, .. } => out.push(*barrier_key),
        CirTerminator::AsyncCombinator { branches, .. } => {
            for br in branches {
                if let CirSelectBranch::BarrierWait { barrier_key, .. } = br {
                    out.push(*barrier_key);
                }
            }
        }
        CirTerminator::OnceCall { once_key, .. } => out.push(*once_key),
        CirTerminator::AtomicAccess { atomic_key, .. } => out.push(*atomic_key),
        CirTerminator::CoroutineDrop { releases, .. } => {
            for rel in releases {
                match rel {
                    CirDropRelease::Lock { guard_key, .. } => out.push(*guard_key),
                    CirDropRelease::Semaphore { permit_key, .. } => out.push(*permit_key),
                }
            }
        }
        _ => {}
    }
}

fn direct_term_targets(term: &CirTerminator) -> Vec<u32> {
    match term {
        CirTerminator::Goto { target } => vec![*target],
        CirTerminator::Switch { targets, .. } => targets.clone(),
        CirTerminator::Unwind {
            cleanup_target: Some(t),
            ..
        }
        | CirTerminator::Panic {
            unwind: Some(t), ..
        } => vec![*t],
        CirTerminator::LockAcquire { target, unwind, .. } => {
            let mut v = Vec::new();
            if let Some(t) = target {
                v.push(*t);
            }
            if let Some(u) = unwind {
                v.push(*u);
            }
            v
        }
        CirTerminator::LockRelease { target, .. }
        | CirTerminator::SemaphoreAcquire { target, .. }
        | CirTerminator::SemaphoreRelease { target, .. }
        | CirTerminator::CondvarWait { target, .. }
        | CirTerminator::CondvarNotify { target, .. }
        | CirTerminator::TokioNotifyWait { target, .. }
        | CirTerminator::TokioNotifySignal { target, .. }
        | CirTerminator::ChannelSend { target, .. }
        | CirTerminator::ChannelClose { target, .. }
        | CirTerminator::ChannelClone { target, .. }
        | CirTerminator::BarrierWait { target, .. }
        | CirTerminator::OnceCall { target, .. }
        | CirTerminator::AtomicAccess { target, .. }
        | CirTerminator::Spawn { target, .. }
        | CirTerminator::Join { target, .. }
        | CirTerminator::RayonJoin { target, .. }
        | CirTerminator::AsyncCombinator { target, .. }
        | CirTerminator::AsyncTimerWait { target, .. }
        | CirTerminator::AsyncTimeout { target, .. }
        | CirTerminator::CancelUnsafeOp { target, .. }
        | CirTerminator::BlockingSyscall { target, .. }
        | CirTerminator::Drop { target, .. }
        | CirTerminator::Fallthrough { target, .. } => target.into_iter().copied().collect(),
        CirTerminator::ChannelRecv {
            target, eof_target, ..
        } => {
            let mut v = Vec::new();
            if let Some(t) = target {
                v.push(*t);
            }
            if let Some(e) = eof_target {
                v.push(*e);
            }
            v
        }
        CirTerminator::Call { target, unwind, .. }
        | CirTerminator::DropGlueCall { target, unwind, .. } => {
            let mut v = Vec::new();
            if let Some(t) = target {
                v.push(*t);
            }
            if let Some(u) = unwind {
                v.push(*u);
            }
            v
        }
        CirTerminator::Return {
            suspend_resume_bb: Some(bb),
            ..
        } => vec![*bb],
        _ => Vec::new(),
    }
}

fn analyze_single_func(func: &CirFunc, classes: &AliasClassMap) -> FuncFacts {
    let mut facts = FuncFacts::default();
    let block_map: FxHashMap<u32, &CirBlock> = func.blocks.iter().map(|b| (b.id, b)).collect();
    let mut guard_to_lock: FxHashMap<u32, u32> = FxHashMap::default();
    for loc in &func.locals {
        if let Some(PrimitiveLocalTag::LockGuard {
            receiver: Some(rec),
            ..
        }) = &loc.tag
        {
            let guard_ak = AliasKey::with_field(func.id, loc.idx, loc.field);
            if let (Some(g_cls), Some(l_cls)) = (classes.get(guard_ak), classes.get(*rec)) {
                guard_to_lock.insert(g_cls, l_cls);
            }
        }
    }

    let mut has_send = false;
    let mut has_recv = false;
    let mut has_close = false;
    let mut has_blocking_or_sync_lock = false;

    for blk in &func.blocks {
        for op in &blk.ops {
            if let CirStmtOp::SharedMemAccess {
                alias, is_write, ..
            } = op
            {
                if let Some(cls) = classes.get(*alias) {
                    facts.shared_mem.entry(cls).or_default().merge(AccessFlags {
                        read: !*is_write,
                        write: *is_write,
                    });
                }
            }
        }
        match &blk.term {
            CirTerminator::LockAcquire {
                kind,
                guard_key,
                receiver_key,
                ..
            } => {
                if let Some(l_cls) = classes.get(*receiver_key) {
                    facts.locks_acquired.insert(l_cls);
                    if let Some(g_cls) = classes.get(*guard_key) {
                        guard_to_lock.insert(g_cls, l_cls);
                    }
                }
                if !kind.is_async() {
                    has_blocking_or_sync_lock = true;
                }
            }
            CirTerminator::SemaphoreAcquire { sem_key, .. } => {
                if let Some(cls) = classes.get(*sem_key) {
                    facts.semaphores.insert(cls);
                }
            }
            CirTerminator::CondvarWait { condvar_key, .. }
            | CirTerminator::CondvarNotify { condvar_key, .. } => {
                if let Some(cls) = classes.get(*condvar_key) {
                    facts.condvars.insert(cls);
                }
            }
            CirTerminator::TokioNotifyWait { notify_key, .. }
            | CirTerminator::TokioNotifySignal { notify_key, .. } => {
                if let Some(cls) = classes.get(*notify_key) {
                    facts.notifies.insert(cls);
                }
            }
            CirTerminator::ChannelSend {
                chan_key, pair_key, ..
            } => {
                has_send = true;
                if let Some(cls) = classes.get(*chan_key) {
                    facts.channels.insert(cls);
                }
                if let Some(pk) = pair_key {
                    facts.channel_pairs.insert(*pk);
                }
            }
            CirTerminator::ChannelRecv {
                chan_key, pair_key, ..
            } => {
                has_recv = true;
                if let Some(cls) = classes.get(*chan_key) {
                    facts.channels.insert(cls);
                }
                if let Some(pk) = pair_key {
                    facts.channel_pairs.insert(*pk);
                }
            }
            CirTerminator::ChannelClose {
                chan_key, pair_key, ..
            } => {
                has_close = true;
                if let Some(cls) = classes.get(*chan_key) {
                    facts.channels.insert(cls);
                }
                if let Some(pk) = pair_key {
                    facts.channel_pairs.insert(*pk);
                }
            }
            CirTerminator::OnceCall {
                once_key,
                init_func,
                ..
            } => {
                if let Some(cls) = classes.get(*once_key) {
                    facts.onces.insert(cls);
                }
                if let Some(c) = init_func {
                    facts.callees.insert(*c);
                }
            }
            CirTerminator::AtomicAccess { atomic_key, op, .. } => {
                if let Some(cls) = classes.get(*atomic_key) {
                    let is_write = matches!(
                        op,
                        AtomicOpKind::Store | AtomicOpKind::CmpXchg | AtomicOpKind::Rmw
                    );
                    let is_read = !matches!(op, AtomicOpKind::Store);
                    facts.atomics.entry(cls).or_default().merge(AccessFlags {
                        read: is_read,
                        write: is_write,
                    });
                }
            }
            CirTerminator::Spawn { callee_func, .. } => {
                facts.has_spawn = true;
                if let Some(c) = callee_func {
                    facts.callees.insert(*c);
                }
            }
            CirTerminator::RayonJoin { callees, .. } => {
                facts.has_spawn = true;
                facts.callees.extend(callees.iter().copied());
            }
            CirTerminator::AsyncCombinator {
                is_select,
                branch_funcs,
                ..
            } => {
                facts.has_spawn = true;
                if *is_select {
                    facts.has_async_hazard = true;
                }
                facts.callees.extend(branch_funcs.iter().copied());
            }
            CirTerminator::AsyncTimeout { inner_func, .. } => {
                facts.has_async_hazard = true;
                if let Some(c) = inner_func {
                    facts.callees.insert(*c);
                }
            }
            CirTerminator::CancelUnsafeOp { .. } => {
                facts.has_async_hazard = true;
            }
            CirTerminator::BlockingSyscall { .. } => {
                has_blocking_or_sync_lock = true;
            }
            CirTerminator::Call { callee_funcs, .. } => {
                facts.callees.extend(callee_funcs.iter().copied());
            }
            CirTerminator::DropGlueCall { callee_funcs, .. } => {
                facts.callees.extend(callee_funcs.iter().copied());
            }
            _ => {}
        }
    }

    if func.is_coroutine && has_blocking_or_sync_lock {
        facts.has_async_hazard = true;
    }
    if has_close || (has_send && has_recv) {
        facts.has_channel_hazard = true;
    }

    // Abstract CFG traversal tracking held-lock sets along paths to extract:
    // (a) intra-procedural lock-order edges (held -> next_lock),
    // (b) intra-procedural self-reentrancy (next_lock in held),
    // (c) call sites where locks are held for cross-procedural edge synthesis.
    if let Some(entry_blk) = func.blocks.first() {
        let mut visited: FxHashSet<(u32, Vec<u32>)> = FxHashSet::default();
        let mut queue: VecDeque<(u32, BTreeSet<u32>)> = VecDeque::new();
        let init = BTreeSet::new();
        visited.insert((entry_blk.id, Vec::new()));
        queue.push_back((entry_blk.id, init));

        while let Some((bb_id, mut held)) = queue.pop_front() {
            let Some(blk) = block_map.get(&bb_id) else {
                continue;
            };
            match &blk.term {
                CirTerminator::LockAcquire { receiver_key, .. } => {
                    if let Some(l_cls) = classes.get(*receiver_key) {
                        if held.contains(&l_cls) {
                            facts.self_reentrant = true;
                        } else {
                            for &h in &held {
                                facts.lock_edges.insert((h, l_cls));
                            }
                            if held.len() < MAX_HELD_LOCKS_STAGE1 {
                                held.insert(l_cls);
                            }
                        }
                    }
                }
                CirTerminator::LockRelease { guard_key, .. } => {
                    if let Some(g_cls) = classes.get(*guard_key) {
                        if let Some(l_cls) = guard_to_lock.get(&g_cls) {
                            held.remove(l_cls);
                        }
                    }
                }
                CirTerminator::Drop { local, .. } => {
                    let drop_ak = AliasKey::new(func.id, *local);
                    if let Some(g_cls) = classes.get(drop_ak) {
                        if let Some(l_cls) = guard_to_lock.get(&g_cls) {
                            held.remove(l_cls);
                        }
                    }
                }
                CirTerminator::CoroutineDrop { releases, .. } => {
                    for rel in releases {
                        if let CirDropRelease::Lock { guard_key, .. } = rel {
                            if let Some(g_cls) = classes.get(*guard_key) {
                                if let Some(l_cls) = guard_to_lock.get(&g_cls) {
                                    held.remove(l_cls);
                                }
                            }
                        }
                    }
                }
                CirTerminator::Call { callee_funcs, .. } => {
                    if !held.is_empty() {
                        for &c in callee_funcs {
                            facts.call_sites_with_held.push((c, held.clone()));
                        }
                    }
                }
                CirTerminator::DropGlueCall { callee_funcs, .. } => {
                    if !held.is_empty() {
                        for &cf in callee_funcs {
                            facts.call_sites_with_held.push((cf, held.clone()));
                        }
                    }
                }
                _ => {}
            }

            for succ in direct_term_targets(&blk.term) {
                let sig: Vec<u32> = held.iter().copied().collect();
                if visited.insert((succ, sig)) {
                    queue.push_back((succ, held.clone()));
                }
            }
        }
    }

    facts
}

fn propagate_facts(mut table: FxHashMap<u32, FuncFacts>) -> FxHashMap<u32, FuncFacts> {
    let ids: Vec<u32> = table.keys().copied().collect();
    for _ in 0..MAX_PROPAGATION_ITERS {
        let mut changed = false;
        let snapshot = table.clone();
        for &fid in &ids {
            let Some(orig) = snapshot.get(&fid) else {
                continue;
            };
            let mut next = orig.clone();
            for &cid in &orig.callees {
                let Some(cf) = snapshot.get(&cid) else {
                    continue;
                };
                next.locks_acquired.extend(cf.locks_acquired.iter().copied());
                next.lock_edges.extend(cf.lock_edges.iter().copied());
                for (k, v) in &cf.atomics {
                    next.atomics.entry(*k).or_default().merge(*v);
                }
                for (k, v) in &cf.shared_mem {
                    next.shared_mem.entry(*k).or_default().merge(*v);
                }
                next.condvars.extend(cf.condvars.iter().copied());
                next.notifies.extend(cf.notifies.iter().copied());
                next.semaphores.extend(cf.semaphores.iter().copied());
                next.onces.extend(cf.onces.iter().copied());
                next.channels.extend(cf.channels.iter().copied());
                next.channel_pairs.extend(cf.channel_pairs.iter().copied());
                next.self_reentrant |= cf.self_reentrant;
                next.has_spawn |= cf.has_spawn;
                next.has_async_hazard |= cf.has_async_hazard;
                next.has_channel_hazard |= cf.has_channel_hazard;
            }
            for (cid, held) in &orig.call_sites_with_held {
                let Some(cf) = snapshot.get(cid) else {
                    continue;
                };
                for &h in held {
                    for &l in &cf.locks_acquired {
                        if h == l {
                            next.self_reentrant = true;
                        } else {
                            next.lock_edges.insert((h, l));
                        }
                    }
                }
            }
            if next.lock_edges.len() != orig.lock_edges.len()
                || next.locks_acquired.len() != orig.locks_acquired.len()
                || next.atomics.len() != orig.atomics.len()
                || next.shared_mem.len() != orig.shared_mem.len()
                || next.condvars.len() != orig.condvars.len()
                || next.notifies.len() != orig.notifies.len()
                || next.semaphores.len() != orig.semaphores.len()
                || next.onces.len() != orig.onces.len()
                || next.channels.len() != orig.channels.len()
                || next.channel_pairs.len() != orig.channel_pairs.len()
                || next.self_reentrant != orig.self_reentrant
                || next.has_spawn != orig.has_spawn
                || next.has_async_hazard != orig.has_async_hazard
                || next.has_channel_hazard != orig.has_channel_hazard
            {
                changed = true;
                table.insert(fid, next);
            }
        }
        if !changed {
            break;
        }
    }
    table
}

fn has_directed_cycle(edges: &BTreeSet<(u32, u32)>) -> bool {
    let mut adj: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
    let mut nodes: BTreeSet<u32> = BTreeSet::new();
    for &(u, v) in edges {
        adj.entry(u).or_default().push(v);
        nodes.insert(u);
        nodes.insert(v);
    }
    for &start in &nodes {
        let mut seen = FxHashSet::default();
        let mut stack = vec![start];
        while let Some(cur) = stack.pop() {
            if let Some(nexts) = adj.get(&cur) {
                for &nxt in nexts {
                    if nxt == start {
                        return true;
                    }
                    if seen.insert(nxt) {
                        stack.push(nxt);
                    }
                }
            }
        }
    }
    false
}

fn pair_forms_lock_cycle(a: &FuncFacts, b: &FuncFacts) -> bool {
    if a.lock_edges.is_empty() || b.lock_edges.is_empty() {
        return false;
    }
    for &(u, v) in &a.lock_edges {
        if b.lock_edges.contains(&(v, u)) {
            return true;
        }
    }
    let mut combined = a.lock_edges.clone();
    combined.extend(b.lock_edges.iter().copied());
    has_directed_cycle(&combined) && !has_directed_cycle(&a.lock_edges) && !has_directed_cycle(&b.lock_edges)
}

fn pair_shares_hazard_resource(a: &FuncFacts, b: &FuncFacts) -> Option<&'static str> {
    for (k, af) in &a.shared_mem {
        if let Some(bf) = b.shared_mem.get(k) {
            if af.conflicts_with(*bf) {
                return Some("shared writable memory");
            }
        }
    }
    for (k, af) in &a.atomics {
        if let Some(bf) = b.atomics.get(k) {
            if af.conflicts_with(*bf) {
                return Some("shared atomic operation");
            }
        }
    }
    if a.condvars.iter().any(|k| b.condvars.contains(k)) {
        return Some("shared condvar");
    }
    if a.notifies.iter().any(|k| b.notifies.contains(k)) {
        return Some("shared tokio Notify");
    }
    if a.semaphores.iter().any(|k| b.semaphores.contains(k)) {
        return Some("shared semaphore");
    }
    if a.onces.iter().any(|k| b.onces.contains(k)) {
        return Some("shared Once/OnceLock");
    }
    if a.channel_pairs.iter().any(|k| b.channel_pairs.contains(k))
        || a.channels.iter().any(|k| b.channels.contains(k))
    {
        return Some("shared channel");
    }
    None
}

/// Checks whether two public API functions can legally execute concurrently under Rust's
/// aliasing XOR mutability rules for method receivers.
pub fn are_borrow_compatible(a: &CirFunc, b: &CirFunc) -> bool {
    use ReceiverMutability::*;
    match (a.receiver_mutability, b.receiver_mutability) {
        (None, _) | (_, None) => true,
        _ => {
            if a.receiver_type != b.receiver_type || a.receiver_type.is_none() {
                return true;
            }
            matches!(
                (a.receiver_mutability, b.receiver_mutability),
                (SharedRef, SharedRef)
            )
        }
    }
}

/// Stage 1 screening over a library `CirProgram`.
///
/// Selects prioritized single-function slices and public, borrow-compatible concurrent pairs.
pub fn screen_library_candidates(
    cir: &CirProgram,
    db: &DiagnosticDb,
    max_targets: usize,
) -> (Vec<AuditTarget>, LibAuditScreenStats) {
    let classes = AliasClassMap::build(cir);
    let mut raw_table: FxHashMap<u32, FuncFacts> = FxHashMap::default();
    for f in &cir.funcs {
        raw_table.insert(f.id, analyze_single_func(f, &classes));
    }
    let facts = propagate_facts(raw_table);

    let mut stats = LibAuditScreenStats {
        total_funcs: cir.funcs.len(),
        public_funcs: cir.funcs.iter().filter(|f| f.is_public).count(),
        ..Default::default()
    };

    let mut targets: Vec<AuditTarget> = Vec::new();
    let func_name = |f: &CirFunc| db.resolve(f.def_path).to_string();

    // 1. Single-entry candidates (all non-drop-glue functions: pub and private).
    for f in &cir.funcs {
        if f.is_drop_impl {
            continue;
        }
        let Some(eff) = facts.get(&f.id) else {
            continue;
        };
        let mut prio = 0u32;
        let mut reasons = Vec::new();
        if eff.self_reentrant {
            prio = prio.max(100);
            reasons.push("reentrant lock acquisition");
        }
        if has_directed_cycle(&eff.lock_edges) {
            prio = prio.max(95);
            reasons.push("intra-procedural lock cycle");
        }
        if eff.has_async_hazard {
            prio = prio.max(90);
            reasons.push("async blocking/select/timeout hazard");
        }
        if eff.has_spawn {
            prio = prio.max(85);
            reasons.push("internal spawn/join");
        }
        if eff.has_channel_hazard {
            prio = prio.max(75);
            reasons.push("channel send/recv/close");
        }
        if prio > 0 {
            stats.single_entries += 1;
            targets.push(AuditTarget {
                kind: AuditTargetKind::SingleEntry { func_id: f.id },
                priority: prio,
                reason: format!("{} ({})", func_name(f), reasons.join(", ")),
            });
        }
    }

    // 2. Concurrent public pairs (LockOrderPair + SharedResourcePair).
    for i in 0..cir.funcs.len() {
        for j in i..cir.funcs.len() {
            let fa = &cir.funcs[i];
            let fb = &cir.funcs[j];
            if fa.is_drop_impl || fb.is_drop_impl || fa.is_test_entry || fb.is_test_entry {
                continue;
            }
            if !fa.is_public || !fb.is_public {
                stats.pairs_filtered_private += 1;
                continue;
            }
            if !are_borrow_compatible(fa, fb) {
                stats.pairs_filtered_borrow += 1;
                continue;
            }
            let (Some(ea), Some(eb)) = (facts.get(&fa.id), facts.get(&fb.id)) else {
                continue;
            };
            if pair_forms_lock_cycle(ea, eb) {
                stats.lock_order_pairs += 1;
                targets.push(AuditTarget {
                    kind: AuditTargetKind::LockOrderPair {
                        func_a: fa.id,
                        func_b: fb.id,
                    },
                    priority: 110,
                    reason: format!("AB-BA lock cycle: {} || {}", func_name(fa), func_name(fb)),
                });
            } else if let Some(res_desc) = pair_shares_hazard_resource(ea, eb) {
                stats.shared_resource_pairs += 1;
                targets.push(AuditTarget {
                    kind: AuditTargetKind::SharedResourcePair {
                        func_a: fa.id,
                        func_b: fb.id,
                    },
                    priority: 80,
                    reason: format!("{}: {} || {}", res_desc, func_name(fa), func_name(fb)),
                });
            }
        }
    }

    targets.sort_by(|a, b| b.priority.cmp(&a.priority).then_with(|| a.reason.cmp(&b.reason)));
    if max_targets > 0 && targets.len() > max_targets {
        targets.truncate(max_targets);
    }
    stats.targets_selected = targets.len();
    (targets, stats)
}

/// Screen discovered `#[test]` entry points (`func.is_test_entry == true`) and emit
/// an isolated `SingleEntry` verification target for every test that transitively touches
/// at least one concurrency primitive. Pure sequential tests are skipped.
pub fn screen_test_candidates(
    cir: &CirProgram,
    db: &DiagnosticDb,
    max_targets: usize,
) -> (Vec<AuditTarget>, LibAuditScreenStats) {
    let classes = AliasClassMap::build(cir);
    let mut raw_table: FxHashMap<u32, FuncFacts> = FxHashMap::default();
    for f in &cir.funcs {
        raw_table.insert(f.id, analyze_single_func(f, &classes));
    }
    let facts = propagate_facts(raw_table);

    let mut stats = LibAuditScreenStats {
        total_funcs: cir.funcs.len(),
        public_funcs: cir.funcs.iter().filter(|f| f.is_public).count(),
        ..Default::default()
    };

    let mut targets: Vec<AuditTarget> = Vec::new();
    for f in &cir.funcs {
        if !f.is_test_entry {
            continue;
        }
        let Some(eff) = facts.get(&f.id) else {
            continue;
        };
        let touches_concurrency = !eff.locks_acquired.is_empty()
            || !eff.atomics.is_empty()
            || !eff.shared_mem.is_empty()
            || !eff.condvars.is_empty()
            || !eff.notifies.is_empty()
            || !eff.semaphores.is_empty()
            || !eff.onces.is_empty()
            || !eff.channels.is_empty()
            || !eff.channel_pairs.is_empty()
            || eff.has_spawn
            || eff.has_async_hazard
            || eff.has_channel_hazard
            || eff.self_reentrant;
        if !touches_concurrency {
            continue;
        }

        let mut prio = 0u32;
        let mut reasons = Vec::new();
        if eff.has_spawn {
            prio = prio.max(105);
            reasons.push("spawns tasks/threads");
        }
        if eff.self_reentrant {
            prio = prio.max(100);
            reasons.push("reentrant lock");
        }
        if eff.has_async_hazard {
            prio = prio.max(100);
            reasons.push("async hazard");
        }
        if !eff.locks_acquired.is_empty()
            || eff.has_channel_hazard
            || !eff.channels.is_empty()
            || !eff.channel_pairs.is_empty()
            || !eff.condvars.is_empty()
            || !eff.notifies.is_empty()
            || !eff.semaphores.is_empty()
            || !eff.onces.is_empty()
        {
            prio = prio.max(90);
            reasons.push("sync primitives");
        }
        if !eff.atomics.is_empty() || !eff.shared_mem.is_empty() {
            prio = prio.max(80);
            reasons.push("atomics/shared mem");
        }

        stats.single_entries += 1;
        targets.push(AuditTarget {
            kind: AuditTargetKind::SingleEntry { func_id: f.id },
            priority: prio,
            reason: format!("test {} ({})", db.resolve(f.def_path), reasons.join(", ")),
        });
    }

    targets.sort_by(|a, b| b.priority.cmp(&a.priority).then_with(|| a.reason.cmp(&b.reason)));
    if max_targets > 0 && targets.len() > max_targets {
        targets.truncate(max_targets);
    }
    stats.targets_selected = targets.len();
    (targets, stats)
}

fn collect_reachable_funcs(cir: &CirProgram, roots: &[u32]) -> BTreeSet<u32> {
    let func_map: FxHashMap<u32, &CirFunc> = cir.funcs.iter().map(|f| (f.id, f)).collect();
    let mut visited = BTreeSet::new();
    let mut queue = VecDeque::new();
    for &r in roots {
        if visited.insert(r) {
            queue.push_back(r);
        }
    }
    while let Some(fid) = queue.pop_front() {
        let Some(f) = func_map.get(&fid) else {
            continue;
        };
        for blk in &f.blocks {
            match &blk.term {
                CirTerminator::Call { callee_funcs, .. }
                | CirTerminator::DropGlueCall { callee_funcs, .. } => {
                    for &c in callee_funcs {
                        if visited.insert(c) {
                            queue.push_back(c);
                        }
                    }
                }
                CirTerminator::Spawn {
                    callee_func: Some(callee_func),
                    ..
                }
                | CirTerminator::AsyncTimeout {
                    inner_func: Some(callee_func),
                    ..
                }
                | CirTerminator::OnceCall {
                    init_func: Some(callee_func),
                    ..
                } => {
                    if visited.insert(*callee_func) {
                        queue.push_back(*callee_func);
                    }
                }
                CirTerminator::RayonJoin { callees, .. } => {
                    for &c in callees {
                        if visited.insert(c) {
                            queue.push_back(c);
                        }
                    }
                }
                CirTerminator::Join {
                    matching_callees, ..
                } => {
                    for &c in matching_callees {
                        if visited.insert(c) {
                            queue.push_back(c);
                        }
                    }
                }
                CirTerminator::AsyncCombinator {
                    branch_funcs,
                    branches,
                    ..
                } => {
                    for &c in branch_funcs {
                        if visited.insert(c) {
                            queue.push_back(c);
                        }
                    }
                    for br in branches {
                        if let CirSelectBranch::Coroutine(c) = br {
                            if visited.insert(*c) {
                                queue.push_back(*c);
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }
    visited
}

fn rewrite_alias_key(ak: &mut AliasKey, from_fid: u32, to_fid: u32) {
    if ak.func_id == from_fid {
        ak.func_id = to_fid;
    }
}

fn rewrite_drop_release(rel: &mut CirDropRelease, from_fid: u32, to_fid: u32) {
    match rel {
        CirDropRelease::Lock { guard_key, .. } => rewrite_alias_key(guard_key, from_fid, to_fid),
        CirDropRelease::Semaphore { permit_key, .. } => {
            rewrite_alias_key(permit_key, from_fid, to_fid)
        }
    }
}

fn clone_func_with_id(orig: &CirFunc, new_id: u32, new_def_path: Spur) -> CirFunc {
    let old_id = orig.id;
    let mut cloned = orig.clone();
    cloned.id = new_id;
    cloned.def_path = new_def_path;
    cloned.is_entry = false;
    cloned.is_concurrent_root = false;

    for CirLocal { tag, .. } in &mut cloned.locals {
        match tag {
            Some(PrimitiveLocalTag::LockGuard {
                receiver: Some(r), ..
            })
            | Some(PrimitiveLocalTag::SemaphorePermit {
                receiver: Some(r), ..
            }) => rewrite_alias_key(r, old_id, new_id),
            _ => {}
        }
    }
    for CirLocal { tag, .. } in &mut cloned.projected_guards {
        match tag {
            Some(PrimitiveLocalTag::LockGuard {
                receiver: Some(r), ..
            })
            | Some(PrimitiveLocalTag::SemaphorePermit {
                receiver: Some(r), ..
            }) => rewrite_alias_key(r, old_id, new_id),
            _ => {}
        }
    }
    for CirCoroutineDropVariant { releases, .. } in &mut cloned.coroutine_drops {
        for rel in releases {
            rewrite_drop_release(rel, old_id, new_id);
        }
    }
    for blk in &mut cloned.blocks {
        for op in &mut blk.ops {
            if let CirStmtOp::SharedMemAccess { alias, .. } = op {
                rewrite_alias_key(alias, old_id, new_id);
            }
        }
        match &mut blk.term {
            CirTerminator::LockAcquire {
                guard_key,
                receiver_key,
                ..
            } => {
                rewrite_alias_key(guard_key, old_id, new_id);
                rewrite_alias_key(receiver_key, old_id, new_id);
            }
            CirTerminator::LockRelease { guard_key, .. } => {
                rewrite_alias_key(guard_key, old_id, new_id)
            }
            CirTerminator::SemaphoreAcquire {
                sem_key,
                permit_key,
                ..
            } => {
                rewrite_alias_key(sem_key, old_id, new_id);
                rewrite_alias_key(permit_key, old_id, new_id);
            }
            CirTerminator::SemaphoreRelease { permit_key, .. } => {
                rewrite_alias_key(permit_key, old_id, new_id)
            }
            CirTerminator::CondvarWait {
                condvar_key,
                guard_key,
                ..
            } => {
                rewrite_alias_key(condvar_key, old_id, new_id);
                rewrite_alias_key(guard_key, old_id, new_id);
            }
            CirTerminator::CondvarNotify { condvar_key, .. } => {
                rewrite_alias_key(condvar_key, old_id, new_id)
            }
            CirTerminator::TokioNotifyWait { notify_key, .. }
            | CirTerminator::TokioNotifySignal { notify_key, .. } => {
                rewrite_alias_key(notify_key, old_id, new_id)
            }
            CirTerminator::ChannelSend { chan_key, .. }
            | CirTerminator::ChannelRecv { chan_key, .. }
            | CirTerminator::ChannelClose { chan_key, .. }
            | CirTerminator::ChannelClone { chan_key, .. } => {
                rewrite_alias_key(chan_key, old_id, new_id)
            }
            CirTerminator::BarrierWait { barrier_key, .. } => {
                rewrite_alias_key(barrier_key, old_id, new_id)
            }
            CirTerminator::OnceCall { once_key, .. } => {
                rewrite_alias_key(once_key, old_id, new_id)
            }
            CirTerminator::AtomicAccess { atomic_key, .. } => {
                rewrite_alias_key(atomic_key, old_id, new_id)
            }
            CirTerminator::Spawn { handle_local, .. } => {
                if let Some(h) = handle_local {
                    rewrite_alias_key(h, old_id, new_id);
                }
            }
            CirTerminator::Join { handle_key, .. } => {
                if let Some(h) = handle_key {
                    rewrite_alias_key(h, old_id, new_id);
                }
            }
            CirTerminator::CoroutineDrop { releases, .. } => {
                for rel in releases {
                    rewrite_drop_release(rel, old_id, new_id);
                }
            }
            CirTerminator::AsyncCombinator { branches, .. } => {
                for br in branches {
                    if let CirSelectBranch::BarrierWait { barrier_key, .. } = br {
                        rewrite_alias_key(barrier_key, old_id, new_id);
                    }
                }
            }
            _ => {}
        }
    }

    cloned
}

fn clone_pts_entries_for_func(pts: &mut PointsToIndex, old_id: u32, new_id: u32) {
    let extra_pts: Vec<(AliasKey, _)> = pts
        .points_to
        .iter()
        .filter(|(k, _)| k.func_id == old_id)
        .map(|(k, bm)| {
            let mut nk = *k;
            nk.func_id = new_id;
            (nk, bm.clone())
        })
        .collect();
    for (nk, bm) in extra_pts {
        pts.points_to.insert(nk, bm);
    }

    let extra_tp: Vec<(AliasKey, u32)> = pts
        .type_param_groups
        .iter()
        .filter(|(k, _)| k.func_id == old_id)
        .map(|(k, &grp)| {
            let mut nk = *k;
            nk.func_id = new_id;
            (nk, grp)
        })
        .collect();
    for (nk, grp) in extra_tp {
        pts.type_param_groups.insert(nk, grp);
    }
}

/// Stage 2 slicer: build a self-contained executable `CirProgram` slice for a single
/// Stage 1 `AuditTarget`.
///
/// For `SingleEntry`, sets the target function as `is_entry = true` and `is_concurrent_root = true`.
/// For concurrent pairs (`LockOrderPair`, `SharedResourcePair`), synthesizes a lightweight
/// `__pn_lib_audit_entry` function containing `CirTerminator::RayonJoin { callees: [func_a, callee_b] }`.
/// If `func_a == func_b`, clones `func_b` to a fresh `func_id` while sharing identical
/// `PointsToIndex` provenance so two concurrent invocations do not share a single `FuncStart` token.
pub fn build_audit_slice(
    cir: &CirProgram,
    db: &mut DiagnosticDb,
    target: &AuditTarget,
) -> CirProgram {
    let roots: Vec<u32> = match &target.kind {
        AuditTargetKind::SingleEntry { func_id } => vec![*func_id],
        AuditTargetKind::LockOrderPair { func_a, func_b }
        | AuditTargetKind::SharedResourcePair { func_a, func_b } => vec![*func_a, *func_b],
    };
    let keep = collect_reachable_funcs(cir, &roots);
    let max_id = cir.funcs.iter().map(|f| f.id).max().unwrap_or(0);

    let mut slice_funcs: Vec<CirFunc> = cir
        .funcs
        .iter()
        .filter(|f| keep.contains(&f.id))
        .cloned()
        .collect();
    for f in &mut slice_funcs {
        f.is_entry = false;
        f.is_concurrent_root = false;
    }

    let mut slice_pts = cir.pts.clone();

    let entry_func = match &target.kind {
        AuditTargetKind::SingleEntry { func_id } => {
            for f in &mut slice_funcs {
                if f.id == *func_id {
                    f.is_entry = true;
                    f.is_concurrent_root = true;
                }
            }
            Some(*func_id)
        }
        AuditTargetKind::LockOrderPair { func_a, func_b }
        | AuditTargetKind::SharedResourcePair { func_a, func_b } => {
            let mut next_fresh_id = max_id + 1;
            let callee_b = if func_a == func_b {
                if let Some(orig) = slice_funcs.iter().find(|f| f.id == *func_b).cloned() {
                    let clone_id = next_fresh_id;
                    next_fresh_id += 1;
                    let orig_name = db.resolve(orig.def_path).to_string();
                    let clone_sym = db.intern(&format!("{orig_name}#concurrent_clone"));
                    clone_pts_entries_for_func(&mut slice_pts, *func_b, clone_id);
                    slice_funcs.push(clone_func_with_id(&orig, clone_id, clone_sym));
                    clone_id
                } else {
                    *func_b
                }
            } else {
                *func_b
            };

            let entry_id = next_fresh_id;
            let entry_sym = db.intern(&format!("{}::__pn_lib_audit_entry", cir.crate_name));
            let synthetic_entry = CirFunc {
                id: entry_id,
                def_path: entry_sym,
                is_coroutine: false,
                is_entry: true,
                is_concurrent_root: true,
                is_public: false,
                receiver_mutability: ReceiverMutability::None,
                receiver_type: None,
                is_drop_impl: false,
                is_test_entry: false,
                locals: Vec::new(),
                projected_guards: Vec::new(),
                coroutine_drops: Vec::new(),
                predicates: Vec::new(),
                blocks: vec![
                    CirBlock {
                        id: 0,
                        is_cleanup: false,
                        ops: Vec::new(),
                        term: CirTerminator::RayonJoin {
                            callees: vec![*func_a, callee_b],
                            target: Some(1),
                            anchor: SourceAnchorId::NONE,
                        },
                        anchor: SourceAnchorId::NONE,
                    },
                    CirBlock {
                        id: 1,
                        is_cleanup: false,
                        ops: Vec::new(),
                        term: CirTerminator::Return {
                            is_poll_pending: false,
                            suspend_resume_bb: None,
                            anchor: SourceAnchorId::NONE,
                        },
                        anchor: SourceAnchorId::NONE,
                    },
                ],
            };
            slice_funcs.push(synthetic_entry);
            Some(entry_id)
        }
    };

    CirProgram {
        crate_name: cir.crate_name.clone(),
        entry_func,
        funcs: slice_funcs,
        pts: slice_pts,
        embedded_specs: cir.embedded_specs.clone(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{LowerOptions, ModelRegistry, compile_cir_to_net};
    use pn_ir::{LockKind, NetArcKind, PlaceRoleKind};
    use roaring::RoaringBitmap;

    fn mk_anchor(db: &mut DiagnosticDb, file: pn_ir::FileId, line: u32) -> SourceAnchorId {
        db.add_anchor(pn_ir::SourceAnchor {
            file,
            start_line: line,
            start_col: 1,
            end_line: line,
            end_col: 2,
            ..Default::default()
        })
    }

    fn mk_lock_fn(
        id: u32,
        name: &str,
        is_public: bool,
        recv_mut: ReceiverMutability,
        recv_ty: Option<&str>,
        first_lock: AliasKey,
        first_guard: AliasKey,
        second_lock: AliasKey,
        second_guard: AliasKey,
        db: &mut DiagnosticDb,
        file: pn_ir::FileId,
    ) -> CirFunc {
        let a1 = mk_anchor(db, file, id * 10 + 1);
        let a2 = mk_anchor(db, file, id * 10 + 2);
        let ty_lock = db.intern("std::sync::Mutex<u32>");
        let ty_guard = db.intern("std::sync::MutexGuard<u32>");
        CirFunc {
            id,
            def_path: db.intern(name),
            is_coroutine: false,
            is_entry: false,
            is_concurrent_root: false,
            is_public,
            receiver_mutability: recv_mut,
            receiver_type: recv_ty.map(|s| db.intern(s)),
            is_drop_impl: false,
            is_test_entry: false,
            locals: vec![
                CirLocal {
                    idx: first_lock.local,
                    field: first_lock.field,
                    var_name: None,
                    ty_str: ty_lock,
                    tag: None,
                    anchor: a1,
                },
                CirLocal {
                    idx: first_guard.local,
                    field: first_guard.field,
                    var_name: None,
                    ty_str: ty_guard,
                    tag: Some(PrimitiveLocalTag::LockGuard {
                        kind: LockKind::StdMutex,
                        receiver: Some(first_lock),
                        field: first_lock.field,
                    }),
                    anchor: a1,
                },
                CirLocal {
                    idx: second_lock.local,
                    field: second_lock.field,
                    var_name: None,
                    ty_str: ty_lock,
                    tag: None,
                    anchor: a2,
                },
                CirLocal {
                    idx: second_guard.local,
                    field: second_guard.field,
                    var_name: None,
                    ty_str: ty_guard,
                    tag: Some(PrimitiveLocalTag::LockGuard {
                        kind: LockKind::StdMutex,
                        receiver: Some(second_lock),
                        field: second_lock.field,
                    }),
                    anchor: a2,
                },
            ],
            projected_guards: Vec::new(),
            coroutine_drops: Vec::new(),
            predicates: Vec::new(),
            blocks: vec![
                CirBlock {
                    id: 0,
                    is_cleanup: false,
                    ops: Vec::new(),
                    term: CirTerminator::LockAcquire {
                        kind: LockKind::StdMutex,
                        guard_key: first_guard,
                        receiver_key: first_lock,
                        target: Some(1),
                        unwind: None,
                        anchor: a1,
                    },
                    anchor: a1,
                },
                CirBlock {
                    id: 1,
                    is_cleanup: false,
                    ops: Vec::new(),
                    term: CirTerminator::LockAcquire {
                        kind: LockKind::StdMutex,
                        guard_key: second_guard,
                        receiver_key: second_lock,
                        target: Some(2),
                        unwind: None,
                        anchor: a2,
                    },
                    anchor: a2,
                },
                CirBlock {
                    id: 2,
                    is_cleanup: false,
                    ops: Vec::new(),
                    term: CirTerminator::LockRelease {
                        guard_key: second_guard,
                        kind: LockKind::StdMutex,
                        target: Some(3),
                        is_cleanup: false,
                        anchor: a2,
                    },
                    anchor: a2,
                },
                CirBlock {
                    id: 3,
                    is_cleanup: false,
                    ops: Vec::new(),
                    term: CirTerminator::LockRelease {
                        guard_key: first_guard,
                        kind: LockKind::StdMutex,
                        target: Some(4),
                        is_cleanup: false,
                        anchor: a1,
                    },
                    anchor: a1,
                },
                CirBlock {
                    id: 4,
                    is_cleanup: false,
                    ops: Vec::new(),
                    term: CirTerminator::Return {
                        is_poll_pending: false,
                        suspend_resume_bb: None,
                        anchor: a1,
                    },
                    anchor: a1,
                },
            ],
        }
    }

    #[test]
    fn screen_selects_public_shared_ref_abba_pair_and_compiles_slice() {
        let mut db = DiagnosticDb::new();
        let file = db.register_file("src/lib.rs", None);

        let a_l1 = AliasKey::new(0, 1);
        let a_g1 = AliasKey::new(0, 2);
        let a_l2 = AliasKey::new(0, 3);
        let a_g2 = AliasKey::new(0, 4);

        let b_l2 = AliasKey::new(1, 1);
        let b_g2 = AliasKey::new(1, 2);
        let b_l1 = AliasKey::new(1, 3);
        let b_g1 = AliasKey::new(1, 4);

        let mut pts = PointsToIndex::default();
        pts.insert_type_param_group(a_l1, 100);
        pts.insert_type_param_group(b_l1, 100);
        pts.insert_type_param_group(a_l2, 200);
        pts.insert_type_param_group(b_l2, 200);

        let cir = CirProgram {
            crate_name: "demo_lib".into(),
            entry_func: None,
            pts,
            embedded_specs: Vec::new(),
            funcs: vec![
                mk_lock_fn(
                    0,
                    "demo_lib::Pair::left_right",
                    true,
                    ReceiverMutability::SharedRef,
                    Some("Pair"),
                    a_l1,
                    a_g1,
                    a_l2,
                    a_g2,
                    &mut db,
                    file,
                ),
                mk_lock_fn(
                    1,
                    "demo_lib::Pair::right_left",
                    true,
                    ReceiverMutability::SharedRef,
                    Some("Pair"),
                    b_l2,
                    b_g2,
                    b_l1,
                    b_g1,
                    &mut db,
                    file,
                ),
            ],
        };

        let (targets, stats) = screen_library_candidates(&cir, &db, 64);
        assert_eq!(stats.lock_order_pairs, 1);
        assert_eq!(
            targets[0].kind,
            AuditTargetKind::LockOrderPair {
                func_a: 0,
                func_b: 1
            }
        );

        let slice = build_audit_slice(&cir, &mut db, &targets[0]);
        assert_eq!(slice.funcs.len(), 3);
        let net = compile_cir_to_net(
            &slice,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        assert!(net
            .places
            .iter()
            .any(|p| matches!(p.role, PlaceRoleKind::ResourcePool(_)) && p.initial == 1));
    }

    #[test]
    fn screen_filters_private_pairs_but_keeps_private_reentrant_single_entry() {
        let mut db = DiagnosticDb::new();
        let file = db.register_file("src/lib.rs", None);

        let a_l1 = AliasKey::new(0, 1);
        let a_g1 = AliasKey::new(0, 2);
        let a_l2 = AliasKey::new(0, 3);
        let a_g2 = AliasKey::new(0, 4);

        let b_l2 = AliasKey::new(1, 1);
        let b_g2 = AliasKey::new(1, 2);
        let b_l1 = AliasKey::new(1, 3);
        let b_g1 = AliasKey::new(1, 4);

        let p_l1 = AliasKey::new(2, 1);
        let p_g1 = AliasKey::new(2, 2);
        let p_l1_again = AliasKey::new(2, 1);
        let p_g2 = AliasKey::new(2, 3);

        let mut pts = PointsToIndex::default();
        pts.insert_type_param_group(a_l1, 10);
        pts.insert_type_param_group(b_l1, 10);
        pts.insert_type_param_group(a_l2, 20);
        pts.insert_type_param_group(b_l2, 20);

        let cir = CirProgram {
            crate_name: "demo_lib".into(),
            entry_func: None,
            pts,
            embedded_specs: Vec::new(),
            funcs: vec![
                mk_lock_fn(
                    0,
                    "demo_lib::pub_ab",
                    true,
                    ReceiverMutability::None,
                    None,
                    a_l1,
                    a_g1,
                    a_l2,
                    a_g2,
                    &mut db,
                    file,
                ),
                mk_lock_fn(
                    1,
                    "demo_lib::priv_ba",
                    false,
                    ReceiverMutability::None,
                    None,
                    b_l2,
                    b_g2,
                    b_l1,
                    b_g1,
                    &mut db,
                    file,
                ),
                mk_lock_fn(
                    2,
                    "demo_lib::priv_reentrant",
                    false,
                    ReceiverMutability::None,
                    None,
                    p_l1,
                    p_g1,
                    p_l1_again,
                    p_g2,
                    &mut db,
                    file,
                ),
            ],
        };

        let (targets, stats) = screen_library_candidates(&cir, &db, 64);
        assert_eq!(stats.lock_order_pairs, 0);
        assert!(stats.pairs_filtered_private > 0);
        assert_eq!(
            targets
                .iter()
                .filter(|t| matches!(t.kind, AuditTargetKind::SingleEntry { func_id: 2 }))
                .count(),
            1
        );
    }

    #[test]
    fn screen_filters_borrow_incompatible_mut_self_pairs() {
        let mut db = DiagnosticDb::new();
        let file = db.register_file("src/lib.rs", None);

        let mut pts = PointsToIndex::default();
        pts.insert_type_param_group(AliasKey::new(0, 1), 10);
        pts.insert_type_param_group(AliasKey::new(1, 3), 10);
        pts.insert_type_param_group(AliasKey::new(0, 3), 20);
        pts.insert_type_param_group(AliasKey::new(1, 1), 20);

        let cir = CirProgram {
            crate_name: "demo_lib".into(),
            entry_func: None,
            pts,
            embedded_specs: Vec::new(),
            funcs: vec![
                mk_lock_fn(
                    0,
                    "demo_lib::Pair::mut_ab",
                    true,
                    ReceiverMutability::MutRef,
                    Some("Pair"),
                    AliasKey::new(0, 1),
                    AliasKey::new(0, 2),
                    AliasKey::new(0, 3),
                    AliasKey::new(0, 4),
                    &mut db,
                    file,
                ),
                mk_lock_fn(
                    1,
                    "demo_lib::Pair::mut_ba",
                    true,
                    ReceiverMutability::MutRef,
                    Some("Pair"),
                    AliasKey::new(1, 1),
                    AliasKey::new(1, 2),
                    AliasKey::new(1, 3),
                    AliasKey::new(1, 4),
                    &mut db,
                    file,
                ),
            ],
        };

        let (targets, stats) = screen_library_candidates(&cir, &db, 64);
        assert_eq!(stats.lock_order_pairs, 0);
        assert!(stats.pairs_filtered_borrow >= 1);
        assert!(targets.is_empty());
    }

    #[test]
    fn screen_propagates_interprocedural_lock_edges() {
        let mut db = DiagnosticDb::new();
        let file = db.register_file("src/lib.rs", None);
        let anc = mk_anchor(&mut db, file, 1);

        let mut pts = PointsToIndex::default();
        let outer_l1 = AliasKey::new(0, 1);
        let outer_g1 = AliasKey::new(0, 2);
        let helper_l2 = AliasKey::new(1, 1);
        let helper_g2 = AliasKey::new(1, 2);
        let rev_l2 = AliasKey::new(2, 1);
        let rev_g2 = AliasKey::new(2, 2);
        let rev_l1 = AliasKey::new(2, 3);
        let rev_g1 = AliasKey::new(2, 4);
        pts.insert_type_param_group(outer_l1, 1);
        pts.insert_type_param_group(rev_l1, 1);
        pts.insert_type_param_group(helper_l2, 2);
        pts.insert_type_param_group(rev_l2, 2);

        let helper = CirFunc {
            id: 1,
            def_path: db.intern("demo_lib::helper_take_l2"),
            is_coroutine: false,
            is_entry: false,
            is_concurrent_root: false,
            is_public: false,
            receiver_mutability: ReceiverMutability::None,
            receiver_type: None,
            is_drop_impl: false,
            is_test_entry: false,
            locals: vec![],
            projected_guards: vec![],
            coroutine_drops: vec![],
            predicates: vec![],
            blocks: vec![
                CirBlock {
                    id: 0,
                    is_cleanup: false,
                    ops: vec![],
                    term: CirTerminator::LockAcquire {
                        kind: LockKind::StdMutex,
                        guard_key: helper_g2,
                        receiver_key: helper_l2,
                        target: Some(1),
                        unwind: None,
                        anchor: anc,
                    },
                    anchor: anc,
                },
                CirBlock {
                    id: 1,
                    is_cleanup: false,
                    ops: vec![],
                    term: CirTerminator::LockRelease {
                        guard_key: helper_g2,
                        kind: LockKind::StdMutex,
                        target: Some(2),
                        is_cleanup: false,
                        anchor: anc,
                    },
                    anchor: anc,
                },
                CirBlock {
                    id: 2,
                    is_cleanup: false,
                    ops: vec![],
                    term: CirTerminator::Return {
                        is_poll_pending: false,
                        suspend_resume_bb: None,
                        anchor: anc,
                    },
                    anchor: anc,
                },
            ],
        };

        let outer = CirFunc {
            id: 0,
            def_path: db.intern("demo_lib::pub_outer"),
            is_coroutine: false,
            is_entry: false,
            is_concurrent_root: false,
            is_public: true,
            receiver_mutability: ReceiverMutability::SharedRef,
            receiver_type: Some(db.intern("State")),
            is_drop_impl: false,
            is_test_entry: false,
            locals: vec![],
            projected_guards: vec![],
            coroutine_drops: vec![],
            predicates: vec![],
            blocks: vec![
                CirBlock {
                    id: 0,
                    is_cleanup: false,
                    ops: vec![],
                    term: CirTerminator::LockAcquire {
                        kind: LockKind::StdMutex,
                        guard_key: outer_g1,
                        receiver_key: outer_l1,
                        target: Some(1),
                        unwind: None,
                        anchor: anc,
                    },
                    anchor: anc,
                },
                CirBlock {
                    id: 1,
                    is_cleanup: false,
                    ops: vec![],
                    term: CirTerminator::Call {
                        callee_funcs: vec![1],
                        callee_name: db.intern("demo_lib::helper_take_l2"),
                        target: Some(2),
                        unwind: None,
                        anchor: anc,
                    },
                    anchor: anc,
                },
                CirBlock {
                    id: 2,
                    is_cleanup: false,
                    ops: vec![],
                    term: CirTerminator::LockRelease {
                        guard_key: outer_g1,
                        kind: LockKind::StdMutex,
                        target: Some(3),
                        is_cleanup: false,
                        anchor: anc,
                    },
                    anchor: anc,
                },
                CirBlock {
                    id: 3,
                    is_cleanup: false,
                    ops: vec![],
                    term: CirTerminator::Return {
                        is_poll_pending: false,
                        suspend_resume_bb: None,
                        anchor: anc,
                    },
                    anchor: anc,
                },
            ],
        };

        let rev = mk_lock_fn(
            2,
            "demo_lib::pub_rev",
            true,
            ReceiverMutability::SharedRef,
            Some("State"),
            rev_l2,
            rev_g2,
            rev_l1,
            rev_g1,
            &mut db,
            file,
        );

        let cir = CirProgram {
            crate_name: "demo_lib".into(),
            entry_func: None,
            pts,
            embedded_specs: Vec::new(),
            funcs: vec![outer, helper, rev],
        };

        let (targets, stats) = screen_library_candidates(&cir, &db, 64);
        assert_eq!(stats.lock_order_pairs, 1);
        assert_eq!(
            targets[0].kind,
            AuditTargetKind::LockOrderPair {
                func_a: 0,
                func_b: 2
            }
        );
    }

    #[test]
    fn self_concurrent_pair_clones_func_id_and_preserves_resource_aliasing() {
        let mut db = DiagnosticDb::new();
        let file = db.register_file("src/lib.rs", None);
        let anc = mk_anchor(&mut db, file, 1);

        let mut pts = PointsToIndex::default();
        let mut bm = RoaringBitmap::new();
        bm.insert(42);
        let ak = AliasKey::new(0, 1);
        pts.insert_points_to(ak, bm);

        let f = CirFunc {
            id: 0,
            def_path: db.intern("demo_lib::Counter::bump"),
            is_coroutine: false,
            is_entry: false,
            is_concurrent_root: false,
            is_public: true,
            receiver_mutability: ReceiverMutability::SharedRef,
            receiver_type: Some(db.intern("Counter")),
            is_drop_impl: false,
            is_test_entry: false,
            locals: vec![],
            projected_guards: vec![],
            coroutine_drops: vec![],
            predicates: vec![],
            blocks: vec![
                CirBlock {
                    id: 0,
                    is_cleanup: false,
                    ops: vec![],
                    term: CirTerminator::AtomicAccess {
                        atomic_key: ak,
                        op: AtomicOpKind::Rmw,
                        ord: pn_ir::AtomicOrd::Relaxed,
                        target: Some(1),
                        anchor: anc,
                    },
                    anchor: anc,
                },
                CirBlock {
                    id: 1,
                    is_cleanup: false,
                    ops: vec![],
                    term: CirTerminator::Return {
                        is_poll_pending: false,
                        suspend_resume_bb: None,
                        anchor: anc,
                    },
                    anchor: anc,
                },
            ],
        };

        let cir = CirProgram {
            crate_name: "demo_lib".into(),
            entry_func: None,
            pts,
            embedded_specs: Vec::new(),
            funcs: vec![f],
        };

        let (targets, stats) = screen_library_candidates(&cir, &db, 64);
        assert_eq!(stats.shared_resource_pairs, 1);
        assert_eq!(
            targets[0].kind,
            AuditTargetKind::SharedResourcePair {
                func_a: 0,
                func_b: 0
            }
        );

        let slice = build_audit_slice(&cir, &mut db, &targets[0]);
        // Original func 0 + cloned func 1 + synthetic entry func 2.
        assert_eq!(slice.funcs.len(), 3);
        assert!(slice.pts.points_to.contains_key(&AliasKey::new(0, 1)));
        assert!(slice.pts.points_to.contains_key(&AliasKey::new(1, 1)));

        let net = compile_cir_to_net(
            &slice,
            &mut db,
            &ModelRegistry::with_builtins(),
            &LowerOptions::default(),
        );
        let fork_outputs = net
            .transitions
            .iter()
            .map(|t| {
                net.arcs
                    .iter()
                    .filter(|a| {
                        a.trans == t.id
                            && matches!(a.kind, NetArcKind::Output(_))
                            && matches!(net.places[a.place.index()].role, PlaceRoleKind::FuncStart(_))
                    })
                    .count()
            })
            .max()
            .unwrap_or(0);
        assert_eq!(fork_outputs, 2);
    }

    #[test]
    fn screen_test_candidates_selects_concurrent_tests_and_skips_pure_tests() {
        let mut db = DiagnosticDb::new();
        let file = db.register_file("src/lib.rs", None);
        let anc = mk_anchor(&mut db, file, 1);

        let pure_test = CirFunc {
            id: 0,
            def_path: db.intern("demo_lib::tests::pure_math"),
            is_coroutine: false,
            is_entry: false,
            is_concurrent_root: false,
            is_public: false,
            receiver_mutability: ReceiverMutability::None,
            receiver_type: None,
            is_drop_impl: false,
            is_test_entry: true,
            locals: vec![],
            projected_guards: vec![],
            coroutine_drops: vec![],
            predicates: vec![],
            blocks: vec![CirBlock {
                id: 0,
                is_cleanup: false,
                ops: vec![],
                term: CirTerminator::Return {
                    is_poll_pending: false,
                    suspend_resume_bb: None,
                    anchor: anc,
                },
                anchor: anc,
            }],
        };

        let mut lock_test = mk_lock_fn(
            1,
            "demo_lib::tests::lock_test",
            false,
            ReceiverMutability::None,
            None,
            AliasKey::new(1, 1),
            AliasKey::new(1, 2),
            AliasKey::new(1, 3),
            AliasKey::new(1, 4),
            &mut db,
            file,
        );
        lock_test.is_test_entry = true;

        let cir = CirProgram {
            crate_name: "demo_lib".into(),
            entry_func: None,
            pts: PointsToIndex::default(),
            embedded_specs: Vec::new(),
            funcs: vec![pure_test, lock_test],
        };

        let (targets, stats) = screen_test_candidates(&cir, &db, 64);
        assert_eq!(stats.targets_selected, 1);
        assert_eq!(targets[0].kind, AuditTargetKind::SingleEntry { func_id: 1 });
    }

    #[test]
    fn screen_library_candidates_excludes_test_entries_from_concurrent_pairs() {
        let mut db = DiagnosticDb::new();
        let file = db.register_file("src/lib.rs", None);

        let mut pts = PointsToIndex::default();
        pts.insert_type_param_group(AliasKey::new(0, 1), 10);
        pts.insert_type_param_group(AliasKey::new(1, 3), 10);
        pts.insert_type_param_group(AliasKey::new(0, 3), 20);
        pts.insert_type_param_group(AliasKey::new(1, 1), 20);

        let mut t0 = mk_lock_fn(
            0,
            "demo_lib::tests::t0",
            true,
            ReceiverMutability::None,
            None,
            AliasKey::new(0, 1),
            AliasKey::new(0, 2),
            AliasKey::new(0, 3),
            AliasKey::new(0, 4),
            &mut db,
            file,
        );
        t0.is_test_entry = true;

        let mut t1 = mk_lock_fn(
            1,
            "demo_lib::tests::t1",
            true,
            ReceiverMutability::None,
            None,
            AliasKey::new(1, 1),
            AliasKey::new(1, 2),
            AliasKey::new(1, 3),
            AliasKey::new(1, 4),
            &mut db,
            file,
        );
        t1.is_test_entry = true;

        let cir = CirProgram {
            crate_name: "demo_lib".into(),
            entry_func: None,
            pts,
            embedded_specs: Vec::new(),
            funcs: vec![t0, t1],
        };

        let (_targets, stats) = screen_library_candidates(&cir, &db, 64);
        assert_eq!(stats.lock_order_pairs, 0);
        assert_eq!(stats.shared_resource_pairs, 0);
    }
}
