//! Bottom-up modular summarization of small acyclic helper functions.
//!
//! To prevent concurrent callers of small non-coroutine helpers from spuriously serializing
//! on a single 1-safe `FuncStart(1)` place (while preserving the strict single-subnet MIR
//! topology invariant for non-summarized functions), [`FuncSummaryTable`] classifies eligible
//! helpers into four sound summary tiers:
//! - [`FuncSummary::Pure`]: acyclic side-effect-free control flow; collapses to `NoopControl`.
//! - [`FuncSummary::OpaqueWrapper`]: acyclic helper forwarding only opaque non-concurrency
//!   calls; replays `OpaqueCalleeSkipped` warnings at each call site.
//! - [`FuncSummary::InlineLeaf`]: linear acyclic helper with balanced sync locks, atomics,
//!   or shared-memory accesses; inlined step-by-step at the call site.
//! - [`FuncSummary::InlineGraph`]: small acyclic branching helper with balanced locks,
//!   atomics, or shared-memory accesses; every node in the emitted graph is guaranteed to
//!   reach `Return` (dead `unreachable` arms are pruned via backward reachability, while
//!   `cycle_cut` terminals and effectful dead branches are rejected).
//!
//! Functions that can unwind (`Panic` or unwinding callees), contain cleanup `DropGlueCall`/
//! `LockAcquire` pads, or (when `model_unwind_cleanup` / `--unwind` is enabled) contain any
//! cleanup blocks or `unwind: Some(_)` edges are never summarized.

use std::collections::VecDeque;

use pn_ir::{
    AliasKey, AtomicOpKind, AtomicOrd, CirFunc, CirProgram, CirSelectBranch, CirStmtOp,
    CirTerminator, DiagnosticDb, LockKind, PrimitiveLocalTag, SourceAnchorId, Spur,
};
use rustc_hash::{FxHashMap, FxHashSet};

#[derive(Debug, Clone)]
pub enum SummaryStep {
    LockAcquire {
        kind: LockKind,
        guard_key: AliasKey,
        receiver_key: AliasKey,
        anchor: SourceAnchorId,
    },
    LockRelease {
        kind: LockKind,
        guard_key: AliasKey,
        anchor: SourceAnchorId,
    },
    AtomicAccess {
        atomic_key: AliasKey,
        op: AtomicOpKind,
        ord: AtomicOrd,
        anchor: SourceAnchorId,
    },
    SharedMem {
        events: Vec<(AliasKey, bool, Spur, u32, SourceAnchorId)>,
        anchor: SourceAnchorId,
    },
}

#[derive(Debug, Clone)]
pub enum InlineTerm {
    Goto(u32),
    Switch(Vec<u32>),
    LockAcquire {
        kind: LockKind,
        guard_key: AliasKey,
        receiver_key: AliasKey,
        target: u32,
        anchor: SourceAnchorId,
    },
    LockRelease {
        kind: LockKind,
        guard_key: AliasKey,
        target: u32,
        anchor: SourceAnchorId,
    },
    AtomicAccess {
        atomic_key: AliasKey,
        op: AtomicOpKind,
        ord: AtomicOrd,
        target: u32,
        anchor: SourceAnchorId,
    },
    Return,
    Unreachable,
}

#[derive(Debug, Clone)]
pub struct InlineNode {
    pub id: u32,
    pub shared_events: Vec<(AliasKey, bool, Spur, u32, SourceAnchorId)>,
    pub anchor: SourceAnchorId,
    pub term: InlineTerm,
}

#[derive(Debug, Clone)]
pub enum FuncSummary {
    /// Side-effect-free helper with no concurrency primitives, atomics, shared-memory ops, or blocking.
    Pure,
    /// Side-effect-opaque non-concurrency helper (no locks, atomics, shared-mem, or spawns);
    /// preserves `OpaqueCalleeSkipped` warnings at call sites without serializing via `FuncStart(1)`.
    OpaqueWrapper { opaque_callees: Vec<Spur> },
    /// Single-path acyclic helper with balanced lock acquire/release, atomics, or shared-mem accesses.
    InlineLeaf { steps: Vec<SummaryStep> },
    /// Small acyclic branching helper with balanced locks, atomics, or shared-mem accesses.
    InlineGraph {
        entry: u32,
        nodes: Vec<InlineNode>,
        opaque_callees: Vec<Spur>,
    },
}

const MAX_SUMMARY_BLOCKS: usize = 24;
const MAX_INLINE_STEPS: usize = 16;
const MAX_INLINE_GRAPH_NODES: usize = 32;

pub struct FuncSummaryTable;

impl FuncSummaryTable {
    /// Bottom-up fixed-point classification of eligible non-coroutine helper functions into
    /// `Pure`, `OpaqueWrapper`, `InlineLeaf`, or `InlineGraph` summaries so concurrent call sites
    /// do not share a bottleneck `FuncStart(1)` (assumes `model_unwind_cleanup = false`).
    pub fn compute(prog: &CirProgram, db: &DiagnosticDb) -> FxHashMap<u32, FuncSummary> {
        Self::compute_with_unwind(prog, db, false)
    }

    /// Bottom-up fixed-point helper classification honoring `model_unwind_cleanup` (`--unwind`).
    ///
    /// When `model_unwind_cleanup` is `true`, any function with cleanup blocks or `unwind: Some(_)`
    /// edges is excluded from summarization so its unwind/cleanup CFG is modeled explicitly.
    pub fn compute_with_unwind(
        prog: &CirProgram,
        db: &DiagnosticDb,
        model_unwind_cleanup: bool,
    ) -> FxHashMap<u32, FuncSummary> {
        let non_summarizable = collect_non_summarizable(prog, model_unwind_cleanup);
        let known_funcs: FxHashSet<u32> = prog.funcs.iter().map(|f| f.id).collect();

        let mut summaries: FxHashMap<u32, FuncSummary> = FxHashMap::default();
        loop {
            let mut changed = false;
            for func in &prog.funcs {
                if summaries.contains_key(&func.id)
                    || non_summarizable.contains(&func.id)
                    || func.blocks.len() > MAX_SUMMARY_BLOCKS
                {
                    continue;
                }
                if is_pure_func(func, &summaries, &known_funcs, db) {
                    summaries.insert(func.id, FuncSummary::Pure);
                    changed = true;
                } else if let Some(opaque_callees) =
                    try_opaque_wrapper(func, &summaries, &known_funcs, db)
                {
                    summaries.insert(func.id, FuncSummary::OpaqueWrapper { opaque_callees });
                    changed = true;
                } else if let Some(steps) = try_inline_leaf(func, &summaries, &known_funcs, db) {
                    summaries.insert(func.id, FuncSummary::InlineLeaf { steps });
                    changed = true;
                } else if let Some(summary) =
                    try_inline_graph(func, &summaries, &known_funcs, db)
                {
                    summaries.insert(func.id, summary);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        summaries
    }
}

fn is_lock_acquire_wrapper(name: &str) -> bool {
    (name.contains("::Mutex") || name.contains("::RwLock"))
        && (name.ends_with("::lock") || name.ends_with("::read") || name.ends_with("::write"))
}

fn has_concurrency_local_tag(func: &CirFunc, local: u32) -> bool {
    func.locals.iter().any(|l| {
        l.idx == local
            && matches!(
                l.tag,
                Some(
                    PrimitiveLocalTag::LockGuard { .. }
                        | PrimitiveLocalTag::Semaphore { .. }
                        | PrimitiveLocalTag::SemaphorePermit { .. }
                        | PrimitiveLocalTag::Condvar
                        | PrimitiveLocalTag::TokioNotify
                        | PrimitiveLocalTag::ChannelEndpoint { .. }
                        | PrimitiveLocalTag::Atomic
                        | PrimitiveLocalTag::Barrier { .. }
                        | PrimitiveLocalTag::OnceCell
                        | PrimitiveLocalTag::JoinHandleVec
                )
            )
    })
}

fn is_safe_opaque_callee(name: &str) -> bool {
    if name.is_empty() {
        return false;
    }
    const FORBIDDEN_PREFIXES: &[&str] = &[
        "core::sync::atomic",
        "core::hint::spin_loop",
        "alloc::sync::Mutex",
        "alloc::sync::RwLock",
        "std::sync::",
        "std::thread::",
        "std::io::",
        "std::net::",
        "std::fs::",
        "std::process::",
        "tokio::",
    ];
    if FORBIDDEN_PREFIXES.iter().any(|p| name.starts_with(p)) {
        return false;
    }
    name.starts_with("core::")
        || name.starts_with("alloc::")
        || name.starts_with("std::result::Result")
        || name.starts_with("std::option::Option")
        || name.starts_with("std::ops::Deref")
        || name.starts_with("std::ops::DerefMut")
}

fn collect_non_summarizable(prog: &CirProgram, model_unwind_cleanup: bool) -> FxHashSet<u32> {
    let mut non_sum: FxHashSet<u32> = FxHashSet::default();
    if let Some(entry) = prog.entry_func {
        non_sum.insert(entry);
    }

    let mut select_roots: FxHashSet<u32> = FxHashSet::default();
    let mut call_edges: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
    let mut can_unwind: FxHashSet<u32> = FxHashSet::default();

    for func in &prog.funcs {
        if func.is_coroutine
            || !func.projected_guards.is_empty()
            || !func.coroutine_drops.is_empty()
            || !func.predicates.is_empty()
        {
            non_sum.insert(func.id);
        }

        let cleanup_bb_ids: FxHashSet<u32> = func
            .blocks
            .iter()
            .filter(|b| b.is_cleanup)
            .map(|b| b.id)
            .collect();

        let mut callees = Vec::new();
        for blk in &func.blocks {
            if blk.is_cleanup {
                // Under `--unwind` (`model_unwind_cleanup`), keep any function with cleanup blocks
                // unsummarized. Even without `--unwind`, cleanup blocks with `DropGlueCall` or
                // `LockAcquire` must remain unsummarized (note that unreachable compiler-generated
                // `LockRelease` pads on non-unwinding helpers stay summarizable when `--unwind`
                // is off; reachable cleanup `LockRelease` pads are excluded via `can_unwind` below).
                if model_unwind_cleanup
                    || matches!(
                        blk.term,
                        CirTerminator::DropGlueCall { .. } | CirTerminator::LockAcquire { .. }
                    )
                {
                    non_sum.insert(func.id);
                }
            }

            if model_unwind_cleanup {
                let has_unwind_edge = matches!(
                    blk.term,
                    CirTerminator::Panic { unwind: Some(_), .. }
                        | CirTerminator::LockAcquire { unwind: Some(_), .. }
                        | CirTerminator::Call { unwind: Some(_), .. }
                        | CirTerminator::DropGlueCall { unwind: Some(_), .. }
                        | CirTerminator::Unwind { .. }
                );
                if has_unwind_edge {
                    non_sum.insert(func.id);
                }
            } else if !blk.is_cleanup && !cleanup_bb_ids.is_empty() {
                // If a non-cleanup block directly branches into a cleanup block along a normal
                // CFG edge, keep the function unsummarized so the cleanup path is never dropped.
                let jumps_to_cleanup = match &blk.term {
                    CirTerminator::Goto { target } => cleanup_bb_ids.contains(target),
                    CirTerminator::Switch { targets, .. } => {
                        targets.iter().any(|t| cleanup_bb_ids.contains(t))
                    }
                    CirTerminator::Unwind { .. } => true,
                    CirTerminator::LockAcquire { target, .. }
                    | CirTerminator::LockRelease { target, .. }
                    | CirTerminator::AtomicAccess { target, .. }
                    | CirTerminator::Call { target, .. }
                    | CirTerminator::Drop { target, .. }
                    | CirTerminator::Fallthrough { target, .. } => {
                        target.is_some_and(|t| cleanup_bb_ids.contains(&t))
                    }
                    _ => false,
                };
                if jumps_to_cleanup {
                    non_sum.insert(func.id);
                }
            }

            match &blk.term {
                CirTerminator::Spawn {
                    callee_func: Some(c),
                    ..
                } => {
                    non_sum.insert(*c);
                }
                CirTerminator::RayonJoin { callees: cs, .. } => {
                    for &c in cs {
                        non_sum.insert(c);
                        callees.push(c);
                    }
                }
                CirTerminator::Join {
                    matching_callees, ..
                } => {
                    for &c in matching_callees {
                        non_sum.insert(c);
                    }
                }
                CirTerminator::DropGlueCall { callee_funcs, .. } => {
                    for &cf in callee_funcs {
                        non_sum.insert(cf);
                        callees.push(cf);
                    }
                }
                CirTerminator::AsyncTimeout {
                    inner_func: Some(c),
                    ..
                } => {
                    non_sum.insert(*c);
                    callees.push(*c);
                    select_roots.insert(*c);
                }
                CirTerminator::OnceCall {
                    init_func: Some(c), ..
                } => {
                    non_sum.insert(func.id);
                    non_sum.insert(*c);
                    callees.push(*c);
                }
                CirTerminator::AsyncCombinator {
                    is_select,
                    branch_funcs,
                    branches,
                    ..
                } => {
                    for &c in branch_funcs {
                        non_sum.insert(c);
                        callees.push(c);
                        if *is_select {
                            select_roots.insert(c);
                        }
                    }
                    for br in branches {
                        if let CirSelectBranch::Coroutine(c) = br {
                            non_sum.insert(*c);
                            callees.push(*c);
                            if *is_select {
                                select_roots.insert(*c);
                            }
                        }
                    }
                }
                CirTerminator::Panic { .. } => {
                    non_sum.insert(func.id);
                    can_unwind.insert(func.id);
                }
                CirTerminator::Call { callee_funcs, .. } => {
                    if callee_funcs.len() > 1 {
                        for &c in callee_funcs {
                            non_sum.insert(c);
                        }
                    }
                    callees.extend(callee_funcs.iter().copied());
                }
                _ => {}
            }
        }
        if !callees.is_empty() {
            call_edges.insert(func.id, callees);
        }
    }

    // Transitively propagate unwind capability upward so callers of unwinding callees
    // (including any cleanup `LockRelease` pads reached on unwind) are never summarized.
    loop {
        let mut changed = false;
        for (&caller, cs) in &call_edges {
            if can_unwind.contains(&caller) {
                continue;
            }
            if cs.iter().any(|c| can_unwind.contains(c)) {
                can_unwind.insert(caller);
                non_sum.insert(caller);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    // Any function reachable from a `select!` branch might need cancellation places.
    let mut visited: FxHashSet<u32> = select_roots.clone();
    let mut q: VecDeque<u32> = select_roots.into_iter().collect();
    while let Some(cur) = q.pop_front() {
        non_sum.insert(cur);
        if let Some(nexts) = call_edges.get(&cur) {
            for &nxt in nexts {
                if visited.insert(nxt) {
                    q.push_back(nxt);
                }
            }
        }
    }

    // Exclude directly recursive functions or mutual recursion cycles.
    for func in &prog.funcs {
        let mut seen: FxHashSet<u32> = FxHashSet::default();
        let mut q = VecDeque::new();
        if let Some(nexts) = call_edges.get(&func.id) {
            for &n in nexts {
                if seen.insert(n) {
                    q.push_back(n);
                }
            }
        }
        while let Some(cur) = q.pop_front() {
            if cur == func.id {
                non_sum.insert(func.id);
                break;
            }
            if let Some(nexts) = call_edges.get(&cur) {
                for &n in nexts {
                    if seen.insert(n) {
                        q.push_back(n);
                    }
                }
            }
        }
    }

    non_sum
}

fn is_pure_func(
    func: &CirFunc,
    summaries: &FxHashMap<u32, FuncSummary>,
    known_funcs: &FxHashSet<u32>,
    db: &DiagnosticDb,
) -> bool {
    let block_map: FxHashMap<u32, usize> = func
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.id, i))
        .collect();
    if !block_map.contains_key(&0) {
        return false;
    }

    // Reject functions with any CFG cycle (color 1 = visiting, 2 = done).
    let mut color: FxHashMap<u32, u8> = FxHashMap::default();
    let mut stack: Vec<(u32, bool)> = vec![(0, false)];
    let mut saw_return = false;

    while let Some((bb, exiting)) = stack.pop() {
        if exiting {
            color.insert(bb, 2);
            continue;
        }
        match color.get(&bb).copied().unwrap_or(0) {
            1 => return false,
            2 => continue,
            _ => {}
        }
        let Some(&idx) = block_map.get(&bb) else {
            return false;
        };
        let blk = &func.blocks[idx];
        if blk.is_cleanup {
            continue;
        }
        if !blk.ops.is_empty() {
            return false;
        }
        color.insert(bb, 1);
        stack.push((bb, true));

        let succs: Vec<u32> = match &blk.term {
            CirTerminator::Goto { target } => vec![*target],
            CirTerminator::Switch {
                targets,
                predicate_guard: None,
                ..
            } => targets.clone(),
            CirTerminator::Drop {
                local,
                target: Some(t),
                ..
            } => {
                if has_concurrency_local_tag(func, *local) {
                    return false;
                }
                vec![*t]
            }
            CirTerminator::Fallthrough {
                target: Some(t), ..
            } => vec![*t],
            CirTerminator::Call {
                callee_funcs,
                callee_name,
                target: Some(t),
                ..
            } => {
                let is_pure_callee = callee_funcs.len() == 1
                    && matches!(summaries.get(&callee_funcs[0]), Some(FuncSummary::Pure));
                let is_opaque = callee_funcs.iter().all(|fid| !known_funcs.contains(fid));
                let is_safe_opaque = is_opaque && is_safe_opaque_callee(db.resolve(*callee_name));
                if !is_pure_callee && !is_safe_opaque {
                    return false;
                }
                vec![*t]
            }
            CirTerminator::Return {
                is_poll_pending: false,
                ..
            } => {
                saw_return = true;
                Vec::new()
            }
            _ => return false,
        };

        for s in succs {
            if color.get(&s).copied().unwrap_or(0) == 1 {
                return false;
            }
            if !color.contains_key(&s) {
                stack.push((s, false));
            }
        }
    }

    saw_return
}

fn try_inline_leaf(
    func: &CirFunc,
    summaries: &FxHashMap<u32, FuncSummary>,
    known_funcs: &FxHashSet<u32>,
    db: &DiagnosticDb,
) -> Option<Vec<SummaryStep>> {
    let block_map: FxHashMap<u32, usize> = func
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.id, i))
        .collect();
    let mut cur = 0u32;
    let mut visited: FxHashSet<u32> = FxHashSet::default();
    let mut steps: Vec<SummaryStep> = Vec::new();
    let mut held_guards: FxHashSet<AliasKey> = FxHashSet::default();

    loop {
        if !visited.insert(cur) || visited.len() > MAX_SUMMARY_BLOCKS {
            return None;
        }
        let blk = func.blocks.get(*block_map.get(&cur)?)?;
        if blk.is_cleanup {
            return None;
        }

        let mut shared_events = Vec::new();
        for op in &blk.ops {
            match op {
                CirStmtOp::SharedMemAccess {
                    alias,
                    is_write,
                    ty_name,
                    bb,
                    anchor,
                } => {
                    shared_events.push((*alias, *is_write, *ty_name, *bb, *anchor));
                }
                CirStmtOp::PredicateAssign { .. } => return None,
            }
        }
        if !shared_events.is_empty() {
            steps.push(SummaryStep::SharedMem {
                events: shared_events,
                anchor: blk.anchor,
            });
        }

        match &blk.term {
            CirTerminator::Goto { target }
            | CirTerminator::Fallthrough {
                target: Some(target),
                ..
            } => {
                cur = *target;
            }
            CirTerminator::Drop {
                local,
                target: Some(target),
                ..
            } => {
                if has_concurrency_local_tag(func, *local) {
                    return None;
                }
                cur = *target;
            }
            CirTerminator::LockAcquire {
                kind,
                guard_key,
                receiver_key,
                target: Some(target),
                anchor,
                ..
            } if !kind.is_async() => {
                if !held_guards.insert(*guard_key) {
                    return None;
                }
                steps.push(SummaryStep::LockAcquire {
                    kind: *kind,
                    guard_key: *guard_key,
                    receiver_key: *receiver_key,
                    anchor: *anchor,
                });
                cur = *target;
            }
            CirTerminator::LockRelease {
                guard_key,
                kind,
                target: Some(target),
                is_cleanup: false,
                anchor,
            } if !kind.is_async() => {
                if !held_guards.remove(guard_key) {
                    return None;
                }
                steps.push(SummaryStep::LockRelease {
                    kind: *kind,
                    guard_key: *guard_key,
                    anchor: *anchor,
                });
                cur = *target;
            }
            CirTerminator::AtomicAccess {
                atomic_key,
                op,
                ord,
                target: Some(target),
                anchor,
            } => {
                steps.push(SummaryStep::AtomicAccess {
                    atomic_key: *atomic_key,
                    op: *op,
                    ord: *ord,
                    anchor: *anchor,
                });
                cur = *target;
            }
            CirTerminator::Call {
                callee_funcs,
                callee_name,
                target: Some(target),
                ..
            } => {
                if callee_funcs.len() == 1 && known_funcs.contains(&callee_funcs[0]) {
                    match summaries.get(&callee_funcs[0]) {
                        Some(FuncSummary::Pure) => {}
                        Some(FuncSummary::InlineLeaf { steps: sub }) => {
                            steps.extend(sub.iter().cloned());
                        }
                        Some(FuncSummary::OpaqueWrapper { .. })
                        | Some(FuncSummary::InlineGraph { .. })
                        | None => return None,
                    }
                } else if callee_funcs.iter().all(|fid| !known_funcs.contains(fid)) {
                    let cname = db.resolve(*callee_name);
                    let is_followed_by_lock_acquire = block_map
                        .get(target)
                        .and_then(|&idx| func.blocks.get(idx))
                        .is_some_and(|nxt| {
                            nxt.ops.is_empty()
                                && matches!(
                                    &nxt.term,
                                    CirTerminator::LockAcquire { kind, .. } if !kind.is_async()
                                )
                        });
                    if !is_safe_opaque_callee(cname)
                        && !(is_lock_acquire_wrapper(cname) && is_followed_by_lock_acquire)
                    {
                        return None;
                    }
                } else {
                    return None;
                }
                cur = *target;
            }
            CirTerminator::Return {
                is_poll_pending: false,
                ..
            } => {
                if !held_guards.is_empty() || steps.is_empty() || steps.len() > MAX_INLINE_STEPS {
                    return None;
                }
                return Some(steps);
            }
            _ => return None,
        }
        if steps.len() > MAX_INLINE_STEPS {
            return None;
        }
    }
}

fn should_warn_opaque_callee(name: &str) -> bool {
    !name.is_empty()
        && !name.starts_with("core::")
        && !name.starts_with("alloc::")
        && !name.starts_with("std::")
}

fn is_forbidden_opaque_prefix(name: &str) -> bool {
    const FORBIDDEN_PREFIXES: &[&str] = &[
        "core::sync::atomic",
        "core::hint::spin_loop",
        "std::hint::spin_loop",
        "alloc::sync::Mutex",
        "alloc::sync::RwLock",
        "std::sync::",
        "std::thread::",
        "std::io::",
        "std::net::",
        "std::fs::",
        "std::process::",
        "tokio::",
    ];
    FORBIDDEN_PREFIXES.iter().any(|p| name.starts_with(p))
}

fn push_unique_spur(out: &mut Vec<Spur>, sym: Spur) {
    if !out.contains(&sym) {
        out.push(sym);
    }
}

fn try_opaque_wrapper(
    func: &CirFunc,
    summaries: &FxHashMap<u32, FuncSummary>,
    known_funcs: &FxHashSet<u32>,
    db: &DiagnosticDb,
) -> Option<Vec<Spur>> {
    let block_map: FxHashMap<u32, usize> = func
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.id, i))
        .collect();
    if !block_map.contains_key(&0) {
        return None;
    }

    let mut color: FxHashMap<u32, u8> = FxHashMap::default();
    let mut stack: Vec<(u32, bool)> = vec![(0, false)];
    let mut saw_return = false;
    let mut opaque_callees: Vec<Spur> = Vec::new();

    while let Some((bb, exiting)) = stack.pop() {
        if exiting {
            color.insert(bb, 2);
            continue;
        }
        match color.get(&bb).copied().unwrap_or(0) {
            1 => return None,
            2 => continue,
            _ => {}
        }
        let idx = *block_map.get(&bb)?;
        let blk = &func.blocks[idx];
        if blk.is_cleanup {
            continue;
        }
        if !blk.ops.is_empty() {
            return None;
        }
        color.insert(bb, 1);
        stack.push((bb, true));

        let succs: Vec<u32> = match &blk.term {
            CirTerminator::Goto { target } => vec![*target],
            CirTerminator::Switch {
                targets,
                predicate_guard: None,
                ..
            } => targets.clone(),
            CirTerminator::Drop {
                local,
                target: Some(t),
                ..
            } => {
                if has_concurrency_local_tag(func, *local) {
                    return None;
                }
                vec![*t]
            }
            CirTerminator::Fallthrough {
                target: Some(t), ..
            } => vec![*t],
            CirTerminator::Call {
                callee_funcs,
                callee_name,
                target: Some(t),
                ..
            } => {
                if callee_funcs.len() == 1 && known_funcs.contains(&callee_funcs[0]) {
                    match summaries.get(&callee_funcs[0]) {
                        Some(FuncSummary::Pure) => {}
                        Some(FuncSummary::OpaqueWrapper { opaque_callees: sub }) => {
                            for &sym in sub {
                                push_unique_spur(&mut opaque_callees, sym);
                            }
                        }
                        _ => return None,
                    }
                } else if callee_funcs.iter().all(|fid| !known_funcs.contains(fid)) {
                    let cname = db.resolve(*callee_name);
                    if is_forbidden_opaque_prefix(cname) {
                        return None;
                    }
                    if !callee_funcs.is_empty() || should_warn_opaque_callee(cname) {
                        push_unique_spur(&mut opaque_callees, *callee_name);
                    }
                } else {
                    return None;
                }
                vec![*t]
            }
            CirTerminator::Return {
                is_poll_pending: false,
                ..
            } => {
                saw_return = true;
                Vec::new()
            }
            CirTerminator::Terminal { label, .. } if label == "unreachable" => Vec::new(),
            _ => return None,
        };

        for s in succs {
            if color.get(&s).copied().unwrap_or(0) == 1 {
                return None;
            }
            if !color.contains_key(&s) {
                stack.push((s, false));
            }
        }
    }

    saw_return.then_some(opaque_callees)
}

fn try_inline_graph(
    func: &CirFunc,
    summaries: &FxHashMap<u32, FuncSummary>,
    known_funcs: &FxHashSet<u32>,
    db: &DiagnosticDb,
) -> Option<FuncSummary> {
    let block_map: FxHashMap<u32, usize> = func
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.id, i))
        .collect();
    if !block_map.contains_key(&0) {
        return None;
    }

    // Step 1: Verify reachable non-cleanup CFG is acyclic and compute reverse postorder.
    let mut color: FxHashMap<u32, u8> = FxHashMap::default();
    let mut stack: Vec<(u32, bool)> = vec![(0, false)];
    let mut postorder: Vec<u32> = Vec::new();
    let mut succ_map: FxHashMap<u32, Vec<u32>> = FxHashMap::default();

    while let Some((bb, exiting)) = stack.pop() {
        if exiting {
            color.insert(bb, 2);
            postorder.push(bb);
            continue;
        }
        match color.get(&bb).copied().unwrap_or(0) {
            1 => return None,
            2 => continue,
            _ => {}
        }
        let idx = *block_map.get(&bb)?;
        let blk = &func.blocks[idx];
        if blk.is_cleanup {
            continue;
        }
        for op in &blk.ops {
            if matches!(op, CirStmtOp::PredicateAssign { .. }) {
                return None;
            }
        }
        color.insert(bb, 1);
        stack.push((bb, true));

        let raw_succs: Vec<u32> = match &blk.term {
            CirTerminator::Goto { target } => vec![*target],
            CirTerminator::Switch {
                targets,
                predicate_guard: None,
                ..
            } => targets.clone(),
            CirTerminator::Drop {
                local,
                target: Some(t),
                ..
            } => {
                if has_concurrency_local_tag(func, *local) {
                    return None;
                }
                vec![*t]
            }
            CirTerminator::Fallthrough {
                target: Some(t), ..
            } => vec![*t],
            CirTerminator::LockAcquire {
                kind,
                target: Some(t),
                ..
            } if !kind.is_async() => vec![*t],
            CirTerminator::LockRelease {
                kind,
                target: Some(t),
                is_cleanup: false,
                ..
            } if !kind.is_async() => vec![*t],
            CirTerminator::AtomicAccess {
                target: Some(t), ..
            } => vec![*t],
            CirTerminator::Call {
                target: Some(t), ..
            } => vec![*t],
            CirTerminator::Return {
                is_poll_pending: false,
                ..
            } => Vec::new(),
            // Only genuine MIR `unreachable` blocks may be pruned; `cycle_cut` and other
            // non-unreachable terminals represent truncated control flow and must reject.
            CirTerminator::Terminal { label, .. } if label == "unreachable" => Vec::new(),
            _ => return None,
        };

        let mut non_cleanup_succs = Vec::with_capacity(raw_succs.len());
        for s in raw_succs {
            let s_idx = *block_map.get(&s)?;
            if func.blocks[s_idx].is_cleanup {
                continue;
            }
            non_cleanup_succs.push(s);
            if color.get(&s).copied().unwrap_or(0) == 1 {
                return None;
            }
            if !color.contains_key(&s) {
                stack.push((s, false));
            }
        }
        succ_map.insert(bb, non_cleanup_succs);
    }

    postorder.reverse();
    let rpo = postorder;

    // Step 2: Topological dataflow check (lock balance + effectful op count + inline node emission).
    let mut held_at_entry: FxHashMap<u32, FxHashSet<AliasKey>> = FxHashMap::default();
    held_at_entry.insert(0, FxHashSet::default());

    let mut nodes: Vec<InlineNode> = Vec::with_capacity(rpo.len());
    let mut opaque_callees: Vec<Spur> = Vec::new();
    let mut saw_return = false;
    let mut has_effect = false;
    let mut next_synth_id = func
        .blocks
        .iter()
        .map(|b| b.id)
        .max()
        .unwrap_or(0)
        .saturating_add(1);

    for bb in rpo {
        let mut held = held_at_entry.get(&bb)?.clone();
        let blk = &func.blocks[*block_map.get(&bb)?];
        let succs = succ_map.get(&bb).cloned().unwrap_or_default();

        let shared_events: Vec<(AliasKey, bool, Spur, u32, SourceAnchorId)> = blk
            .ops
            .iter()
            .filter_map(|op| match op {
                CirStmtOp::SharedMemAccess {
                    alias,
                    is_write,
                    ty_name,
                    bb,
                    anchor,
                } => Some((*alias, *is_write, *ty_name, *bb, *anchor)),
                CirStmtOp::PredicateAssign { .. } => None,
            })
            .collect();
        if !shared_events.is_empty() {
            has_effect = true;
        }

        let term = match &blk.term {
            CirTerminator::Goto { target }
            | CirTerminator::Fallthrough {
                target: Some(target),
                ..
            }
            | CirTerminator::Drop {
                target: Some(target),
                ..
            } => {
                if succs.is_empty() {
                    InlineTerm::Unreachable
                } else {
                    InlineTerm::Goto(*target)
                }
            }
            CirTerminator::Switch { .. } => {
                if succs.is_empty() {
                    InlineTerm::Unreachable
                } else if succs.len() == 1 {
                    InlineTerm::Goto(succs[0])
                } else {
                    InlineTerm::Switch(succs.clone())
                }
            }
            CirTerminator::LockAcquire {
                kind,
                guard_key,
                receiver_key,
                target: Some(target),
                anchor,
                ..
            } if !kind.is_async() => {
                if succs.is_empty() || !held.insert(*guard_key) {
                    return None;
                }
                has_effect = true;
                InlineTerm::LockAcquire {
                    kind: *kind,
                    guard_key: *guard_key,
                    receiver_key: *receiver_key,
                    target: *target,
                    anchor: *anchor,
                }
            }
            CirTerminator::LockRelease {
                guard_key,
                kind,
                target: Some(target),
                is_cleanup: false,
                anchor,
            } if !kind.is_async() => {
                if succs.is_empty() || !held.remove(guard_key) {
                    return None;
                }
                has_effect = true;
                InlineTerm::LockRelease {
                    kind: *kind,
                    guard_key: *guard_key,
                    target: *target,
                    anchor: *anchor,
                }
            }
            CirTerminator::AtomicAccess {
                atomic_key,
                op,
                ord,
                target: Some(target),
                anchor,
            } => {
                if succs.is_empty() {
                    return None;
                }
                has_effect = true;
                InlineTerm::AtomicAccess {
                    atomic_key: *atomic_key,
                    op: *op,
                    ord: *ord,
                    target: *target,
                    anchor: *anchor,
                }
            }
            CirTerminator::Call {
                callee_funcs,
                callee_name,
                target: Some(target),
                anchor,
                ..
            } => {
                if callee_funcs.len() == 1 && known_funcs.contains(&callee_funcs[0]) {
                    match summaries.get(&callee_funcs[0]) {
                        Some(FuncSummary::Pure) => {
                            if succs.is_empty() {
                                InlineTerm::Unreachable
                            } else {
                                InlineTerm::Goto(*target)
                            }
                        }
                        Some(FuncSummary::OpaqueWrapper { opaque_callees: sub }) => {
                            for &sym in sub {
                                push_unique_spur(&mut opaque_callees, sym);
                            }
                            if succs.is_empty() {
                                InlineTerm::Unreachable
                            } else {
                                InlineTerm::Goto(*target)
                            }
                        }
                        Some(FuncSummary::InlineLeaf { steps: sub }) => {
                            has_effect = true;
                            if succs.is_empty() {
                                if !held.is_empty() {
                                    return None;
                                }
                                InlineTerm::Unreachable
                            } else if sub.is_empty() {
                                InlineTerm::Goto(*target)
                            } else {
                                // Splice linear steps across synthetic node ids before branching out to `target`.
                                let mut cur_id = bb;
                                let mut cur_shared = shared_events.clone();
                                for (si, step) in sub.iter().enumerate() {
                                    let is_last = si + 1 == sub.len();
                                    let next_id = if is_last {
                                        *target
                                    } else {
                                        let sid = next_synth_id;
                                        next_synth_id = next_synth_id.saturating_add(1);
                                        sid
                                    };
                                    let (step_shared, step_term) = match step {
                                        SummaryStep::SharedMem {
                                            events,
                                            anchor: s_anchor,
                                        } => {
                                            let mut evs = std::mem::take(&mut cur_shared);
                                            evs.extend(events.iter().copied());
                                            nodes.push(InlineNode {
                                                id: cur_id,
                                                shared_events: evs,
                                                anchor: *s_anchor,
                                                term: InlineTerm::Goto(next_id),
                                            });
                                            if !is_last {
                                                cur_id = next_id;
                                            }
                                            continue;
                                        }
                                        SummaryStep::LockAcquire {
                                            kind,
                                            guard_key,
                                            receiver_key,
                                            anchor: s_anchor,
                                        } => {
                                            if !held.insert(*guard_key) {
                                                return None;
                                            }
                                            (
                                                std::mem::take(&mut cur_shared),
                                                InlineTerm::LockAcquire {
                                                    kind: *kind,
                                                    guard_key: *guard_key,
                                                    receiver_key: *receiver_key,
                                                    target: next_id,
                                                    anchor: *s_anchor,
                                                },
                                            )
                                        }
                                        SummaryStep::LockRelease {
                                            kind,
                                            guard_key,
                                            anchor: s_anchor,
                                        } => {
                                            if !held.remove(guard_key) {
                                                return None;
                                            }
                                            (
                                                std::mem::take(&mut cur_shared),
                                                InlineTerm::LockRelease {
                                                    kind: *kind,
                                                    guard_key: *guard_key,
                                                    target: next_id,
                                                    anchor: *s_anchor,
                                                },
                                            )
                                        }
                                        SummaryStep::AtomicAccess {
                                            atomic_key,
                                            op,
                                            ord,
                                            anchor: s_anchor,
                                        } => (
                                            std::mem::take(&mut cur_shared),
                                            InlineTerm::AtomicAccess {
                                                atomic_key: *atomic_key,
                                                op: *op,
                                                ord: *ord,
                                                target: next_id,
                                                anchor: *s_anchor,
                                            },
                                        ),
                                    };
                                    nodes.push(InlineNode {
                                        id: cur_id,
                                        shared_events: step_shared,
                                        anchor: *anchor,
                                        term: step_term,
                                    });
                                    if !is_last {
                                        cur_id = next_id;
                                    }
                                }
                                for s in succs {
                                    if let Some(prev) = held_at_entry.get(&s) {
                                        if prev != &held {
                                            return None;
                                        }
                                    } else {
                                        held_at_entry.insert(s, held.clone());
                                    }
                                }
                                if nodes.len() > MAX_INLINE_GRAPH_NODES {
                                    return None;
                                }
                                continue;
                            }
                        }
                        _ => return None,
                    }
                } else if callee_funcs.iter().all(|fid| !known_funcs.contains(fid)) {
                    let cname = db.resolve(*callee_name);
                    let is_followed_by_lock_acquire = block_map
                        .get(target)
                        .and_then(|&idx| func.blocks.get(idx))
                        .is_some_and(|nxt| {
                            nxt.ops.is_empty()
                                && matches!(
                                    &nxt.term,
                                    CirTerminator::LockAcquire { kind, .. } if !kind.is_async()
                                )
                        });
                    if is_forbidden_opaque_prefix(cname)
                        && !(is_lock_acquire_wrapper(cname) && is_followed_by_lock_acquire)
                    {
                        return None;
                    }
                    if (!callee_funcs.is_empty() || should_warn_opaque_callee(cname))
                        && !is_lock_acquire_wrapper(cname)
                    {
                        push_unique_spur(&mut opaque_callees, *callee_name);
                    }
                    if succs.is_empty() {
                        InlineTerm::Unreachable
                    } else {
                        InlineTerm::Goto(*target)
                    }
                } else {
                    return None;
                }
            }
            CirTerminator::Return {
                is_poll_pending: false,
                ..
            } => {
                if !held.is_empty() {
                    return None;
                }
                saw_return = true;
                InlineTerm::Return
            }
            CirTerminator::Terminal { label, .. } if label == "unreachable" => {
                if !held.is_empty() {
                    return None;
                }
                InlineTerm::Unreachable
            }
            _ => return None,
        };

        for s in succs {
            if let Some(prev) = held_at_entry.get(&s) {
                if prev != &held {
                    return None;
                }
            } else {
                held_at_entry.insert(s, held.clone());
            }
        }

        nodes.push(InlineNode {
            id: bb,
            shared_events,
            anchor: blk.anchor,
            term,
        });
        if nodes.len() > MAX_INLINE_GRAPH_NODES {
            return None;
        }
    }

    if !saw_return || !has_effect || nodes.is_empty() {
        return None;
    }

    // Step 3: Backward reachability-to-Return pruning over the inline DAG.
    // Every retained node must reach `InlineTerm::Return`, dead `Unreachable` arms are
    // stripped from `Switch` terminators, and any non-`Switch` predecessor targeting a dead
    // node (or any dead node carrying side effects) rejects summarization cleanly so
    // `lower_inline_graph` never leaves dangling targets or dead-end `Control` places.
    let mut can_reach_return: FxHashSet<u32> = nodes
        .iter()
        .filter(|n| matches!(n.term, InlineTerm::Return))
        .map(|n| n.id)
        .collect();
    loop {
        let mut changed = false;
        for n in &nodes {
            if can_reach_return.contains(&n.id) {
                continue;
            }
            let reaches = match &n.term {
                InlineTerm::Return => true,
                InlineTerm::Goto(dst)
                | InlineTerm::LockAcquire { target: dst, .. }
                | InlineTerm::LockRelease { target: dst, .. }
                | InlineTerm::AtomicAccess { target: dst, .. } => can_reach_return.contains(dst),
                InlineTerm::Switch(targets) => targets.iter().any(|t| can_reach_return.contains(t)),
                InlineTerm::Unreachable => false,
            };
            if reaches {
                can_reach_return.insert(n.id);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    if !can_reach_return.contains(&0) {
        return None;
    }

    // Reject if any pruned node carried effects (only pure unreachable/control stubs may be pruned).
    for n in &nodes {
        if !can_reach_return.contains(&n.id) {
            let has_node_effect = !n.shared_events.is_empty()
                || matches!(
                    n.term,
                    InlineTerm::LockAcquire { .. }
                        | InlineTerm::LockRelease { .. }
                        | InlineTerm::AtomicAccess { .. }
                );
            if has_node_effect {
                return None;
            }
        }
    }

    let mut pruned_nodes: Vec<InlineNode> = Vec::with_capacity(nodes.len());
    let mut retained_effect = false;
    for mut n in nodes {
        if !can_reach_return.contains(&n.id) {
            continue;
        }
        if let InlineTerm::Switch(ref mut targets) = n.term {
            targets.retain(|t| can_reach_return.contains(t));
            if targets.is_empty() {
                return None;
            }
            if targets.len() == 1 {
                n.term = InlineTerm::Goto(targets[0]);
            }
        }
        if !n.shared_events.is_empty()
            || matches!(
                n.term,
                InlineTerm::LockAcquire { .. }
                    | InlineTerm::LockRelease { .. }
                    | InlineTerm::AtomicAccess { .. }
            )
        {
            retained_effect = true;
        }
        pruned_nodes.push(n);
    }

    (retained_effect && !pruned_nodes.is_empty()).then_some(FuncSummary::InlineGraph {
        entry: 0,
        nodes: pruned_nodes,
        opaque_callees,
    })
}
