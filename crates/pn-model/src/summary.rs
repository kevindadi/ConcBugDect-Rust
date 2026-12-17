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
pub enum FuncSummary {
    /// Side-effect-free helper with no concurrency primitives, atomics, shared-memory ops, or blocking.
    Pure,
    /// Single-path acyclic helper with balanced lock acquire/release, atomics, or shared-mem accesses.
    InlineLeaf { steps: Vec<SummaryStep> },
}

const MAX_SUMMARY_BLOCKS: usize = 24;
const MAX_INLINE_STEPS: usize = 16;

pub struct FuncSummaryTable;

impl FuncSummaryTable {
    /// Bottom-up fixed-point classification of eligible non-coroutine helper functions into
    /// `Pure` or `InlineLeaf` summaries so concurrent call sites do not share a bottleneck `FuncStart(1)`.
    pub fn compute(prog: &CirProgram, db: &DiagnosticDb) -> FxHashMap<u32, FuncSummary> {
        let non_summarizable = collect_non_summarizable(prog);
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
                } else if let Some(steps) = try_inline_leaf(func, &summaries, &known_funcs, db) {
                    summaries.insert(func.id, FuncSummary::InlineLeaf { steps });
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

fn collect_non_summarizable(prog: &CirProgram) -> FxHashSet<u32> {
    let mut non_sum: FxHashSet<u32> = FxHashSet::default();
    if let Some(entry) = prog.entry_func {
        non_sum.insert(entry);
    }

    let mut select_roots: FxHashSet<u32> = FxHashSet::default();
    let mut call_edges: FxHashMap<u32, Vec<u32>> = FxHashMap::default();

    for func in &prog.funcs {
        if func.is_coroutine
            || !func.projected_guards.is_empty()
            || !func.coroutine_drops.is_empty()
            || !func.predicates.is_empty()
        {
            non_sum.insert(func.id);
        }

        let mut callees = Vec::new();
        for blk in &func.blocks {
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
                    }
                }
                CirTerminator::Join {
                    matching_callees, ..
                } => {
                    for &c in matching_callees {
                        non_sum.insert(c);
                    }
                }
                CirTerminator::DropGlueCall { callee_func, .. } => {
                    non_sum.insert(*callee_func);
                    callees.push(*callee_func);
                }
                CirTerminator::AsyncTimeout {
                    inner_func: Some(c),
                    ..
                } => {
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
                        None => return None,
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
