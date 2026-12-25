use std::collections::{HashMap, HashSet};
use std::fmt;

use serde::{Deserialize, Serialize};

use crate::cir::{CirProgram, CirSelectBranch, CirStmtOp, CirTerminator};
use crate::db::DiagnosticDb;
use crate::net::{CompiledNet, NetArcKind, PlaceRoleKind};

/// Structural contract violation detected on a [`CirProgram`] or [`CompiledNet`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ValidationIssue {
    pub code: String,
    pub message: String,
}

impl ValidationIssue {
    pub fn new(code: impl Into<String>, message: impl Into<String>) -> Self {
        Self {
            code: code.into(),
            message: message.into(),
        }
    }
}

impl fmt::Display for ValidationIssue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[{}] {}", self.code, self.message)
    }
}

/// Validates structural well-formedness invariants of a compiler-independent [`CirProgram`].
///
/// Checks:
/// - `CIR001`: `entry_func` (when `Some`) exists in `prog.funcs`.
/// - `CIR002`: Function IDs are unique.
/// - `CIR003`: Basic-block IDs within each function are unique.
/// - `CIR004`: Every CFG target block ID referenced by a `CirTerminator` exists in the enclosing function.
/// - `CIR005`: Every callee/child `func_id` referenced by a `CirTerminator` exists in `prog.funcs`.
/// - `CIR006`: Every `PredicateAssign` and `Switch::predicate_guard` references a declared predicate with in-bounds variant indices.
pub fn validate_cir(prog: &CirProgram) -> Vec<ValidationIssue> {
    let mut issues = Vec::new();
    let mut func_ids: HashSet<u32> = HashSet::with_capacity(prog.funcs.len());

    for f in &prog.funcs {
        if !func_ids.insert(f.id) {
            issues.push(ValidationIssue::new(
                "CIR002",
                format!("duplicate CirFunc id {}", f.id),
            ));
        }
    }

    if let Some(entry_id) = prog.entry_func
        && !func_ids.contains(&entry_id)
    {
        issues.push(ValidationIssue::new(
            "CIR001",
            format!("entry_func {} does not exist in CirProgram::funcs", entry_id),
        ));
    }

    for f in &prog.funcs {
        let mut block_ids: HashSet<u32> = HashSet::with_capacity(f.blocks.len());
        for blk in &f.blocks {
            if !block_ids.insert(blk.id) {
                issues.push(ValidationIssue::new(
                    "CIR003",
                    format!("func {} has duplicate CirBlock id {}", f.id, blk.id),
                ));
            }
        }

        let pred_variants: HashMap<u32, u8> = f
            .predicates
            .iter()
            .map(|p| (p.id, p.num_variants))
            .collect();

        for blk in &f.blocks {
            for (op_idx, op) in blk.ops.iter().enumerate() {
                if let CirStmtOp::PredicateAssign {
                    pred_id, variant, ..
                } = op
                {
                    match pred_variants.get(pred_id) {
                        None => issues.push(ValidationIssue::new(
                            "CIR006",
                            format!(
                                "func {} bb{} op{} assigns undeclared predicate {}",
                                f.id, blk.id, op_idx, pred_id
                            ),
                        )),
                        Some(&num_v) => {
                            if let Some(v) = variant
                                && *v >= num_v
                            {
                                issues.push(ValidationIssue::new(
                                    "CIR006",
                                    format!(
                                        "func {} bb{} op{} assigns predicate {} variant {} >= num_variants {}",
                                        f.id, blk.id, op_idx, pred_id, v, num_v
                                    ),
                                ));
                            }
                        }
                    }
                }
            }

            if let CirTerminator::Switch {
                targets,
                predicate_guard: Some((pred_id, variants)),
                ..
            } = &blk.term
            {
                match pred_variants.get(pred_id) {
                    None => issues.push(ValidationIssue::new(
                        "CIR006",
                        format!(
                            "func {} bb{} Switch guards on undeclared predicate {}",
                            f.id, blk.id, pred_id
                        ),
                    )),
                    Some(&num_v) => {
                        if variants.len() > targets.len() {
                            issues.push(ValidationIssue::new(
                                "CIR006",
                                format!(
                                    "func {} bb{} Switch predicate_guard len {} exceeds targets len {}",
                                    f.id,
                                    blk.id,
                                    variants.len(),
                                    targets.len()
                                ),
                            ));
                        }
                        for (ti, opt_v) in variants.iter().enumerate() {
                            if let Some(v) = opt_v
                                && *v >= num_v
                            {
                                issues.push(ValidationIssue::new(
                                    "CIR006",
                                    format!(
                                        "func {} bb{} Switch arm {} predicate {} variant {} >= num_variants {}",
                                        f.id, blk.id, ti, pred_id, v, num_v
                                    ),
                                ));
                            }
                        }
                    }
                }
            }

            for target_bb in cir_term_targets(&blk.term) {
                if !block_ids.contains(&target_bb) {
                    issues.push(ValidationIssue::new(
                        "CIR004",
                        format!(
                            "func {} bb{} terminator references missing target block bb{}",
                            f.id, blk.id, target_bb
                        ),
                    ));
                }
            }

            for callee_fid in cir_term_referenced_funcs(&blk.term) {
                if !func_ids.contains(&callee_fid) {
                    issues.push(ValidationIssue::new(
                        "CIR005",
                        format!(
                            "func {} bb{} terminator references missing CirFunc id {}",
                            f.id, blk.id, callee_fid
                        ),
                    ));
                }
            }
        }
    }

    issues
}

fn cir_term_targets(term: &CirTerminator) -> Vec<u32> {
    match term {
        CirTerminator::Goto { target } => vec![*target],
        CirTerminator::Switch { targets, .. } => targets.clone(),
        CirTerminator::Return {
            suspend_resume_bb, ..
        } => suspend_resume_bb.into_iter().copied().collect(),
        CirTerminator::Unwind { cleanup_target, .. } => cleanup_target.into_iter().copied().collect(),
        CirTerminator::Panic { unwind, .. } => unwind.into_iter().copied().collect(),
        CirTerminator::LockAcquire { target, unwind, .. }
        | CirTerminator::Call { target, unwind, .. }
        | CirTerminator::DropGlueCall { target, unwind, .. } => {
            target.into_iter().chain(unwind.iter()).copied().collect()
        }
        CirTerminator::ChannelRecv {
            target, eof_target, ..
        } => target.into_iter().chain(eof_target.iter()).copied().collect(),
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
        CirTerminator::CoroutineDrop { .. } | CirTerminator::Terminal { .. } => Vec::new(),
    }
}

fn cir_term_referenced_funcs(term: &CirTerminator) -> Vec<u32> {
    match term {
        CirTerminator::Call { callee_funcs, .. }
        | CirTerminator::DropGlueCall { callee_funcs, .. } => callee_funcs.clone(),
        CirTerminator::Spawn { callee_func, .. } => callee_func.into_iter().copied().collect(),
        CirTerminator::Join {
            matching_callees, ..
        } => matching_callees.clone(),
        CirTerminator::RayonJoin { callees, .. } => callees.clone(),
        CirTerminator::OnceCall { init_func, .. } => init_func.into_iter().copied().collect(),
        CirTerminator::AsyncTimeout { inner_func, .. } => inner_func.into_iter().copied().collect(),
        CirTerminator::AsyncCombinator {
            branch_funcs,
            branches,
            ..
        } => {
            let mut out = branch_funcs.clone();
            for b in branches {
                if let CirSelectBranch::Coroutine(func_id) = b
                    && !out.contains(func_id)
                {
                    out.push(*func_id);
                }
            }
            out
        }
        _ => Vec::new(),
    }
}

/// Validates structural P/T Petri-net invariants on a [`CompiledNet`].
///
/// Checks:
/// - `NET001`: Dense canonical `PlaceId(idx)` and `TransId(idx)` indices.
/// - `NET002`: `entry_start`, `entry_end`, and `unwind_sink` (when `Some`) are valid place IDs.
/// - `NET003`: Every `NetArc` references valid place/transition (and `BroadcastTo` target) with strictly positive weights.
/// - `NET004`: Every capped place has `cap > 0` and `initial <= cap`.
/// - `NET005`: Every `Input(w)` / `Read(w)` arc on a capped place satisfies `w <= cap`.
/// - `NET006`: Every transition has at least one `Input` or `Read` pre-arc (no unguarded source transition).
/// - `NET007`: When `db` is provided, every `ExecUnitId` and `ResourceId` referenced by places/transitions exists in `db`.
/// - `NET008`: All per-unit control places (`FuncStart`, `FuncEnd`, `Control`, `ContendWait`, `ParkWait`) satisfy the 1-safe MIR-faithful topology invariant (`capacity == Some(1)`).
pub fn validate_net(net: &CompiledNet, db: Option<&DiagnosticDb>) -> Vec<ValidationIssue> {
    let mut issues = Vec::new();
    let n_places = net.places.len();
    let n_trans = net.transitions.len();

    for (idx, p) in net.places.iter().enumerate() {
        if p.id.index() != idx {
            issues.push(ValidationIssue::new(
                "NET001",
                format!(
                    "place '{}' has non-canonical PlaceId({}) at index {}",
                    p.name, p.id.0, idx
                ),
            ));
        }
        if let Some(cap) = p.capacity {
            if cap == 0 {
                issues.push(ValidationIssue::new(
                    "NET004",
                    format!("place '{}' has zero capacity", p.name),
                ));
            } else if p.initial > cap {
                issues.push(ValidationIssue::new(
                    "NET004",
                    format!(
                        "place '{}' has initial marking {} > capacity {}",
                        p.name, p.initial, cap
                    ),
                ));
            }
        }
        if matches!(
            p.role,
            PlaceRoleKind::FuncStart(_)
                | PlaceRoleKind::FuncEnd(_)
                | PlaceRoleKind::Control(_)
                | PlaceRoleKind::ContendWait { .. }
                | PlaceRoleKind::ParkWait { .. }
        ) && p.capacity != Some(1)
        {
            issues.push(ValidationIssue::new(
                "NET008",
                format!(
                    "control place '{}' ({:?}) violates 1-safe MIR topology (capacity={:?})",
                    p.name, p.role, p.capacity
                ),
            ));
        }

        if let Some(db) = db {
            if let Some(u) = p.role.exec_unit()
                && !db.exec_units().is_empty()
                && db.exec_unit(u).is_none()
            {
                issues.push(ValidationIssue::new(
                    "NET007",
                    format!(
                        "place '{}' references unknown ExecUnitId({})",
                        p.name, u.0
                    ),
                ));
            }
            if let Some(r) = p.role.resource_id()
                && !db.resources().is_empty()
                && db.resource(r).is_none()
            {
                issues.push(ValidationIssue::new(
                    "NET007",
                    format!(
                        "place '{}' references unknown ResourceId({})",
                        p.name, r.0
                    ),
                ));
            }
        }
    }

    for (idx, t) in net.transitions.iter().enumerate() {
        if t.id.index() != idx {
            issues.push(ValidationIssue::new(
                "NET001",
                format!(
                    "transition '{}' has non-canonical TransId({}) at index {}",
                    t.name, t.id.0, idx
                ),
            ));
        }
        if let Some(db) = db
            && let Some(u) = t.unit
            && !db.exec_units().is_empty()
            && db.exec_unit(u).is_none()
        {
            issues.push(ValidationIssue::new(
                "NET007",
                format!(
                    "transition '{}' references unknown ExecUnitId({})",
                    t.name, u.0
                ),
            ));
        }
    }

    for (label, opt_p) in [
        ("entry_start", net.entry_start),
        ("entry_end", net.entry_end),
        ("unwind_sink", net.unwind_sink),
    ] {
        if let Some(p) = opt_p
            && p.index() >= n_places
        {
            issues.push(ValidationIssue::new(
                "NET002",
                format!("{label} PlaceId({}) out of bounds ({n_places})", p.0),
            ));
        }
    }

    let mut has_pre_arc = vec![false; n_trans];
    for (ai, arc) in net.arcs.iter().enumerate() {
        if arc.place.index() >= n_places {
            issues.push(ValidationIssue::new(
                "NET003",
                format!("arc #{ai} references out-of-bounds PlaceId({})", arc.place.0),
            ));
            continue;
        }
        if arc.trans.index() >= n_trans {
            issues.push(ValidationIssue::new(
                "NET003",
                format!("arc #{ai} references out-of-bounds TransId({})", arc.trans.0),
            ));
            continue;
        }
        let place = &net.places[arc.place.index()];
        match arc.kind {
            NetArcKind::Input(w) | NetArcKind::Read(w) => {
                has_pre_arc[arc.trans.index()] = true;
                if w == 0 {
                    issues.push(ValidationIssue::new(
                        "NET003",
                        format!(
                            "arc #{ai} ({:?}) on place '{}' has zero weight",
                            arc.kind, place.name
                        ),
                    ));
                }
                if let Some(cap) = place.capacity
                    && w > cap
                {
                    issues.push(ValidationIssue::new(
                        "NET005",
                        format!(
                            "arc #{ai} ({:?}) on place '{}' requires weight {w} > capacity {cap}",
                            arc.kind, place.name
                        ),
                    ));
                }
            }
            NetArcKind::Output(w) => {
                if w == 0 {
                    issues.push(ValidationIssue::new(
                        "NET003",
                        format!("arc #{ai} Output(0) on place '{}' has zero weight", place.name),
                    ));
                }
            }
            NetArcKind::Inhibitor(w) => {
                if w == 0 {
                    issues.push(ValidationIssue::new(
                        "NET003",
                        format!("arc #{ai} Inhibitor(0) on place '{}' has zero weight", place.name),
                    ));
                }
            }
            NetArcKind::Reset => {}
            NetArcKind::BroadcastTo(dst) => {
                if dst.index() >= n_places {
                    issues.push(ValidationIssue::new(
                        "NET003",
                        format!(
                            "arc #{ai} BroadcastTo references out-of-bounds PlaceId({})",
                            dst.0
                        ),
                    ));
                }
            }
        }
    }

    for (ti, &pre) in has_pre_arc.iter().enumerate() {
        if !pre {
            issues.push(ValidationIssue::new(
                "NET006",
                format!(
                    "transition '{}' (TransId({ti})) has no Input or Read pre-arc",
                    net.transitions[ti].name
                ),
            ));
        }
    }

    issues
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cir::{CirBlock, CirFunc, CirPredicateDecl, PointsToIndex};
    use crate::db::{ExecUnitId, ExecUnitKind, ResourceKind, SourceAnchorId};
    use crate::net::{NetBuilder, SemanticAction};

    #[test]
    fn validate_cir_catches_bad_targets_callees_and_predicates() {
        let db = DiagnosticDb::new();
        let f_sym = db.intern("main");
        let bad = CirProgram {
            crate_name: "bad".into(),
            entry_func: Some(99),
            pts: PointsToIndex::default(),
            embedded_specs: Vec::new(),
            funcs: vec![CirFunc {
                id: 0,
                def_path: f_sym,
                is_coroutine: false,
                is_entry: true,
                is_concurrent_root: true,
                locals: Vec::new(),
                projected_guards: Vec::new(),
                coroutine_drops: Vec::new(),
                predicates: vec![CirPredicateDecl {
                    id: 1,
                    num_variants: 2,
                    initial_variant: None,
                    lazy: false,
                }],
                blocks: vec![CirBlock {
                    id: 0,
                    is_cleanup: false,
                    ops: vec![CirStmtOp::PredicateAssign {
                        pred_id: 1,
                        variant: Some(3),
                        anchor: SourceAnchorId::NONE,
                    }],
                    term: CirTerminator::Call {
                        callee_funcs: vec![42],
                        callee_name: f_sym,
                        target: Some(7),
                        unwind: None,
                        anchor: SourceAnchorId::NONE,
                    },
                    anchor: SourceAnchorId::NONE,
                }],
            }],
        };

        let issues = validate_cir(&bad);
        let codes: Vec<&str> = issues.iter().map(|i| i.code.as_str()).collect();
        assert!(codes.contains(&"CIR001"), "missing CIR001: {issues:?}");
        assert!(codes.contains(&"CIR004"), "missing CIR004: {issues:?}");
        assert!(codes.contains(&"CIR005"), "missing CIR005: {issues:?}");
        assert!(codes.contains(&"CIR006"), "missing CIR006: {issues:?}");
    }

    #[test]
    fn validate_net_accepts_valid_net_and_flags_contract_violations() {
        let mut db = DiagnosticDb::new();
        let f_main = db.intern("main");
        let u0 = db.add_exec_unit(
            ExecUnitKind::MainThread,
            "main".into(),
            f_main,
            SourceAnchorId::NONE,
        );
        let r0 = db.add_resource(
            "m".into(),
            None,
            ResourceKind::SyncMutex,
            SourceAnchorId::NONE,
            1,
            1,
        );

        let mut nb = NetBuilder::new();
        let p0 = nb.add_place("start".into(), PlaceRoleKind::FuncStart(u0), 1, Some(1), SourceAnchorId::NONE);
        let p1 = nb.add_place("end".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);
        let pm = nb.add_place("m".into(), PlaceRoleKind::ResourcePool(r0), 1, Some(1), SourceAnchorId::NONE);
        let t = nb.add_transition("step".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        nb.add_input(p0, t, 1);
        nb.add_input(pm, t, 1);
        nb.add_output(t, pm, 1);
        nb.add_output(t, p1, 1);
        nb.entry_start = Some(p0);
        nb.entry_end = Some(p1);
        let good = nb.build();
        assert!(validate_net(&good, Some(&db)).is_empty());

        // Broken net: non-1-safe Control place, input weight > capacity, zero-pre transition, unknown unit
        let mut nb2 = NetBuilder::new();
        let bad_p = nb2.add_place(
            "bad_ctrl".into(),
            PlaceRoleKind::Control(ExecUnitId(9)),
            2,
            Some(2),
            SourceAnchorId::NONE,
        );
        let t_bad = nb2.add_transition("t_bad".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        nb2.add_input(bad_p, t_bad, 3);
        let _t_src = nb2.add_transition("t_src".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        let bad_net = nb2.build();
        let issues = validate_net(&bad_net, Some(&db));
        let codes: Vec<&str> = issues.iter().map(|i| i.code.as_str()).collect();
        assert!(codes.contains(&"NET005"), "missing NET005: {issues:?}");
        assert!(codes.contains(&"NET006"), "missing NET006: {issues:?}");
        assert!(codes.contains(&"NET007"), "missing NET007: {issues:?}");
        assert!(codes.contains(&"NET008"), "missing NET008: {issues:?}");
    }
}
