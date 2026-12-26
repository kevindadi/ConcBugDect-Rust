//! Modeling plugin for synchronous locks (`std::sync`, `parking_lot`, and `spin` `Mutex`/`RwLock`).
//!
//! # Key Invariants
//! - **Type-sound partitioning**: `Mutex` guards and `RwLock` guards are resolved in separate
//!   [`resolve_alloc_resources`] calls so conservative unknown-alias merging never collapses a
//!   `Mutex` and an `RwLock` into a hybrid resource.
//! - **Write-preferring `RwLock`**: `ResourcePool(C, C)` paired with `WriterWaiting(0, 16)`;
//!   writers consume weight `C` and queue on `WriterWaiting`, while readers carry `Inhibitor(1)`
//!   on `WriterWaiting`.
//! - **Two-step acquisition**: `AcquireTry -> ContendWait -> AcquireEnter` distinguishes lock
//!   contention from lock ownership for deadlock (`PN001`/`PN002`) and starvation (`PN003`).
//! - **Unwind modeling**: When `LowerOptions::model_unwind_cleanup` (`--unwind`) is enabled,
//!   `LockAcquire::unwind` wires an `UnwindPanic` edge from `bb_last` to the cleanup block
//!   before acquiring the pool or incrementing `WriterWaiting`.

use pn_ir::{
    AliasKey, CirProgram, CirTerminator, DiagnosticDb, LockKind, NetArcKind, NetBuilder, PlaceId,
    PlaceRoleKind, PrimitiveLocalTag, ResourceKind, SemanticAction,
};
use rustc_hash::FxHashMap;

use crate::alias_unifier::resolve_alloc_resources;
use crate::plugin::{LowerOptions, LoweringCtx, PendingContendYield, PrimitiveModel, ResourceTable};

pub struct SyncLockModel;

type SyncGuardEntry = (
    AliasKey,
    AliasKey,
    LockKind,
    Option<pn_ir::Spur>,
    pn_ir::SourceAnchorId,
);

/// Resolves and registers a homogeneous partition of sync lock guards (either all `Mutex`
/// or all `RwLock`) so `Mutex` and `RwLock` receivers are never merged across lock kinds.
fn register_sync_lock_partition(
    guards: &[SyncGuardEntry],
    is_rw: bool,
    prog: &CirProgram,
    db: &mut DiagnosticDb,
    net: &mut NetBuilder,
    res: &mut ResourceTable,
    opts: &LowerOptions,
) {
    if guards.is_empty() {
        return;
    }
    let recv_keys: Vec<AliasKey> = guards.iter().map(|g| g.1).collect();
    let plan = resolve_alloc_resources(&recv_keys, &prog.pts, opts.conservative_unknown_alias);
    if plan.conservative_merges > 0 {
        let family = if is_rw { "SyncRwLock" } else { "SyncMutex" };
        db.push_warning(pn_ir::ApproximationWarning::UnknownAliasConservative {
            detail: format!(
                "{family}: {} conservative cross-function unknown alias merge(s)",
                plan.conservative_merges
            ),
        });
    }

    for (res_idx, resolved) in plan.resources.iter().enumerate() {
        let first_idx = resolved.members[0];
        let (_, _, first_kind, first_sym, first_anchor) = guards[first_idx];
        let is_summary = resolved.is_summary;
        let (kind, cap, prefix) = if is_rw {
            (
                ResourceKind::SyncRwLock {
                    max_readers: opts.rwlock_capacity,
                },
                opts.rwlock_capacity,
                "RwLock",
            )
        } else {
            (
                ResourceKind::SyncMutex,
                if is_summary { 2 } else { 1 },
                "Mutex",
            )
        };
        let var_sym = resolved
            .members
            .iter()
            .find_map(|&idx| guards[idx].3)
            .or(first_sym);
        let display_name = match var_sym {
            Some(sym) => format!("{}#{}", db.resolve(sym), res_idx),
            None => format!("{prefix}_{res_idx}"),
        };
        let res_id = db.add_resource(
            display_name.clone(),
            var_sym,
            kind,
            first_anchor,
            cap,
            cap,
        );
        if is_summary {
            db.mark_summary_resource(res_id);
        }
        let pool_place = net.add_place(
            display_name.clone(),
            PlaceRoleKind::ResourcePool(res_id),
            cap,
            Some(cap),
            first_anchor,
        );
        if is_rw {
            let ww_place = net.add_place(
                format!("{display_name}_writer_waiting"),
                PlaceRoleKind::WriterWaiting(res_id),
                0,
                Some(16),
                first_anchor,
            );
            res.rwlock_writer_waiting.insert(res_id, ww_place);
        }
        let mut member_rks: Vec<AliasKey> = Vec::with_capacity(resolved.members.len());
        for &idx in &resolved.members {
            let (gk, rk, gkind, _, _) = guards[idx];
            member_rks.push(rk);
            // Populate single-target `lock_guard_to_resource` only when this guard
            // resolves uniquely; multi-target guards route through `multi_guard_held`.
            if plan.candidate_resources[idx].len() == 1 {
                res.lock_guard_to_resource
                    .insert(gk, (res_id, pool_place, gkind));
            }
        }
        res.lock_receiver_lookup.insert_resolved_resource(
            resolved,
            &member_rks,
            (res_id, pool_place, first_kind),
            &prog.pts,
        );
    }
}

impl PrimitiveModel for SyncLockModel {
    fn name(&self) -> &'static str {
        "sync_locks"
    }

    fn register_resources(
        &self,
        prog: &CirProgram,
        db: &mut DiagnosticDb,
        net: &mut NetBuilder,
        res: &mut ResourceTable,
        opts: &LowerOptions,
    ) {
        let mut mutex_guards: Vec<SyncGuardEntry> = Vec::new();
        let mut rwlock_guards: Vec<SyncGuardEntry> = Vec::new();
        let mut seen = rustc_hash::FxHashSet::default();

        for func in &prog.funcs {
            for local in func.locals.iter().chain(func.projected_guards.iter()) {
                if let Some(PrimitiveLocalTag::LockGuard {
                    kind,
                    receiver,
                    field,
                }) = &local.tag
                {
                    if kind.is_async() {
                        continue;
                    }
                    let guard_key = AliasKey::with_field(func.id, local.idx, *field);
                    if !seen.insert(guard_key) {
                        continue;
                    }
                    let recv_key = receiver.unwrap_or(guard_key);
                    let entry = (guard_key, recv_key, *kind, local.var_name, local.anchor);
                    if kind.is_rwlock() {
                        rwlock_guards.push(entry);
                    } else {
                        mutex_guards.push(entry);
                    }
                }
            }
        }

        register_sync_lock_partition(&mutex_guards, false, prog, db, net, res, opts);
        register_sync_lock_partition(&rwlock_guards, true, prog, db, net, res, opts);
    }

    fn lower_term(
        &self,
        ctx: &mut LoweringCtx<'_>,
        bb: u32,
        bb_last: PlaceId,
        term: &CirTerminator,
    ) -> bool {
        let fn_name = ctx.func_label().to_string();
        match term {
            CirTerminator::LockAcquire {
                kind,
                guard_key,
                receiver_key,
                target,
                unwind,
                anchor,
            } if !kind.is_async() => {
                let candidates: Vec<(pn_ir::ResourceId, PlaceId, LockKind)> =
                    if let Some(entry) = ctx.res.lock_guard_to_resource.get(guard_key).copied() {
                        vec![entry]
                    } else {
                        let mut seen_res = rustc_hash::FxHashSet::default();
                        let mut out = Vec::new();
                        for m in ctx
                            .res
                            .lock_receiver_lookup
                            .find_matches(receiver_key, &ctx.prog.pts)
                        {
                            if !m.2.is_async()
                                && m.2.is_rwlock() == kind.is_rwlock()
                                && seen_res.insert(m.0)
                            {
                                out.push(m);
                                if out.len() >= 8 {
                                    break;
                                }
                            }
                        }
                        out
                    };
                if candidates.is_empty() {
                    return false;
                }
                let multi = candidates.len() > 1;
                for (ci, (res_id, pool_place, resolved_kind)) in candidates.into_iter().enumerate() {
                    let effective_kind = if resolved_kind.is_rwlock() {
                        *kind
                    } else {
                        resolved_kind
                    };
                    let is_write = effective_kind.is_write_or_exclusive();
                    let weight = if effective_kind.is_rwlock() && is_write {
                        ctx.opts.rwlock_capacity
                    } else {
                        1
                    };
                    let label = if multi {
                        format!("{fn_name}_bb{bb}_lock_c{ci}")
                    } else {
                        format!("{fn_name}_bb{bb}_lock")
                    };
                    // Model as two-step ContendWait -> AcquireEnter so starvation/deadlock formulas
                    // can distinguish "contending at lock" from "holding lock".
                    let enter_action = SemanticAction::AcquireEnter {
                        unit: ctx.unit,
                        res: res_id,
                        is_write,
                    };
                    let (try_t, wait_p, enter_t) = ctx.add_wait_ret_subnet(
                        &label,
                        bb_last,
                        SemanticAction::AcquireTry {
                            unit: ctx.unit,
                            res: res_id,
                            is_write,
                        },
                        enter_action.clone(),
                        *anchor,
                        None,
                        Some(res_id),
                    );
                    ctx.net.add_input(pool_place, enter_t, weight);
                    let mut writer_waiting_in = None;
                    let mut writer_waiting_inhibitor = None;
                    let mut parked_waiter_in = None;
                    if effective_kind.is_rwlock()
                        && let Some(&ww_p) = ctx.res.rwlock_writer_waiting.get(&res_id)
                    {
                        if is_write {
                            ctx.net.add_output(try_t, ww_p, 1);
                            ctx.net.add_input(ww_p, enter_t, 1);
                            if let Some(pw) =
                                ctx.res.parked_waiter_places.get(&(ctx.func.id, bb, res_id))
                            {
                                ctx.net.add_output(try_t, pw.place, 1);
                                ctx.net.add_input(pw.place, enter_t, 1);
                                parked_waiter_in = Some(pw.place);
                            }
                            writer_waiting_in = Some(ww_p);
                        } else {
                            ctx.net.add_arc(ww_p, enter_t, NetArcKind::Inhibitor(1));
                            writer_waiting_inhibitor = Some(ww_p);
                        }
                    }
                    let held_guard = ctx
                        .res
                        .held_guard_places
                        .get(&(ctx.func.id, *guard_key))
                        .map(|hg| hg.place)
                        .or_else(|| {
                            ctx.res
                                .multi_guard_held
                                .get(&(ctx.func.id, *guard_key))
                                .and_then(|v| v.iter().find(|e| e.0 == res_id).map(|e| e.2))
                        })
                        .inspect(|&hp| {
                            ctx.net.add_output(enter_t, hp, 1);
                        });
                    if ctx.opts.timer_ordering {
                        ctx.pending_contend_yields.push(PendingContendYield {
                            unit: ctx.unit,
                            res: res_id,
                            wait_p,
                            pool_place,
                            weight,
                            enter_action,
                            held_guard,
                            target_bb_start: target.and_then(|t| ctx.bb_start_of(t)),
                            anchor: *anchor,
                            label,
                            writer_waiting_in,
                            writer_waiting_inhibitor,
                            parked_waiter_in,
                        });
                    }
                    ctx.connect_to_target(enter_t, *target);
                }
                if ctx.opts.model_unwind_cleanup
                    && let Some(udst) = unwind.and_then(|ub| ctx.bb_start_of(ub))
                {
                    let ut = ctx.net.add_transition(
                        format!("{fn_name}_bb{bb}_lock_unwind"),
                        Some(ctx.unit),
                        SemanticAction::UnwindPanic { unit: ctx.unit },
                        *anchor,
                    );
                    ctx.net.add_input(bb_last, ut, 1);
                    ctx.net.add_output(ut, udst, 1);
                }
                true
            }
            CirTerminator::LockRelease {
                guard_key,
                kind,
                target,
                is_cleanup,
                anchor,
            } if !kind.is_async() => {
                if let Some((res_id, pool_place, resolved_kind)) =
                    ctx.res.lock_guard_to_resource.get(guard_key).copied()
                {
                    let effective_kind = if resolved_kind.is_rwlock() {
                        *kind
                    } else {
                        resolved_kind
                    };
                    let is_write = effective_kind.is_write_or_exclusive();
                    let weight = if effective_kind.is_rwlock() && is_write {
                        ctx.opts.rwlock_capacity
                    } else {
                        1
                    };
                    let t = ctx.net.add_transition(
                        format!("{fn_name}_bb{bb}_unlock"),
                        Some(ctx.unit),
                        SemanticAction::Release {
                            unit: ctx.unit,
                            res: res_id,
                            is_write,
                            is_cleanup: *is_cleanup,
                        },
                        *anchor,
                    );
                    ctx.net.add_input(bb_last, t, 1);
                    if let Some(hg) = ctx.res.held_guard_places.get(&(ctx.func.id, *guard_key)) {
                        ctx.net.add_input(hg.place, t, 1);
                    }
                    ctx.net.add_output(t, pool_place, weight);
                    ctx.connect_to_target(t, *target);
                    true
                } else if let Some(entries) =
                    ctx.res.multi_guard_held.get(&(ctx.func.id, *guard_key))
                {
                    for (ci, &(res_id, pool_place, held_p, resolved_kind)) in
                        entries.iter().enumerate()
                    {
                        if resolved_kind.is_async() || resolved_kind.is_rwlock() != kind.is_rwlock()
                        {
                            continue;
                        }
                        let effective_kind = if resolved_kind.is_rwlock() {
                            *kind
                        } else {
                            resolved_kind
                        };
                        let is_write = effective_kind.is_write_or_exclusive();
                        let weight = if effective_kind.is_rwlock() && is_write {
                            ctx.opts.rwlock_capacity
                        } else {
                            1
                        };
                        let t = ctx.net.add_transition(
                            format!("{fn_name}_bb{bb}_unlock_c{ci}"),
                            Some(ctx.unit),
                            SemanticAction::Release {
                                unit: ctx.unit,
                                res: res_id,
                                is_write,
                                is_cleanup: *is_cleanup,
                            },
                            *anchor,
                        );
                        ctx.net.add_input(bb_last, t, 1);
                        ctx.net.add_input(held_p, t, 1);
                        ctx.net.add_output(t, pool_place, weight);
                        ctx.connect_to_target(t, *target);
                    }
                    true
                } else {
                    false
                }
            }
            CirTerminator::Drop {
                local,
                target,
                anchor,
            } => {
                // Check if dropped local is a plain sync guard (single or multi-target may-alias).
                let gk = AliasKey::new(ctx.func.id, *local);
                if let Some((res_id, pool_place, kind)) =
                    ctx.res.lock_guard_to_resource.get(&gk).copied()
                {
                    if kind.is_async() {
                        return false;
                    }
                    let is_write = kind.is_write_or_exclusive();
                    let weight = if kind.is_rwlock() && is_write {
                        ctx.opts.rwlock_capacity
                    } else {
                        1
                    };
                    let t = ctx.net.add_transition(
                        format!("{fn_name}_bb{bb}_drop_unlock"),
                        Some(ctx.unit),
                        SemanticAction::Release {
                            unit: ctx.unit,
                            res: res_id,
                            is_write,
                            is_cleanup: false,
                        },
                        *anchor,
                    );
                    ctx.net.add_input(bb_last, t, 1);
                    if let Some(hg) = ctx.res.held_guard_places.get(&(ctx.func.id, gk)) {
                        ctx.net.add_input(hg.place, t, 1);
                    }
                    ctx.net.add_output(t, pool_place, weight);
                    ctx.connect_to_target(t, *target);
                    true
                } else if let Some(entries) = ctx.res.multi_guard_held.get(&(ctx.func.id, gk)) {
                    let mut any_sync = false;
                    for (ci, &(res_id, pool_place, held_p, kind)) in entries.iter().enumerate() {
                        if kind.is_async() {
                            continue;
                        }
                        any_sync = true;
                        let is_write = kind.is_write_or_exclusive();
                        let weight = if kind.is_rwlock() && is_write {
                            ctx.opts.rwlock_capacity
                        } else {
                            1
                        };
                        let t = ctx.net.add_transition(
                            format!("{fn_name}_bb{bb}_drop_unlock_c{ci}"),
                            Some(ctx.unit),
                            SemanticAction::Release {
                                unit: ctx.unit,
                                res: res_id,
                                is_write,
                                is_cleanup: false,
                            },
                            *anchor,
                        );
                        ctx.net.add_input(bb_last, t, 1);
                        ctx.net.add_input(held_p, t, 1);
                        ctx.net.add_output(t, pool_place, weight);
                        ctx.connect_to_target(t, *target);
                    }
                    any_sync
                } else {
                    false
                }
            }
            _ => false,
        }
    }
}

pub fn collect_guard_lookup_map(res: &ResourceTable) -> FxHashMap<AliasKey, PlaceId> {
    res.lock_guard_to_resource
        .iter()
        .map(|(k, (_, p, _))| (*k, *p))
        .collect()
}
