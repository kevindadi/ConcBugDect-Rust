use pn_ir::{
    AliasKey, CirDropRelease, CirProgram, CirSelectBranch, CirTerminator, DiagnosticDb,
    ExecUnitKind, NetArcKind, NetBuilder, PlaceId, PlaceRoleKind, PrimitiveLocalTag, ResourceKind,
    SemanticAction,
};

use crate::alias_unifier::resolve_alloc_resources;
use crate::plugin::{
    LowerOptions, LoweringCtx, ParkedWaiterMeta, PendingContendYield, PendingSelectCancel,
    PendingTimerWait, PrimitiveModel, ResourceTable,
};

pub struct TokioAsyncModel;

impl PrimitiveModel for TokioAsyncModel {
    fn name(&self) -> &'static str {
        "tokio_async"
    }

    fn register_resources(
        &self,
        prog: &CirProgram,
        db: &mut DiagnosticDb,
        net: &mut NetBuilder,
        res: &mut ResourceTable,
        opts: &LowerOptions,
    ) {
        // 1. Async Mutex / RwLock guards
        let mut guards = Vec::new();
        let mut seen_guards = rustc_hash::FxHashSet::default();
        let mut notifies = Vec::new();
        let mut seen_notifies = rustc_hash::FxHashSet::default();
        let mut sems = Vec::new();
        let mut seen_sems = rustc_hash::FxHashSet::default();
        let mut permits = Vec::new();

        for func in &prog.funcs {
            for local in func.locals.iter().chain(func.projected_guards.iter()) {
                match &local.tag {
                    Some(PrimitiveLocalTag::LockGuard {
                        kind,
                        receiver,
                        field,
                    }) if kind.is_async() => {
                        let gk = AliasKey::with_field(func.id, local.idx, *field);
                        if !seen_guards.insert(gk) {
                            continue;
                        }
                        let rk = receiver.unwrap_or(gk);
                        guards.push((gk, rk, *kind, local.var_name, local.anchor));
                    }
                    Some(PrimitiveLocalTag::TokioNotify) => {
                        let nk = AliasKey::new(func.id, local.idx);
                        if seen_notifies.insert(nk) {
                            notifies.push((nk, local.var_name, local.anchor));
                        }
                    }
                    Some(PrimitiveLocalTag::Semaphore { initial_permits }) => {
                        let sk = AliasKey::new(func.id, local.idx);
                        if seen_sems.insert(sk) {
                            sems.push((sk, local.var_name, local.anchor, *initial_permits));
                        }
                    }
                    Some(PrimitiveLocalTag::SemaphorePermit {
                        permits: count,
                        receiver,
                        field,
                    }) => {
                        let pk = AliasKey::with_field(func.id, local.idx, *field);
                        let sk = receiver.unwrap_or(pk);
                        permits.push((pk, sk, *count, local.var_name, local.anchor));
                        if seen_sems.insert(sk) {
                            sems.push((sk, local.var_name, local.anchor, None));
                        }
                    }
                    _ => {}
                }
            }
            for blk in &func.blocks {
                match &blk.term {
                    CirTerminator::TokioNotifyWait {
                        notify_key, anchor, ..
                    }
                    | CirTerminator::TokioNotifySignal {
                        notify_key, anchor, ..
                    } => {
                        if seen_notifies.insert(*notify_key) {
                            let var_name = func
                                .locals
                                .get(notify_key.local as usize)
                                .and_then(|l| l.var_name);
                            notifies.push((*notify_key, var_name, *anchor));
                        }
                    }
                    CirTerminator::SemaphoreAcquire {
                        sem_key, anchor, ..
                    } => {
                        if seen_sems.insert(*sem_key) {
                            let var_name = func
                                .locals
                                .get(sem_key.local as usize)
                                .and_then(|l| l.var_name);
                            sems.push((*sem_key, var_name, *anchor, None));
                        }
                    }
                    _ => {}
                }
            }
        }

        if !guards.is_empty() {
            let rks: Vec<AliasKey> = guards.iter().map(|g| g.1).collect();
            let plan = resolve_alloc_resources(&rks, &prog.pts, opts.conservative_unknown_alias);
            if plan.conservative_merges > 0 {
                db.push_warning(pn_ir::ApproximationWarning::UnknownAliasConservative {
                    detail: format!(
                        "TokioLock: {} conservative cross-function unknown alias merge(s)",
                        plan.conservative_merges
                    ),
                });
            }
            for (gi, resolved) in plan.resources.iter().enumerate() {
                let first_idx = resolved.members[0];
                let (_, _, first_kind, first_sym, first_anchor) = guards[first_idx];
                let is_rw = resolved
                    .members
                    .iter()
                    .any(|&i| guards[i].2.is_rwlock());
                let is_summary = resolved.is_summary;
                let (kind, cap, prefix) = if is_rw {
                    (
                        ResourceKind::AsyncRwLock {
                            max_readers: opts.rwlock_capacity,
                        },
                        opts.rwlock_capacity,
                        "TokioRwLock",
                    )
                } else {
                    (
                        ResourceKind::AsyncMutex,
                        if is_summary { 2 } else { 1 },
                        "TokioMutex",
                    )
                };
                let var_sym = resolved
                    .members
                    .iter()
                    .find_map(|&i| guards[i].3)
                    .or(first_sym);
                let name = match var_sym {
                    Some(sym) => format!("{}#{}", db.resolve(sym), gi),
                    None => format!("{prefix}_{gi}"),
                };
                let res_id = db.add_resource(name.clone(), var_sym, kind, first_anchor, cap, cap);
                if is_summary {
                    db.mark_summary_resource(res_id);
                }
                let pool = net.add_place(
                    name.clone(),
                    PlaceRoleKind::ResourcePool(res_id),
                    cap,
                    Some(cap),
                    first_anchor,
                );
                if is_rw {
                    let ww_place = net.add_place(
                        format!("{name}_writer_waiting"),
                        PlaceRoleKind::WriterWaiting(res_id),
                        0,
                        Some(16),
                        first_anchor,
                    );
                    res.rwlock_writer_waiting.insert(res_id, ww_place);
                }
                let rep_kind = if is_rw && !first_kind.is_rwlock() {
                    resolved
                        .members
                        .iter()
                        .map(|&i| guards[i].2)
                        .find(|k| k.is_rwlock())
                        .unwrap_or(first_kind)
                } else {
                    first_kind
                };
                let mut member_rks = Vec::with_capacity(resolved.members.len());
                for &idx in &resolved.members {
                    let (gk, rk, gkind, _, _) = guards[idx];
                    member_rks.push(rk);
                    if plan.candidate_resources[idx].len() == 1 {
                        res.lock_guard_to_resource
                            .insert(gk, (res_id, pool, gkind));
                    }
                }
                res.lock_receiver_lookup.insert_resource(
                    &resolved.alloc_ids,
                    &member_rks,
                    (res_id, pool, rep_kind),
                    &prog.pts,
                );
            }
        }

        if !notifies.is_empty() {
            let nks: Vec<AliasKey> = notifies.iter().map(|n| n.0).collect();
            let plan = resolve_alloc_resources(&nks, &prog.pts, opts.conservative_unknown_alias);
            if plan.conservative_merges > 0 {
                db.push_warning(pn_ir::ApproximationWarning::UnknownAliasConservative {
                    detail: format!(
                        "TokioNotify: {} conservative cross-function unknown alias merge(s)",
                        plan.conservative_merges
                    ),
                });
            }
            for (ni, resolved) in plan.resources.iter().enumerate() {
                let (_, first_sym, first_anchor) = notifies[resolved.members[0]];
                let var_sym = resolved
                    .members
                    .iter()
                    .find_map(|&i| notifies[i].1)
                    .or(first_sym);
                let name = match var_sym {
                    Some(sym) => format!("Notify({}#{ni})", db.resolve(sym)),
                    None => format!("TokioNotify_{ni}"),
                };
                let res_id = db.add_resource(
                    name.clone(),
                    var_sym,
                    ResourceKind::TokioNotify,
                    first_anchor,
                    0,
                    1,
                );
                let waiters_p = net.add_place(
                    format!("{name}_waiters"),
                    PlaceRoleKind::ResourcePool(res_id),
                    0,
                    Some(16),
                    first_anchor,
                );
                let permit_p = net.add_place(
                    format!("{name}_permit"),
                    PlaceRoleKind::ResourcePool(res_id),
                    0,
                    Some(1),
                    first_anchor,
                );
                let woke_all_p = net.add_place(
                    format!("{name}_woke_all"),
                    PlaceRoleKind::ResourcePool(res_id),
                    0,
                    Some(16),
                    first_anchor,
                );
                let mut member_nks = Vec::with_capacity(resolved.members.len());
                for &idx in &resolved.members {
                    let nk = notifies[idx].0;
                    member_nks.push(nk);
                    if plan.candidate_resources[idx].len() == 1 {
                        res.notify_to_resource
                            .insert(nk, (res_id, waiters_p, permit_p, woke_all_p));
                    }
                }
                res.notify_lookup.insert_resource(
                    &resolved.alloc_ids,
                    &member_nks,
                    (res_id, waiters_p, permit_p, woke_all_p),
                    &prog.pts,
                );
            }
        }

        if !sems.is_empty() {
            let sks: Vec<AliasKey> = sems.iter().map(|s| s.0).collect();
            let plan = resolve_alloc_resources(&sks, &prog.pts, opts.conservative_unknown_alias);
            if plan.conservative_merges > 0 {
                db.push_warning(pn_ir::ApproximationWarning::UnknownAliasConservative {
                    detail: format!(
                        "TokioSemaphore: {} conservative cross-function unknown alias merge(s)",
                        plan.conservative_merges
                    ),
                });
            }
            for (si, resolved) in plan.resources.iter().enumerate() {
                let (_, first_sym, first_anchor, _) = sems[resolved.members[0]];
                let init_permits = resolved
                    .members
                    .iter()
                    .filter_map(|&i| sems[i].3)
                    .max()
                    .unwrap_or(1)
                    .max(1);
                let cap = init_permits.max(16);
                let var_sym = resolved
                    .members
                    .iter()
                    .find_map(|&i| sems[i].1)
                    .or(first_sym);
                let name = format!("TokioSemaphore_{si}");
                let res_id = db.add_resource(
                    name.clone(),
                    var_sym,
                    ResourceKind::Semaphore {
                        permits: init_permits,
                    },
                    first_anchor,
                    init_permits,
                    cap,
                );
                let pool = net.add_place(
                    name,
                    PlaceRoleKind::ResourcePool(res_id),
                    init_permits,
                    Some(cap),
                    first_anchor,
                );
                let mut member_sks = Vec::with_capacity(resolved.members.len());
                for &idx in &resolved.members {
                    let sk = sems[idx].0;
                    member_sks.push(sk);
                    if plan.candidate_resources[idx].len() == 1 {
                        res.semaphore_to_resource.insert(sk, (res_id, pool));
                    }
                }
                res.semaphore_lookup.insert_resource(
                    &resolved.alloc_ids,
                    &member_sks,
                    (res_id, pool),
                    &prog.pts,
                );
            }
            for (pk, sk, count, _, _) in permits {
                if let Some((res_id, pool)) = res.semaphore_to_resource.get(&sk).copied() {
                    res.semaphore_permit_to_resource
                        .insert(pk, (res_id, pool, count));
                } else {
                    let matches = res.semaphore_lookup.find_matches(&sk, &prog.pts);
                    if matches.len() == 1 {
                        let (res_id, pool) = matches[0];
                        res.semaphore_permit_to_resource
                            .insert(pk, (res_id, pool, count));
                    }
                }
            }
        }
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
                anchor,
                ..
            } if kind.is_async() => {
                let candidates: Vec<(pn_ir::ResourceId, PlaceId, pn_ir::LockKind)> =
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
                            if m.2.is_async() && seen_res.insert(m.0) {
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
                        format!("{fn_name}_bb{bb}_async_lock_c{ci}")
                    } else {
                        format!("{fn_name}_bb{bb}_async_lock")
                    };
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
                    if effective_kind.is_rwlock()
                        && let Some(&ww_p) = ctx.res.rwlock_writer_waiting.get(&res_id)
                    {
                        if is_write {
                            ctx.net.add_output(try_t, ww_p, 1);
                            ctx.net.add_input(ww_p, enter_t, 1);
                            if let Some(pw) = ctx.res.parked_waiter_places.get(&(ctx.func.id, bb)) {
                                ctx.net.add_output(try_t, pw.place, 1);
                                ctx.net.add_input(pw.place, enter_t, 1);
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
                        });
                    }
                    ctx.connect_to_target(enter_t, *target);
                }
                true
            }
            CirTerminator::LockRelease {
                guard_key,
                kind,
                target,
                is_cleanup,
                anchor,
            } if kind.is_async() => {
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
                        format!("{fn_name}_bb{bb}_async_unlock"),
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
                        if !resolved_kind.is_async() {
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
                            format!("{fn_name}_bb{bb}_async_unlock_c{ci}"),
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
                let ak = AliasKey::new(ctx.func.id, *local);
                if let Some((res_id, pool_place, kind)) =
                    ctx.res.lock_guard_to_resource.get(&ak).copied()
                {
                    if kind.is_async() {
                        let is_write = kind.is_write_or_exclusive();
                        let weight = if kind.is_rwlock() && is_write {
                            ctx.opts.rwlock_capacity
                        } else {
                            1
                        };
                        let t = ctx.net.add_transition(
                            format!("{fn_name}_bb{bb}_async_drop_unlock"),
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
                        if let Some(hg) = ctx.res.held_guard_places.get(&(ctx.func.id, ak)) {
                            ctx.net.add_input(hg.place, t, 1);
                        }
                        ctx.net.add_output(t, pool_place, weight);
                        ctx.connect_to_target(t, *target);
                        return true;
                    }
                } else if let Some(entries) = ctx.res.multi_guard_held.get(&(ctx.func.id, ak)) {
                    let mut any_async = false;
                    for (ci, &(res_id, pool_place, held_p, kind)) in entries.iter().enumerate() {
                        if !kind.is_async() {
                            continue;
                        }
                        any_async = true;
                        let is_write = kind.is_write_or_exclusive();
                        let weight = if kind.is_rwlock() && is_write {
                            ctx.opts.rwlock_capacity
                        } else {
                            1
                        };
                        let t = ctx.net.add_transition(
                            format!("{fn_name}_bb{bb}_async_drop_unlock_c{ci}"),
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
                    if any_async {
                        return true;
                    }
                }
                if let Some((res_id, pool_place, count)) =
                    ctx.res.semaphore_permit_to_resource.get(&ak).copied()
                {
                    let t = ctx.net.add_transition(
                        format!("{fn_name}_bb{bb}_sem_drop"),
                        Some(ctx.unit),
                        SemanticAction::Release {
                            unit: ctx.unit,
                            res: res_id,
                            is_write: true,
                            is_cleanup: false,
                        },
                        *anchor,
                    );
                    ctx.net.add_input(bb_last, t, 1);
                    if let Some(hg) = ctx.res.held_guard_places.get(&(ctx.func.id, ak)) {
                        ctx.net.add_input(hg.place, t, 1);
                    }
                    ctx.net.add_output(t, pool_place, count);
                    ctx.connect_to_target(t, *target);
                    return true;
                } else if let Some(entries) = ctx.res.multi_permit_held.get(&(ctx.func.id, ak)) {
                    for (ci, &(res_id, pool_place, held_p, count)) in entries.iter().enumerate() {
                        let t = ctx.net.add_transition(
                            format!("{fn_name}_bb{bb}_sem_drop_c{ci}"),
                            Some(ctx.unit),
                            SemanticAction::Release {
                                unit: ctx.unit,
                                res: res_id,
                                is_write: true,
                                is_cleanup: false,
                            },
                            *anchor,
                        );
                        ctx.net.add_input(bb_last, t, 1);
                        ctx.net.add_input(held_p, t, 1);
                        ctx.net.add_output(t, pool_place, count);
                        ctx.connect_to_target(t, *target);
                    }
                    return true;
                }
                false
            }
            CirTerminator::SemaphoreAcquire {
                sem_key,
                permit_key,
                permits,
                target,
                anchor,
            } => {
                let candidates: Vec<(pn_ir::ResourceId, PlaceId)> = if let Some((r, p, _)) =
                    ctx.res.semaphore_permit_to_resource.get(permit_key).copied()
                {
                    vec![(r, p)]
                } else {
                    let mut seen_res = rustc_hash::FxHashSet::default();
                    let mut out = Vec::new();
                    for m in ctx
                        .res
                        .semaphore_lookup
                        .find_matches(sem_key, &ctx.prog.pts)
                    {
                        if seen_res.insert(m.0) {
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
                for (ci, (res_id, pool)) in candidates.into_iter().enumerate() {
                    let label = if multi {
                        format!("{fn_name}_bb{bb}_sem_acq_c{ci}")
                    } else {
                        format!("{fn_name}_bb{bb}_sem_acq")
                    };
                    let enter_action = SemanticAction::AcquireEnter {
                        unit: ctx.unit,
                        res: res_id,
                        is_write: true,
                    };
                    let (_, wait_p, enter_t) = ctx.add_wait_ret_subnet(
                        &label,
                        bb_last,
                        SemanticAction::AcquireTry {
                            unit: ctx.unit,
                            res: res_id,
                            is_write: true,
                        },
                        enter_action.clone(),
                        *anchor,
                        None,
                        Some(res_id),
                    );
                    ctx.net.add_input(pool, enter_t, *permits);
                    let held_guard = ctx
                        .res
                        .held_guard_places
                        .get(&(ctx.func.id, *permit_key))
                        .map(|hg| hg.place)
                        .or_else(|| {
                            ctx.res
                                .multi_permit_held
                                .get(&(ctx.func.id, *permit_key))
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
                            pool_place: pool,
                            weight: *permits,
                            enter_action,
                            held_guard,
                            target_bb_start: target.and_then(|t| ctx.bb_start_of(t)),
                            anchor: *anchor,
                            label,
                            writer_waiting_in: None,
                            writer_waiting_inhibitor: None,
                        });
                    }
                    ctx.connect_to_target(enter_t, *target);
                }
                true
            }
            CirTerminator::SemaphoreRelease {
                permit_key,
                permits,
                target,
                is_cleanup,
                anchor,
            } => {
                if let Some((res_id, pool, _)) =
                    ctx.res.semaphore_permit_to_resource.get(permit_key).copied()
                {
                    let t = ctx.net.add_transition(
                        format!("{fn_name}_bb{bb}_sem_rel"),
                        Some(ctx.unit),
                        SemanticAction::Release {
                            unit: ctx.unit,
                            res: res_id,
                            is_write: true,
                            is_cleanup: *is_cleanup,
                        },
                        *anchor,
                    );
                    ctx.net.add_input(bb_last, t, 1);
                    if let Some(hg) = ctx.res.held_guard_places.get(&(ctx.func.id, *permit_key)) {
                        ctx.net.add_input(hg.place, t, 1);
                    }
                    ctx.net.add_output(t, pool, *permits);
                    ctx.connect_to_target(t, *target);
                    true
                } else if let Some(entries) =
                    ctx.res.multi_permit_held.get(&(ctx.func.id, *permit_key))
                {
                    for (ci, &(res_id, pool, held_p, p_count)) in entries.iter().enumerate() {
                        let t = ctx.net.add_transition(
                            format!("{fn_name}_bb{bb}_sem_rel_c{ci}"),
                            Some(ctx.unit),
                            SemanticAction::Release {
                                unit: ctx.unit,
                                res: res_id,
                                is_write: true,
                                is_cleanup: *is_cleanup,
                            },
                            *anchor,
                        );
                        ctx.net.add_input(bb_last, t, 1);
                        ctx.net.add_input(held_p, t, 1);
                        ctx.net.add_output(t, pool, p_count);
                        ctx.connect_to_target(t, *target);
                    }
                    true
                } else {
                    false
                }
            }
            CirTerminator::TokioNotifyWait {
                notify_key,
                target,
                anchor,
            } => {
                let candidates: Vec<(pn_ir::ResourceId, PlaceId, PlaceId, PlaceId)> =
                    if let Some(entry) = ctx.res.notify_to_resource.get(notify_key).copied() {
                        vec![entry]
                    } else {
                        let mut seen_res = rustc_hash::FxHashSet::default();
                        let mut out = Vec::new();
                        for m in ctx
                            .res
                            .notify_lookup
                            .find_matches(notify_key, &ctx.prog.pts)
                        {
                            if seen_res.insert(m.0) {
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
                for (ci, (res_id, waiters_p, permit_p, woke_all_p)) in
                    candidates.into_iter().enumerate()
                {
                    let suffix = if multi {
                        format!("_c{ci}")
                    } else {
                        String::new()
                    };
                    let (park_t, wait_p, wake_one_t) = ctx.add_wait_ret_subnet(
                        &format!("{fn_name}_bb{bb}_notified{suffix}"),
                        bb_last,
                        SemanticAction::WaitPark {
                            unit: ctx.unit,
                            res: res_id,
                        },
                        SemanticAction::WaitWake {
                            unit: ctx.unit,
                            res: res_id,
                        },
                        *anchor,
                        Some(res_id),
                        None,
                    );
                    ctx.net.add_output(park_t, waiters_p, 1);
                    let pw_place = ctx
                        .res
                        .parked_waiter_places
                        .get(&(ctx.func.id, bb))
                        .map(|pw| pw.place);
                    if let Some(pwp) = pw_place {
                        ctx.net.add_output(park_t, pwp, 1);
                        ctx.net.add_input(pwp, wake_one_t, 1);
                    }
                    ctx.net.add_input(waiters_p, wake_one_t, 1);
                    ctx.net.add_input(permit_p, wake_one_t, 1);
                    ctx.connect_to_target(wake_one_t, *target);

                    // Broadcast wake path via `notify_waiters()` (`BroadcastTo(woke_all_p)`).
                    let wake_all_t = ctx.net.add_transition(
                        format!("{fn_name}_bb{bb}_notified{suffix}_bcast_wake"),
                        Some(ctx.unit),
                        SemanticAction::WaitWake {
                            unit: ctx.unit,
                            res: res_id,
                        },
                        *anchor,
                    );
                    ctx.net.add_input(wait_p, wake_all_t, 1);
                    ctx.net.add_input(woke_all_p, wake_all_t, 1);
                    if let Some(pwp) = pw_place {
                        ctx.net.add_input(pwp, wake_all_t, 1);
                    }
                    ctx.connect_to_target(wake_all_t, *target);
                }
                true
            }
            CirTerminator::TokioNotifySignal {
                notify_key,
                notify_all,
                target,
                anchor,
            } => {
                let candidates: Vec<(pn_ir::ResourceId, PlaceId, PlaceId, PlaceId)> =
                    if let Some(entry) = ctx.res.notify_to_resource.get(notify_key).copied() {
                        vec![entry]
                    } else {
                        let mut seen_res = rustc_hash::FxHashSet::default();
                        let mut out = Vec::new();
                        for m in ctx
                            .res
                            .notify_lookup
                            .find_matches(notify_key, &ctx.prog.pts)
                        {
                            if seen_res.insert(m.0) {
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
                for (ci, (res_id, waiters_p, permit_p, woke_all_p)) in
                    candidates.into_iter().enumerate()
                {
                    let suffix = if multi {
                        format!("_c{ci}")
                    } else {
                        String::new()
                    };
                    if *notify_all {
                        // `notify_waiters()` atomically moves all currently parked tokens from
                        // `waiters_p` to `woke_all_p`; if none are parked (`waiters_p == 0`), 0 tokens move.
                        let t_bcast = ctx.net.add_transition(
                            format!("{fn_name}_bb{bb}_notify_waiters{suffix}"),
                            Some(ctx.unit),
                            SemanticAction::Notify {
                                unit: ctx.unit,
                                res: res_id,
                                notify_all: true,
                            },
                            *anchor,
                        );
                        ctx.net.add_input(bb_last, t_bcast, 1);
                        ctx.net
                            .add_arc(waiters_p, t_bcast, NetArcKind::BroadcastTo(woke_all_p));
                        ctx.connect_to_target(t_bcast, *target);
                    } else {
                        // `notify_one()` stores 1 permit in `permit_p` (saturating at 1).
                        let t = ctx.net.add_transition(
                            format!("{fn_name}_bb{bb}_notify_one{suffix}"),
                            Some(ctx.unit),
                            SemanticAction::Notify {
                                unit: ctx.unit,
                                res: res_id,
                                notify_all: false,
                            },
                            *anchor,
                        );
                        ctx.net.add_input(bb_last, t, 1);
                        ctx.net.add_output(t, permit_p, 1);
                        ctx.connect_to_target(t, *target);
                    }
                }
                true
            }
            CirTerminator::AsyncTimerWait {
                duration_ns,
                is_periodic,
                target,
                anchor,
            } => {
                let (wait_t, _, wake_t) = ctx.add_wait_ret_subnet(
                    &format!("{fn_name}_bb{bb}_timer"),
                    bb_last,
                    SemanticAction::TimerWait {
                        unit: ctx.unit,
                        duration_ns: *duration_ns,
                        is_periodic: *is_periodic,
                    },
                    SemanticAction::TimerWake {
                        unit: ctx.unit,
                        duration_ns: *duration_ns,
                        is_periodic: *is_periodic,
                    },
                    *anchor,
                    None,
                    None,
                );
                if ctx.opts.timer_ordering
                    && let Some(epoch_ns) = *duration_ns
                    && let Some(site) = ctx.res.timer_site_places.get(&(ctx.unit, bb, None))
                {
                    let pre_armed = ctx
                        .res
                        .unit_leading_timer
                        .get(&ctx.unit)
                        .is_some_and(|&(lbb, _, _)| lbb == bb);
                    if !pre_armed {
                        ctx.net.add_output(wait_t, site.place, 1);
                    }
                    ctx.pending_timer_waits.push(PendingTimerWait {
                        unit: ctx.unit,
                        epoch_ns,
                        wait_t,
                        wake_t,
                        site_place: site.place,
                    });
                }
                ctx.connect_to_target(wake_t, *target);
                true
            }
            CirTerminator::AsyncTimeout {
                inner_func,
                duration_ns,
                target,
                anchor,
            } => {
                // Race `inner_func` against a synthetic timeout timer so mid-flight
                // cancellation resets `inner_func`, fires `SelectWinCancel` (PN042),
                // and releases held guards deterministically via Pass 4.
                if let Some(fid) = inner_func
                    && let Some(&(c_start, c_end, c_unit)) = ctx.res.func_places.get(fid)
                {
                    let fork_t = ctx.net.add_transition(
                        format!("{fn_name}_bb{bb}_timeout_fork"),
                        Some(ctx.unit),
                        SemanticAction::NoopControl,
                        *anchor,
                    );
                    ctx.net.add_input(bb_last, fork_t, 1);

                    let wait_p = ctx.add_control_place(
                        format!("{fn_name}_bb{bb}_timeout_wait"),
                        *anchor,
                    );
                    ctx.net.add_output(fork_t, wait_p, 1);
                    ctx.net.add_output(fork_t, c_start, 1);
                    if ctx.opts.timer_ordering
                        && let Some(&(_, _, lead_place)) = ctx.res.unit_leading_timer.get(&c_unit)
                    {
                        ctx.net.add_output(fork_t, lead_place, 1);
                    }

                    let timer_start = ctx.add_control_place(
                        format!("{fn_name}_bb{bb}_timeout_timer_start"),
                        *anchor,
                    );
                    let timer_wait = ctx.add_control_place(
                        format!("{fn_name}_bb{bb}_timeout_timer_wait"),
                        *anchor,
                    );
                    let timer_end = ctx.add_control_place(
                        format!("{fn_name}_bb{bb}_timeout_timer_end"),
                        *anchor,
                    );
                    let wait_t = ctx.net.add_transition(
                        format!("{fn_name}_bb{bb}_timeout_timer_wait"),
                        Some(ctx.unit),
                        SemanticAction::TimerWait {
                            unit: ctx.unit,
                            duration_ns: *duration_ns,
                            is_periodic: false,
                        },
                        *anchor,
                    );
                    let wake_t = ctx.net.add_transition(
                        format!("{fn_name}_bb{bb}_timeout_timer_wake"),
                        Some(ctx.unit),
                        SemanticAction::TimerWake {
                            unit: ctx.unit,
                            duration_ns: *duration_ns,
                            is_periodic: false,
                        },
                        *anchor,
                    );
                    ctx.net.add_output(fork_t, timer_start, 1);
                    ctx.net.add_input(timer_start, wait_t, 1);
                    ctx.net.add_output(wait_t, timer_wait, 1);
                    ctx.net.add_input(timer_wait, wake_t, 1);
                    ctx.net.add_output(wake_t, timer_end, 1);

                    let target_bb_start = target.and_then(|t| ctx.bb_start_of(t));

                    // Outcome 1: inner future finishes before timeout elapses.
                    let ok_label = format!("{fn_name}_bb{bb}_timeout_ok");
                    let win_ok_t = ctx.net.add_transition(
                        ok_label.clone(),
                        Some(ctx.unit),
                        SemanticAction::SelectWinCancel {
                            unit: c_unit,
                            cancelled_units: Vec::new(),
                        },
                        *anchor,
                    );
                    ctx.net.add_input(wait_p, win_ok_t, 1);
                    ctx.net.add_input(c_end, win_ok_t, 1);
                    ctx.pending_select_cancels.push(PendingSelectCancel {
                        parent_unit: ctx.unit,
                        win_t: win_ok_t,
                        win_unit: Some(c_unit),
                        cancelled_funcs: Vec::new(),
                        cancelled_extra_units: Vec::new(),
                        cancelled_extra_parked: Vec::new(),
                        cancelled_synthetic_places: vec![timer_start, timer_wait, timer_end],
                        target_bb_start,
                        anchor: *anchor,
                        label: ok_label,
                    });

                    // Outcome 2: timeout elapses mid-flight, cancelling `inner_func`.
                    let err_label = format!("{fn_name}_bb{bb}_timeout_elapsed");
                    let win_err_t = ctx.net.add_transition(
                        err_label.clone(),
                        Some(ctx.unit),
                        SemanticAction::SelectWinCancel {
                            unit: ctx.unit,
                            cancelled_units: vec![c_unit],
                        },
                        *anchor,
                    );
                    ctx.net.add_input(wait_p, win_err_t, 1);
                    ctx.net.add_input(timer_end, win_err_t, 1);
                    ctx.pending_select_cancels.push(PendingSelectCancel {
                        parent_unit: ctx.unit,
                        win_t: win_err_t,
                        win_unit: None,
                        cancelled_funcs: vec![*fid],
                        cancelled_extra_units: Vec::new(),
                        cancelled_extra_parked: Vec::new(),
                        cancelled_synthetic_places: Vec::new(),
                        target_bb_start,
                        anchor: *anchor,
                        label: err_label,
                    });
                    return true;
                }
                let t_err = ctx.net.add_transition(
                    format!("{fn_name}_bb{bb}_timeout_elapsed"),
                    Some(ctx.unit),
                    SemanticAction::NoopControl,
                    *anchor,
                );
                ctx.net.add_input(bb_last, t_err, 1);
                ctx.connect_to_target(t_err, *target);
                true
            }
            CirTerminator::AsyncCombinator {
                is_select,
                branch_funcs,
                branches,
                target,
                anchor,
                ..
            } => {
                let effective_branches: Vec<CirSelectBranch> = if !branches.is_empty() {
                    branches.clone()
                } else {
                    branch_funcs
                        .iter()
                        .copied()
                        .map(CirSelectBranch::Coroutine)
                        .collect()
                };
                if effective_branches.is_empty() {
                    let t = ctx.net.add_transition(
                        format!("{fn_name}_bb{bb}_combinator_opaque"),
                        Some(ctx.unit),
                        SemanticAction::NoopControl,
                        *anchor,
                    );
                    ctx.net.add_input(bb_last, t, 1);
                    ctx.connect_to_target(t, *target);
                    return true;
                }
                let fork_t = ctx.net.add_transition(
                    format!("{fn_name}_bb{bb}_combinator_fork"),
                    Some(ctx.unit),
                    SemanticAction::NoopControl,
                    *anchor,
                );
                ctx.net.add_input(bb_last, fork_t, 1);

                struct BranchWire {
                    end_p: PlaceId,
                    unit: Option<pn_ir::ExecUnitId>,
                    func_id: Option<u32>,
                    synthetic_places: Vec<PlaceId>,
                    extra_parked: Vec<ParkedWaiterMeta>,
                }

                let mut branch_wires: Vec<BranchWire> = Vec::new();
                for (bi, br) in effective_branches.iter().enumerate() {
                    match br {
                        CirSelectBranch::Coroutine(bf) => {
                            if let Some(&(bs, be, bu)) = ctx.res.func_places.get(bf) {
                                ctx.net.add_output(fork_t, bs, 1);
                                if ctx.opts.timer_ordering
                                    && let Some(&(_, _, lead_place)) =
                                        ctx.res.unit_leading_timer.get(&bu)
                                {
                                    ctx.net.add_output(fork_t, lead_place, 1);
                                }
                                branch_wires.push(BranchWire {
                                    end_p: be,
                                    unit: Some(bu),
                                    func_id: Some(*bf),
                                    synthetic_places: Vec::new(),
                                    extra_parked: Vec::new(),
                                });
                            }
                        }
                        CirSelectBranch::Timer { duration_ns } => {
                            let ext_start = ctx.add_control_place(
                                format!("{fn_name}_bb{bb}_branch{bi}_start"),
                                *anchor,
                            );
                            let ext_wait = ctx.add_control_place(
                                format!("{fn_name}_bb{bb}_branch{bi}_timer_wait"),
                                *anchor,
                            );
                            let ext_end = ctx.add_control_place(
                                format!("{fn_name}_bb{bb}_branch{bi}_end"),
                                *anchor,
                            );
                            let wait_t = ctx.net.add_transition(
                                format!("{fn_name}_bb{bb}_branch{bi}_wait"),
                                Some(ctx.unit),
                                SemanticAction::TimerWait {
                                    unit: ctx.unit,
                                    duration_ns: *duration_ns,
                                    is_periodic: false,
                                },
                                *anchor,
                            );
                            let wake_t = ctx.net.add_transition(
                                format!("{fn_name}_bb{bb}_branch{bi}_wake"),
                                Some(ctx.unit),
                                SemanticAction::TimerWake {
                                    unit: ctx.unit,
                                    duration_ns: *duration_ns,
                                    is_periodic: false,
                                },
                                *anchor,
                            );
                            ctx.net.add_output(fork_t, ext_start, 1);
                            ctx.net.add_input(ext_start, wait_t, 1);
                            ctx.net.add_output(wait_t, ext_wait, 1);
                            ctx.net.add_input(ext_wait, wake_t, 1);
                            ctx.net.add_output(wake_t, ext_end, 1);
                            let mut synthetic_places = vec![ext_start, ext_wait, ext_end];
                            if ctx.opts.timer_ordering
                                && let Some(epoch_ns) = *duration_ns
                                && let Some(site) =
                                    ctx.res.timer_site_places.get(&(ctx.unit, bb, Some(bi)))
                            {
                                ctx.net.add_output(fork_t, site.place, 1);
                                synthetic_places.push(site.place);
                                ctx.pending_timer_waits.push(PendingTimerWait {
                                    unit: ctx.unit,
                                    epoch_ns,
                                    wait_t,
                                    wake_t,
                                    site_place: site.place,
                                });
                            }
                            branch_wires.push(BranchWire {
                                end_p: ext_end,
                                unit: None,
                                func_id: None,
                                synthetic_places,
                                extra_parked: Vec::new(),
                            });
                        }
                        CirSelectBranch::BarrierWait { barrier_key, .. } => {
                            let candidates: Vec<(pn_ir::ResourceId, PlaceId, PlaceId, u16)> =
                                if let Some(entry) =
                                    ctx.res.barrier_to_resource.get(barrier_key).copied()
                                {
                                    vec![entry]
                                } else {
                                    let mut seen_res = rustc_hash::FxHashSet::default();
                                    let mut out = Vec::new();
                                    for m in ctx
                                        .res
                                        .barrier_lookup
                                        .find_matches(barrier_key, &ctx.prog.pts)
                                    {
                                        if seen_res.insert(m.0) {
                                            out.push(m);
                                            if out.len() >= 8 {
                                                break;
                                            }
                                        }
                                    }
                                    out
                                };

                            let br_unit = ctx.db.add_exec_unit(
                                ExecUnitKind::AsyncTask,
                                format!("{fn_name}::select_barrier_bb{bb}_b{bi}"),
                                ctx.func.def_path,
                                *anchor,
                            );
                            let br_start = ctx.net.add_place(
                                format!("{fn_name}_bb{bb}_branch{bi}_bar_start"),
                                PlaceRoleKind::Control(br_unit),
                                0,
                                Some(1),
                                *anchor,
                            );
                            let br_end = ctx.net.add_place(
                                format!("{fn_name}_bb{bb}_branch{bi}_bar_end"),
                                PlaceRoleKind::Control(br_unit),
                                0,
                                Some(1),
                                *anchor,
                            );
                            ctx.net.add_output(fork_t, br_start, 1);

                            let mut extra_parked = Vec::new();
                            if candidates.is_empty() {
                                let eff_p = ctx.net.add_place(
                                    format!("{fn_name}_bb{bb}_branch{bi}_bar_eff"),
                                    PlaceRoleKind::UncommittedEffect {
                                        unit: br_unit,
                                        site: bb,
                                        kind: pn_ir::UncommittedEffectKind::SyntacticApiMarker,
                                    },
                                    0,
                                    Some(1),
                                    *anchor,
                                );
                                let br_wait = ctx.net.add_place(
                                    format!("{fn_name}_bb{bb}_branch{bi}_bar_wait"),
                                    PlaceRoleKind::Control(br_unit),
                                    0,
                                    Some(1),
                                    *anchor,
                                );
                                let enter_t = ctx.net.add_transition(
                                    format!("{fn_name}_bb{bb}_branch{bi}_bar_enter"),
                                    Some(br_unit),
                                    SemanticAction::SuspendAwait { unit: br_unit },
                                    *anchor,
                                );
                                let wake_t = ctx.net.add_transition(
                                    format!("{fn_name}_bb{bb}_branch{bi}_bar_wake"),
                                    Some(br_unit),
                                    SemanticAction::ResumeAwait { unit: br_unit },
                                    *anchor,
                                );
                                ctx.net.add_input(br_start, enter_t, 1);
                                ctx.net.add_output(enter_t, br_wait, 1);
                                ctx.net.add_output(enter_t, eff_p, 1);
                                ctx.net.add_input(br_wait, wake_t, 1);
                                ctx.net.add_input(eff_p, wake_t, 1);
                                ctx.net.add_output(wake_t, br_end, 1);
                            } else {
                                let multi = candidates.len() > 1;
                                for (ci, (res_id, arrived_p, released_p, res_parties)) in
                                    candidates.into_iter().enumerate()
                                {
                                    let suffix = if multi {
                                        format!("_c{ci}")
                                    } else {
                                        String::new()
                                    };
                                    let arr_t = ctx.net.add_transition(
                                        format!("{fn_name}_bb{bb}_branch{bi}_bar_arr{suffix}"),
                                        Some(br_unit),
                                        SemanticAction::BarrierArrive {
                                            unit: br_unit,
                                            res: res_id,
                                        },
                                        *anchor,
                                    );
                                    let br_wait = ctx.net.add_place(
                                        format!("{fn_name}_bb{bb}_branch{bi}_bar_wait{suffix}"),
                                        PlaceRoleKind::ParkWait {
                                            unit: br_unit,
                                            res: res_id,
                                        },
                                        0,
                                        Some(1),
                                        *anchor,
                                    );
                                    let eff_p = ctx.net.add_place(
                                        format!("{fn_name}_bb{bb}_branch{bi}_bar_eff{suffix}"),
                                        PlaceRoleKind::UncommittedEffect {
                                            unit: br_unit,
                                            site: bb,
                                            kind: pn_ir::UncommittedEffectKind::ModeledProtocol,
                                        },
                                        0,
                                        Some(1),
                                        *anchor,
                                    );
                                    let pw_p = ctx.net.add_place(
                                        format!("{fn_name}_bb{bb}_branch{bi}_bar_pw{suffix}"),
                                        PlaceRoleKind::ParkedWaiter {
                                            unit: br_unit,
                                            res: res_id,
                                        },
                                        0,
                                        Some(1),
                                        *anchor,
                                    );
                                    let pass_t = ctx.net.add_transition(
                                        format!("{fn_name}_bb{bb}_branch{bi}_bar_pass{suffix}"),
                                        Some(br_unit),
                                        SemanticAction::WaitWake {
                                            unit: br_unit,
                                            res: res_id,
                                        },
                                        *anchor,
                                    );
                                    ctx.net.add_input(br_start, arr_t, 1);
                                    ctx.net.add_arc(released_p, arr_t, NetArcKind::Inhibitor(1));
                                    ctx.net.add_arc(
                                        arrived_p,
                                        arr_t,
                                        NetArcKind::Inhibitor(res_parties),
                                    );
                                    ctx.net.add_output(arr_t, arrived_p, 1);
                                    ctx.net.add_output(arr_t, br_wait, 1);
                                    ctx.net.add_output(arr_t, eff_p, 1);
                                    ctx.net.add_output(arr_t, pw_p, 1);

                                    ctx.net.add_input(br_wait, pass_t, 1);
                                    ctx.net.add_input(released_p, pass_t, 1);
                                    ctx.net.add_input(eff_p, pass_t, 1);
                                    ctx.net.add_input(pw_p, pass_t, 1);
                                    ctx.net.add_output(pass_t, br_end, 1);

                                    extra_parked.push(ParkedWaiterMeta {
                                        func_id: ctx.func.id,
                                        bb,
                                        place: pw_p,
                                        unit: br_unit,
                                        res: res_id,
                                        waiters_pool: arrived_p,
                                        alt_waiters_pool: Some(released_p),
                                    });
                                }
                            }
                            branch_wires.push(BranchWire {
                                end_p: br_end,
                                unit: Some(br_unit),
                                func_id: None,
                                synthetic_places: Vec::new(),
                                extra_parked,
                            });
                        }
                        CirSelectBranch::ExternalReady => {
                            let ext_start = ctx.add_control_place(
                                format!("{fn_name}_bb{bb}_branch{bi}_start"),
                                *anchor,
                            );
                            let ext_end = ctx.add_control_place(
                                format!("{fn_name}_bb{bb}_branch{bi}_end"),
                                *anchor,
                            );
                            let ext_t = ctx.net.add_transition(
                                format!("{fn_name}_bb{bb}_branch{bi}_ready"),
                                Some(ctx.unit),
                                SemanticAction::NoopControl,
                                *anchor,
                            );
                            ctx.net.add_output(fork_t, ext_start, 1);
                            ctx.net.add_input(ext_start, ext_t, 1);
                            ctx.net.add_output(ext_t, ext_end, 1);
                            branch_wires.push(BranchWire {
                                end_p: ext_end,
                                unit: None,
                                func_id: None,
                                synthetic_places: vec![ext_start, ext_end],
                                extra_parked: Vec::new(),
                            });
                        }
                    }
                }
                if branch_wires.is_empty() {
                    ctx.connect_to_target(fork_t, *target);
                    return true;
                }
                let wait_p = ctx.add_control_place(
                    format!("{fn_name}_bb{bb}_combinator_wait"),
                    *anchor,
                );
                ctx.net.add_output(fork_t, wait_p, 1);

                if *is_select {
                    let target_bb_start = target.and_then(|t| ctx.bb_start_of(t));
                    // First branch reaching end wins; sibling branches are reset & deterministically
                    // release any HeldGuard / ParkedWaiter tokens in Pass 4 (`finalize_select_cancellations`).
                    for (i, bw) in branch_wires.iter().enumerate() {
                        let cancelled_units: Vec<_> = branch_wires
                            .iter()
                            .enumerate()
                            .filter(|(j, _)| *j != i)
                            .filter_map(|(_, other)| other.unit)
                            .collect();
                        let cancelled_funcs: Vec<u32> = branch_wires
                            .iter()
                            .enumerate()
                            .filter(|(j, _)| *j != i)
                            .filter_map(|(_, other)| other.func_id)
                            .collect();
                        let cancelled_extra_units: Vec<_> = branch_wires
                            .iter()
                            .enumerate()
                            .filter(|(j, _)| *j != i)
                            .filter(|(_, other)| other.func_id.is_none())
                            .filter_map(|(_, other)| other.unit)
                            .collect();
                        let mut cancelled_extra_parked = Vec::new();
                        let mut cancelled_synthetic_places = Vec::new();
                        for (j, other) in branch_wires.iter().enumerate() {
                            if j != i {
                                cancelled_synthetic_places.extend_from_slice(&other.synthetic_places);
                                cancelled_extra_parked.extend(other.extra_parked.iter().cloned());
                            }
                        }
                        let label = format!("{fn_name}_bb{bb}_select_win{i}");
                        let win_t = ctx.net.add_transition(
                            label.clone(),
                            Some(ctx.unit),
                            SemanticAction::SelectWinCancel {
                                unit: bw.unit.unwrap_or(ctx.unit),
                                cancelled_units,
                            },
                            *anchor,
                        );
                        ctx.net.add_input(wait_p, win_t, 1);
                        ctx.net.add_input(bw.end_p, win_t, 1);
                        ctx.pending_select_cancels.push(PendingSelectCancel {
                            parent_unit: ctx.unit,
                            win_t,
                            win_unit: bw.unit,
                            cancelled_funcs,
                            cancelled_extra_units,
                            cancelled_extra_parked,
                            cancelled_synthetic_places,
                            target_bb_start,
                            anchor: *anchor,
                            label,
                        });
                    }
                } else {
                    // join!: wait for every branch end (normal or clean panic unwind) to finish,
                    // deduplicating identical end places so `join!(f(), f())` does not synthesize Input(2)
                    // on a 1-safe place.
                    let mut done_ends: Vec<PlaceId> = Vec::with_capacity(branch_wires.len());
                    for (bi, bw) in branch_wires.iter().enumerate() {
                        let done_p = ctx.merge_normal_and_unwind_end(
                            &format!("{fn_name}_bb{bb}_join_b{bi}"),
                            bw.end_p,
                            *anchor,
                        );
                        if !done_ends.contains(&done_p) {
                            done_ends.push(done_p);
                        }
                    }
                    let join_t = ctx.net.add_transition(
                        format!("{fn_name}_bb{bb}_join_all"),
                        Some(ctx.unit),
                        SemanticAction::Join {
                            waiter: ctx.unit,
                            target: None,
                        },
                        *anchor,
                    );
                    ctx.net.add_input(wait_p, join_t, 1);
                    for done_p in done_ends {
                        ctx.net.add_input(done_p, join_t, 1);
                    }
                    ctx.connect_to_target(join_t, *target);
                }
                true
            }
            CirTerminator::CoroutineDrop { releases, anchor } => {
                let func_end_opt = ctx.res.func_places.get(&ctx.func.id).map(|&(_, fe, _)| fe);
                if releases.is_empty() {
                    let t = ctx.net.add_transition(
                        format!("{fn_name}_bb{bb}_coro_drop_noop"),
                        Some(ctx.unit),
                        SemanticAction::NoopControl,
                        *anchor,
                    );
                    ctx.net.add_input(bb_last, t, 1);
                    if let Some(func_end) = func_end_opt {
                        ctx.net.add_output(t, func_end, 1);
                    }
                    return true;
                }
                // Chain coroutine-drop releases sequentially so multiple releases never fan out
                // duplicate outputs to 1-safe `func_end`, and guard optional `HeldGuard` inputs
                // with an inhibitor skip transition so unheld guards do not deadlock drop.
                let mut cur_p = bb_last;
                let mut emitted_any = false;
                let total = releases.len();
                for (ri, rel) in releases.iter().enumerate() {
                    let next_p = if ri + 1 == total {
                        func_end_opt
                    } else {
                        Some(ctx.add_control_place(
                            format!("{fn_name}_bb{bb}_coro_drop_step_{ri}"),
                            *anchor,
                        ))
                    };
                    match rel {
                        CirDropRelease::Lock { guard_key, kind } => {
                            if let Some((res_id, pool_place, resolved_kind)) =
                                ctx.res.lock_guard_to_resource.get(guard_key).copied()
                            {
                                emitted_any = true;
                                let eff = if resolved_kind.is_rwlock() {
                                    *kind
                                } else {
                                    resolved_kind
                                };
                                let is_write = eff.is_write_or_exclusive();
                                let weight = if eff.is_rwlock() && is_write {
                                    ctx.opts.rwlock_capacity
                                } else {
                                    1
                                };
                                let rel_t = ctx.net.add_transition(
                                    format!("{fn_name}_bb{bb}_coro_drop_lock_{ri}"),
                                    Some(ctx.unit),
                                    SemanticAction::Release {
                                        unit: ctx.unit,
                                        res: res_id,
                                        is_write,
                                        is_cleanup: true,
                                    },
                                    *anchor,
                                );
                                ctx.net.add_input(cur_p, rel_t, 1);
                                if let Some(hg) =
                                    ctx.res.held_guard_places.get(&(ctx.func.id, *guard_key))
                                {
                                    ctx.net.add_input(hg.place, rel_t, 1);
                                    let skip_t = ctx.net.add_transition(
                                        format!("{fn_name}_bb{bb}_coro_drop_lock_skip_{ri}"),
                                        Some(ctx.unit),
                                        SemanticAction::NoopControl,
                                        *anchor,
                                    );
                                    ctx.net.add_input(cur_p, skip_t, 1);
                                    ctx.net.add_arc(hg.place, skip_t, NetArcKind::Inhibitor(1));
                                    if let Some(np) = next_p {
                                        ctx.net.add_output(skip_t, np, 1);
                                    }
                                }
                                ctx.net.add_output(rel_t, pool_place, weight);
                                if let Some(np) = next_p {
                                    ctx.net.add_output(rel_t, np, 1);
                                    cur_p = np;
                                }
                            } else if let Some(entries) =
                                ctx.res.multi_guard_held.get(&(ctx.func.id, *guard_key))
                            {
                                emitted_any = true;
                                let mut step_p = cur_p;
                                for (ci, &(res_id, pool_place, held_p, resolved_kind)) in
                                    entries.iter().enumerate()
                                {
                                    let step_next = if ci + 1 == entries.len() {
                                        next_p
                                    } else {
                                        Some(ctx.add_control_place(
                                            format!("{fn_name}_bb{bb}_coro_drop_lock_{ri}_c{ci}"),
                                            *anchor,
                                        ))
                                    };
                                    let eff = if resolved_kind.is_rwlock() {
                                        *kind
                                    } else {
                                        resolved_kind
                                    };
                                    let is_write = eff.is_write_or_exclusive();
                                    let weight = if eff.is_rwlock() && is_write {
                                        ctx.opts.rwlock_capacity
                                    } else {
                                        1
                                    };
                                    let rel_t = ctx.net.add_transition(
                                        format!("{fn_name}_bb{bb}_coro_drop_lock_{ri}_c{ci}_rel"),
                                        Some(ctx.unit),
                                        SemanticAction::Release {
                                            unit: ctx.unit,
                                            res: res_id,
                                            is_write,
                                            is_cleanup: true,
                                        },
                                        *anchor,
                                    );
                                    ctx.net.add_input(step_p, rel_t, 1);
                                    ctx.net.add_input(held_p, rel_t, 1);
                                    ctx.net.add_output(rel_t, pool_place, weight);

                                    let skip_t = ctx.net.add_transition(
                                        format!("{fn_name}_bb{bb}_coro_drop_lock_{ri}_c{ci}_skip"),
                                        Some(ctx.unit),
                                        SemanticAction::NoopControl,
                                        *anchor,
                                    );
                                    ctx.net.add_input(step_p, skip_t, 1);
                                    ctx.net.add_arc(held_p, skip_t, NetArcKind::Inhibitor(1));

                                    if let Some(np) = step_next {
                                        ctx.net.add_output(rel_t, np, 1);
                                        ctx.net.add_output(skip_t, np, 1);
                                        step_p = np;
                                    }
                                }
                                if let Some(np) = next_p {
                                    cur_p = np;
                                }
                            } else if let Some(np) = next_p {
                                let noop_t = ctx.net.add_transition(
                                    format!("{fn_name}_bb{bb}_coro_drop_noop_{ri}"),
                                    Some(ctx.unit),
                                    SemanticAction::NoopControl,
                                    *anchor,
                                );
                                ctx.net.add_input(cur_p, noop_t, 1);
                                ctx.net.add_output(noop_t, np, 1);
                                cur_p = np;
                            }
                        }
                        CirDropRelease::Semaphore {
                            permit_key,
                            permits,
                        } => {
                            if let Some((res_id, pool_place, _)) =
                                ctx.res.semaphore_permit_to_resource.get(permit_key).copied()
                            {
                                emitted_any = true;
                                let rel_t = ctx.net.add_transition(
                                    format!("{fn_name}_bb{bb}_coro_drop_sem_{ri}"),
                                    Some(ctx.unit),
                                    SemanticAction::Release {
                                        unit: ctx.unit,
                                        res: res_id,
                                        is_write: true,
                                        is_cleanup: true,
                                    },
                                    *anchor,
                                );
                                ctx.net.add_input(cur_p, rel_t, 1);
                                if let Some(hg) =
                                    ctx.res.held_guard_places.get(&(ctx.func.id, *permit_key))
                                {
                                    ctx.net.add_input(hg.place, rel_t, 1);
                                    let skip_t = ctx.net.add_transition(
                                        format!("{fn_name}_bb{bb}_coro_drop_sem_skip_{ri}"),
                                        Some(ctx.unit),
                                        SemanticAction::NoopControl,
                                        *anchor,
                                    );
                                    ctx.net.add_input(cur_p, skip_t, 1);
                                    ctx.net.add_arc(hg.place, skip_t, NetArcKind::Inhibitor(1));
                                    if let Some(np) = next_p {
                                        ctx.net.add_output(skip_t, np, 1);
                                    }
                                }
                                ctx.net.add_output(rel_t, pool_place, *permits);
                                if let Some(np) = next_p {
                                    ctx.net.add_output(rel_t, np, 1);
                                    cur_p = np;
                                }
                            } else if let Some(entries) =
                                ctx.res.multi_permit_held.get(&(ctx.func.id, *permit_key))
                            {
                                emitted_any = true;
                                let mut step_p = cur_p;
                                for (ci, &(res_id, pool_place, held_p, _)) in
                                    entries.iter().enumerate()
                                {
                                    let step_next = if ci + 1 == entries.len() {
                                        next_p
                                    } else {
                                        Some(ctx.add_control_place(
                                            format!("{fn_name}_bb{bb}_coro_drop_sem_{ri}_c{ci}"),
                                            *anchor,
                                        ))
                                    };
                                    let rel_t = ctx.net.add_transition(
                                        format!("{fn_name}_bb{bb}_coro_drop_sem_{ri}_c{ci}_rel"),
                                        Some(ctx.unit),
                                        SemanticAction::Release {
                                            unit: ctx.unit,
                                            res: res_id,
                                            is_write: true,
                                            is_cleanup: true,
                                        },
                                        *anchor,
                                    );
                                    ctx.net.add_input(step_p, rel_t, 1);
                                    ctx.net.add_input(held_p, rel_t, 1);
                                    ctx.net.add_output(rel_t, pool_place, *permits);

                                    let skip_t = ctx.net.add_transition(
                                        format!("{fn_name}_bb{bb}_coro_drop_sem_{ri}_c{ci}_skip"),
                                        Some(ctx.unit),
                                        SemanticAction::NoopControl,
                                        *anchor,
                                    );
                                    ctx.net.add_input(step_p, skip_t, 1);
                                    ctx.net.add_arc(held_p, skip_t, NetArcKind::Inhibitor(1));

                                    if let Some(np) = step_next {
                                        ctx.net.add_output(rel_t, np, 1);
                                        ctx.net.add_output(skip_t, np, 1);
                                        step_p = np;
                                    }
                                }
                                if let Some(np) = next_p {
                                    cur_p = np;
                                }
                            } else if let Some(np) = next_p {
                                let noop_t = ctx.net.add_transition(
                                    format!("{fn_name}_bb{bb}_coro_drop_sem_noop_{ri}"),
                                    Some(ctx.unit),
                                    SemanticAction::NoopControl,
                                    *anchor,
                                );
                                ctx.net.add_input(cur_p, noop_t, 1);
                                ctx.net.add_output(noop_t, np, 1);
                                cur_p = np;
                            }
                        }
                    }
                }
                if !emitted_any && let Some(func_end) = func_end_opt && cur_p != func_end {
                    let t = ctx.net.add_transition(
                        format!("{fn_name}_bb{bb}_coro_drop_end"),
                        Some(ctx.unit),
                        SemanticAction::NoopControl,
                        *anchor,
                    );
                    ctx.net.add_input(cur_p, t, 1);
                    ctx.net.add_output(t, func_end, 1);
                }
                true
            }
            CirTerminator::CancelUnsafeOp {
                label: _,
                target,
                anchor,
            } => {
                let eff_p = ctx.net.add_place(
                    format!("{fn_name}_bb{bb}_uncommitted"),
                    PlaceRoleKind::UncommittedEffect {
                        unit: ctx.unit,
                        site: bb,
                        kind: pn_ir::UncommittedEffectKind::SyntacticApiMarker,
                    },
                    0,
                    Some(1),
                    *anchor,
                );
                let (enter_t, _, wake_t) = ctx.add_wait_ret_subnet(
                    &format!("{fn_name}_bb{bb}_cancel_unsafe"),
                    bb_last,
                    SemanticAction::SuspendAwait { unit: ctx.unit },
                    SemanticAction::ResumeAwait { unit: ctx.unit },
                    *anchor,
                    None,
                    None,
                );
                ctx.net.add_output(enter_t, eff_p, 1);
                ctx.net.add_input(eff_p, wake_t, 1);
                ctx.connect_to_target(wake_t, *target);
                true
            }
            CirTerminator::BlockingSyscall {
                api_name,
                target,
                anchor,
            } => {
                let t = ctx.net.add_transition(
                    format!("{fn_name}_bb{bb}_blocking"),
                    Some(ctx.unit),
                    SemanticAction::BlockingSyscall {
                        unit: ctx.unit,
                        api_name: *api_name,
                    },
                    *anchor,
                );
                ctx.net.add_input(bb_last, t, 1);
                ctx.connect_to_target(t, *target);
                true
            }
            _ => false,
        }
    }
}
