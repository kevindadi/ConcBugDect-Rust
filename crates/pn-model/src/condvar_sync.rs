//! Modeling plugin for condition variables (`Condvar`), reusable multi-phase `Barrier`s,
//! and one-time initialization primitives (`Once` / `OnceLock` / `LazyLock`).
//!
//! # Key Modeling Rules
//! - **`Condvar`**: `notify_one` is ephemeral (`waiters_p >= 1` moves 1 token `waiters_p ->
//!   signal_p`; `waiters_p == 0` drops the signal via `Inhibitor(1)`), while `notify_all` uses
//!   `NetArcKind::BroadcastTo(woke_all_p)`. `wait` atomically releases and reacquires the
//!   associated sync mutex/rwlock.
//! - **`Barrier(N)`**: Reusable dual `BarrierPhase` places (`arrived`, `released`) guarded by
//!   `Inhibitor` arcs so phase `k+1` waits for phase `k` releases to drain. Explicit party counts
//!   from `PrimitiveLocalTag::Barrier { parties: Some(n) }` take strict precedence over fallback
//!   counts on `BarrierWait` terminators (preventing `Barrier::new(1)` from being inflated to 2).
//!   Cancellable `BarrierWait` sites wire per-candidate `ParkedWaiter` tokens keyed by `(func, bb, res)`.
//! - **`Once` / `OnceLock`**: `idle(1, 1)` + `done(0, 1)` with a `Read(1)` fast path; re-entrant
//!   calls during `init_func` block because both `idle` and `done` are `0`. If `init_func` unwinds,
//!   `idle` is restored so subsequent callers do not spuriously deadlock (exact for `OnceLock` /
//!   `call_once_force` retry; see inline comment for `Once` poison nuance).

use pn_ir::{
    AliasKey, CirProgram, CirTerminator, DiagnosticDb, NetArcKind, NetBuilder, PlaceId,
    PlaceRoleKind, PrimitiveLocalTag, ResourceKind, SemanticAction,
};
use rustc_hash::{FxHashMap, FxHashSet};

use crate::alias_unifier::resolve_alloc_resources;
use crate::plugin::{LowerOptions, LoweringCtx, PrimitiveModel, ResourceTable};

pub struct CondvarBarrierOnceModel;

impl PrimitiveModel for CondvarBarrierOnceModel {
    fn name(&self) -> &'static str {
        "condvar_barrier_once"
    }

    fn register_resources(
        &self,
        prog: &CirProgram,
        db: &mut DiagnosticDb,
        net: &mut NetBuilder,
        res: &mut ResourceTable,
        opts: &LowerOptions,
    ) {
        let mut condvars = Vec::new();
        // (barrier_key, explicit_local_parties, fallback_wait_parties, var_name, anchor)
        let mut barriers: Vec<(
            AliasKey,
            Option<u16>,
            Option<u16>,
            Option<pn_ir::Spur>,
            pn_ir::SourceAnchorId,
        )> = Vec::new();
        let mut onces = Vec::new();
        let mut seen_cv = FxHashSet::default();
        let mut seen_bar_idx: FxHashMap<AliasKey, usize> = FxHashMap::default();
        let mut seen_once = FxHashSet::default();

        let record_barrier = |barriers: &mut Vec<(
            AliasKey,
            Option<u16>,
            Option<u16>,
            Option<pn_ir::Spur>,
            pn_ir::SourceAnchorId,
        )>,
                              seen_bar_idx: &mut FxHashMap<AliasKey, usize>,
                              bk: AliasKey,
                              explicit_p: Option<u16>,
                              fallback_p: Option<u16>,
                              var_name: Option<pn_ir::Spur>,
                              anchor: pn_ir::SourceAnchorId| {
            if let Some(&idx) = seen_bar_idx.get(&bk) {
                if let Some(ep) = explicit_p {
                    barriers[idx].1 = Some(barriers[idx].1.map_or(ep, |prev| prev.max(ep)));
                }
                if let Some(fp) = fallback_p {
                    barriers[idx].2 = Some(barriers[idx].2.map_or(fp, |prev| prev.max(fp)));
                }
                if barriers[idx].3.is_none() {
                    barriers[idx].3 = var_name;
                }
            } else {
                let idx = barriers.len();
                seen_bar_idx.insert(bk, idx);
                barriers.push((bk, explicit_p, fallback_p, var_name, anchor));
            }
        };

        for func in &prog.funcs {
            for local in &func.locals {
                match &local.tag {
                    Some(PrimitiveLocalTag::Condvar) => {
                        let ck = AliasKey::new(func.id, local.idx);
                        if seen_cv.insert(ck) {
                            condvars.push((ck, local.var_name, local.anchor));
                        }
                    }
                    Some(PrimitiveLocalTag::Barrier { parties }) => {
                        let bk = AliasKey::new(func.id, local.idx);
                        record_barrier(
                            &mut barriers,
                            &mut seen_bar_idx,
                            bk,
                            *parties,
                            None,
                            local.var_name,
                            local.anchor,
                        );
                    }
                    Some(PrimitiveLocalTag::OnceCell) => {
                        let ok = AliasKey::new(func.id, local.idx);
                        if seen_once.insert(ok) {
                            onces.push((ok, local.var_name, local.anchor));
                        }
                    }
                    _ => {}
                }
            }
            for blk in &func.blocks {
                match &blk.term {
                    CirTerminator::CondvarWait {
                        condvar_key,
                        anchor,
                        ..
                    }
                    | CirTerminator::CondvarNotify {
                        condvar_key,
                        anchor,
                        ..
                    } => {
                        if seen_cv.insert(*condvar_key) {
                            let var_name = func
                                .locals
                                .get(condvar_key.local as usize)
                                .and_then(|l| l.var_name);
                            condvars.push((*condvar_key, var_name, *anchor));
                        }
                    }
                    CirTerminator::BarrierWait {
                        barrier_key,
                        parties,
                        anchor,
                        ..
                    } => {
                        let var_name = func
                            .locals
                            .get(barrier_key.local as usize)
                            .and_then(|l| l.var_name);
                        record_barrier(
                            &mut barriers,
                            &mut seen_bar_idx,
                            *barrier_key,
                            None,
                            Some(*parties),
                            var_name,
                            *anchor,
                        );
                    }
                    CirTerminator::OnceCall {
                        once_key, anchor, ..
                    } => {
                        if seen_once.insert(*once_key) {
                            let var_name = func
                                .locals
                                .get(once_key.local as usize)
                                .and_then(|l| l.var_name);
                            onces.push((*once_key, var_name, *anchor));
                        }
                    }
                    CirTerminator::AsyncCombinator {
                        branches, anchor, ..
                    } => {
                        for br in branches {
                            if let pn_ir::CirSelectBranch::BarrierWait {
                                barrier_key,
                                parties,
                            } = br
                            {
                                let var_name = func
                                    .locals
                                    .get(barrier_key.local as usize)
                                    .and_then(|l| l.var_name);
                                record_barrier(
                                    &mut barriers,
                                    &mut seen_bar_idx,
                                    *barrier_key,
                                    None,
                                    Some(*parties),
                                    var_name,
                                    *anchor,
                                );
                            }
                        }
                    }
                    _ => {}
                }
            }
        }

        if !condvars.is_empty() {
            let cks: Vec<AliasKey> = condvars.iter().map(|c| c.0).collect();
            let plan = resolve_alloc_resources(&cks, &prog.pts, opts.conservative_unknown_alias);
            if plan.conservative_merges > 0 {
                db.push_warning(pn_ir::ApproximationWarning::UnknownAliasConservative {
                    detail: format!(
                        "Condvar: {} conservative cross-function unknown alias merge(s)",
                        plan.conservative_merges
                    ),
                });
            }
            for (ci, resolved) in plan.resources.iter().enumerate() {
                let (_, first_sym, first_anchor) = condvars[resolved.members[0]];
                let var_sym = resolved
                    .members
                    .iter()
                    .find_map(|&i| condvars[i].1)
                    .or(first_sym);
                let name = match var_sym {
                    Some(sym) => format!("Condvar({}#{ci})", db.resolve(sym)),
                    None => format!("Condvar_{ci}"),
                };
                let res_id = db.add_resource(
                    name.clone(),
                    var_sym,
                    ResourceKind::Condvar,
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
                let signal_p = net.add_place(
                    format!("{name}_signal"),
                    PlaceRoleKind::ResourcePool(res_id),
                    0,
                    Some(16),
                    first_anchor,
                );
                let woke_all_p = net.add_place(
                    format!("{name}_woke_all"),
                    PlaceRoleKind::ResourcePool(res_id),
                    0,
                    Some(16),
                    first_anchor,
                );
                let mut member_cks = Vec::with_capacity(resolved.members.len());
                for &idx in &resolved.members {
                    let ck = condvars[idx].0;
                    member_cks.push(ck);
                    if plan.candidate_resources[idx].len() == 1 {
                        res.condvar_to_resource
                            .insert(ck, (res_id, waiters_p, signal_p, woke_all_p));
                    }
                }
                res.condvar_lookup.insert_resolved_resource(
                    resolved,
                    &member_cks,
                    (res_id, waiters_p, signal_p, woke_all_p),
                    &prog.pts,
                );
            }
        }

        if !barriers.is_empty() {
            let bks: Vec<AliasKey> = barriers.iter().map(|b| b.0).collect();
            let plan = resolve_alloc_resources(&bks, &prog.pts, opts.conservative_unknown_alias);
            if plan.conservative_merges > 0 {
                db.push_warning(pn_ir::ApproximationWarning::UnknownAliasConservative {
                    detail: format!(
                        "Barrier: {} conservative cross-function unknown alias merge(s)",
                        plan.conservative_merges
                    ),
                });
            }
            for (bi, resolved) in plan.resources.iter().enumerate() {
                let (_, _, _, first_sym, first_anchor) = barriers[resolved.members[0]];
                // Prefer explicit `PrimitiveLocalTag::Barrier { parties: Some(n) }` counts over
                // fallback `BarrierWait::parties` values so e.g. `Barrier::new(1)` in `main` is
                // never overridden to `2` by a worker's fallback `BarrierWait { parties: 2 }`.
                let parties = resolved
                    .members
                    .iter()
                    .filter_map(|&idx| barriers[idx].1)
                    .max()
                    .or_else(|| {
                        resolved
                            .members
                            .iter()
                            .filter_map(|&idx| barriers[idx].2)
                            .max()
                    })
                    .unwrap_or(2)
                    .max(1);
                let name = format!("Barrier_{bi}");
                let res_id = db.add_resource(
                    name.clone(),
                    first_sym,
                    ResourceKind::Barrier { parties },
                    first_anchor,
                    0,
                    parties,
                );
                let arrived_p = net.add_place(
                    format!("{name}_arrived"),
                    PlaceRoleKind::BarrierPhase(res_id),
                    0,
                    Some(parties),
                    first_anchor,
                );
                let released_p = net.add_place(
                    format!("{name}_released"),
                    PlaceRoleKind::BarrierPhase(res_id),
                    0,
                    Some(parties),
                    first_anchor,
                );
                // Reusable multi-phase barrier trip: once all `parties` threads
                // arrive and no previous phase releases remain, atomically convert
                // arrivals into `parties` release permits so the next phase must
                // wait for a fresh round of arrivals.
                let trip_t = net.add_transition(
                    format!("{name}_trip"),
                    None,
                    SemanticAction::NoopControl,
                    first_anchor,
                );
                net.add_input(arrived_p, trip_t, parties);
                net.add_arc(released_p, trip_t, NetArcKind::Inhibitor(1));
                net.add_output(trip_t, released_p, parties);
                let mut member_bks = Vec::with_capacity(resolved.members.len());
                for &idx in &resolved.members {
                    let bk = barriers[idx].0;
                    member_bks.push(bk);
                    if plan.candidate_resources[idx].len() == 1 {
                        res.barrier_to_resource
                            .insert(bk, (res_id, arrived_p, released_p, parties));
                    }
                }
                res.barrier_lookup.insert_resolved_resource(
                    resolved,
                    &member_bks,
                    (res_id, arrived_p, released_p, parties),
                    &prog.pts,
                );
            }
        }

        if !onces.is_empty() {
            let oks: Vec<AliasKey> = onces.iter().map(|o| o.0).collect();
            let plan = resolve_alloc_resources(&oks, &prog.pts, opts.conservative_unknown_alias);
            if plan.conservative_merges > 0 {
                db.push_warning(pn_ir::ApproximationWarning::UnknownAliasConservative {
                    detail: format!(
                        "OnceCell: {} conservative cross-function unknown alias merge(s)",
                        plan.conservative_merges
                    ),
                });
            }
            for (oi, resolved) in plan.resources.iter().enumerate() {
                let (_, first_sym, first_anchor) = onces[resolved.members[0]];
                let name = format!("Once_{oi}");
                let res_id = db.add_resource(
                    name.clone(),
                    first_sym,
                    ResourceKind::OnceCell,
                    first_anchor,
                    1,
                    1,
                );
                let idle_p = net.add_place(
                    format!("{name}_idle"),
                    PlaceRoleKind::ResourcePool(res_id),
                    1,
                    Some(1),
                    first_anchor,
                );
                let done_p = net.add_place(
                    format!("{name}_done"),
                    PlaceRoleKind::ResourcePool(res_id),
                    0,
                    Some(1),
                    first_anchor,
                );
                let mut member_oks = Vec::with_capacity(resolved.members.len());
                for &idx in &resolved.members {
                    let ok = onces[idx].0;
                    member_oks.push(ok);
                    if plan.candidate_resources[idx].len() == 1 {
                        res.once_to_resource.insert(ok, (res_id, idle_p, done_p));
                    }
                }
                res.once_lookup.insert_resolved_resource(
                    resolved,
                    &member_oks,
                    (res_id, idle_p, done_p),
                    &prog.pts,
                );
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
            CirTerminator::CondvarNotify {
                condvar_key,
                notify_all,
                target,
                anchor,
            } => {
                let candidates: Vec<(pn_ir::ResourceId, PlaceId, PlaceId, PlaceId)> =
                    if let Some(entry) = ctx.res.condvar_to_resource.get(condvar_key).copied() {
                        vec![entry]
                    } else {
                        let mut seen_res = rustc_hash::FxHashSet::default();
                        let mut out = Vec::new();
                        for m in ctx
                            .res
                            .condvar_lookup
                            .find_matches(condvar_key, &ctx.prog.pts)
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
                for (ci, (res_id, waiters_p, signal_p, woke_all_p)) in
                    candidates.into_iter().enumerate()
                {
                    let suffix = if multi {
                        format!("_c{ci}")
                    } else {
                        String::new()
                    };
                    if *notify_all {
                        let t = ctx.net.add_transition(
                            format!("{fn_name}_bb{bb}_notify{suffix}"),
                            Some(ctx.unit),
                            SemanticAction::Notify {
                                unit: ctx.unit,
                                res: res_id,
                                notify_all: true,
                            },
                            *anchor,
                        );
                        ctx.net.add_input(bb_last, t, 1);
                        ctx.net
                            .add_arc(waiters_p, t, NetArcKind::BroadcastTo(woke_all_p));
                        ctx.connect_to_target(t, *target);
                    } else {
                        // `Condvar::notify_one` is ephemeral (unlike `tokio::sync::Notify`):
                        // - if at least one waiter is parked (`waiters_p >= 1`), transfer
                        //   one waiter token into `signal_p` so one parked waiter can wake;
                        // - if no waiter is parked (`waiters_p == 0`), the notification is
                        //   lost (no stored permit is left in `signal_p`).
                        let t_hit = ctx.net.add_transition(
                            format!("{fn_name}_bb{bb}_notify_hit{suffix}"),
                            Some(ctx.unit),
                            SemanticAction::Notify {
                                unit: ctx.unit,
                                res: res_id,
                                notify_all: false,
                            },
                            *anchor,
                        );
                        ctx.net.add_input(bb_last, t_hit, 1);
                        ctx.net.add_input(waiters_p, t_hit, 1);
                        ctx.net.add_output(t_hit, signal_p, 1);
                        ctx.connect_to_target(t_hit, *target);

                        let t_miss = ctx.net.add_transition(
                            format!("{fn_name}_bb{bb}_notify_miss{suffix}"),
                            Some(ctx.unit),
                            SemanticAction::Notify {
                                unit: ctx.unit,
                                res: res_id,
                                notify_all: false,
                            },
                            *anchor,
                        );
                        ctx.net.add_input(bb_last, t_miss, 1);
                        ctx.net.add_arc(waiters_p, t_miss, NetArcKind::Inhibitor(1));
                        ctx.connect_to_target(t_miss, *target);
                    }
                }
                true
            }
            CirTerminator::CondvarWait {
                condvar_key,
                guard_key,
                target,
                anchor,
            } => {
                let candidates: Vec<(pn_ir::ResourceId, PlaceId, PlaceId, PlaceId)> =
                    if let Some(entry) = ctx.res.condvar_to_resource.get(condvar_key).copied() {
                        vec![entry]
                    } else {
                        let mut seen_res = rustc_hash::FxHashSet::default();
                        let mut out = Vec::new();
                        for m in ctx
                            .res
                            .condvar_lookup
                            .find_matches(condvar_key, &ctx.prog.pts)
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
                let lock_candidates: Vec<(PlaceId, Option<PlaceId>, pn_ir::LockKind)> =
                    if let Some((_, lock_place, lock_kind)) =
                        ctx.res.lock_guard_to_resource.get(guard_key).copied()
                    {
                        vec![(lock_place, None, lock_kind)]
                    } else if let Some(entries) =
                        ctx.res.multi_guard_held.get(&(ctx.func.id, *guard_key))
                    {
                        entries
                            .iter()
                            .filter(|e| !e.3.is_async())
                            .map(|&(_, lock_place, held_p, lock_kind)| {
                                (lock_place, Some(held_p), lock_kind)
                            })
                            .collect()
                    } else {
                        Vec::new()
                    };
                if lock_candidates.is_empty() {
                    return false;
                }
                let multi_cv = candidates.len() > 1;
                let multi_lock = lock_candidates.len() > 1;
                for (ci, (cv_res_id, waiters_p, signal_p, woke_all_p)) in
                    candidates.into_iter().enumerate()
                {
                    for (li, &(lock_place, held_p_opt, lock_kind)) in
                        lock_candidates.iter().enumerate()
                    {
                        let weight = if lock_kind.is_rwlock() && lock_kind.is_write_or_exclusive() {
                            ctx.opts.rwlock_capacity
                        } else {
                            1
                        };
                        let suffix = match (multi_cv, multi_lock) {
                            (false, false) => String::new(),
                            (true, false) => format!("_c{ci}"),
                            (false, true) => format!("_l{li}"),
                            (true, true) => format!("_c{ci}_l{li}"),
                        };
                        let (enter_t, wait_p, wake_one_t) = ctx.add_wait_ret_subnet(
                            &format!("{fn_name}_bb{bb}_cvar_wait{suffix}"),
                            bb_last,
                            SemanticAction::WaitPark {
                                unit: ctx.unit,
                                res: cv_res_id,
                            },
                            SemanticAction::WaitWake {
                                unit: ctx.unit,
                                res: cv_res_id,
                            },
                            *anchor,
                            Some(cv_res_id),
                            None,
                        );
                        if let Some(held_p) = held_p_opt {
                            ctx.net.add_arc(held_p, enter_t, NetArcKind::Read(1));
                        }
                        ctx.net.add_output(enter_t, lock_place, weight);
                        ctx.net.add_output(enter_t, waiters_p, 1);

                        // `notify_hit` already moved the token from `waiters_p` to `signal_p`.
                        ctx.net.add_input(signal_p, wake_one_t, 1);
                        ctx.net.add_input(lock_place, wake_one_t, weight);
                        ctx.connect_to_target(wake_one_t, *target);

                        let wake_all_t = ctx.net.add_transition(
                            format!("{fn_name}_bb{bb}_cvar_wait{suffix}_bcast_wake"),
                            Some(ctx.unit),
                            SemanticAction::WaitWake {
                                unit: ctx.unit,
                                res: cv_res_id,
                            },
                            *anchor,
                        );
                        ctx.net.add_input(wait_p, wake_all_t, 1);
                        ctx.net.add_input(woke_all_p, wake_all_t, 1);
                        ctx.net.add_input(lock_place, wake_all_t, weight);
                        ctx.connect_to_target(wake_all_t, *target);
                    }
                }
                true
            }
            CirTerminator::BarrierWait {
                barrier_key,
                parties: _,
                target,
                anchor,
            } => {
                let candidates: Vec<(pn_ir::ResourceId, PlaceId, PlaceId, u16)> =
                    if let Some(entry) = ctx.res.barrier_to_resource.get(barrier_key).copied() {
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
                if candidates.is_empty() {
                    return false;
                }
                let multi = candidates.len() > 1;
                for (ci, (res_id, arrived_p, released_p, res_parties)) in
                    candidates.into_iter().enumerate()
                {
                    let suffix = if multi {
                        format!("_c{ci}")
                    } else {
                        String::new()
                    };
                    let (arr_t, _, pass_t) = ctx.add_wait_ret_subnet(
                        &format!("{fn_name}_bb{bb}_barrier{suffix}"),
                        bb_last,
                        SemanticAction::BarrierArrive {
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
                    ctx.net.add_arc(released_p, arr_t, NetArcKind::Inhibitor(1));
                    ctx.net
                        .add_arc(arrived_p, arr_t, NetArcKind::Inhibitor(res_parties));
                    ctx.net.add_output(arr_t, arrived_p, 1);
                    if let Some(pw) =
                        ctx.res.parked_waiter_places.get(&(ctx.func.id, bb, res_id))
                    {
                        ctx.net.add_output(arr_t, pw.place, 1);
                        ctx.net.add_input(pw.place, pass_t, 1);
                    }
                    ctx.net.add_input(released_p, pass_t, 1);
                    ctx.connect_to_target(pass_t, *target);
                }
                true
            }
            CirTerminator::OnceCall {
                once_key,
                init_func,
                target,
                anchor,
            } => {
                let candidates: Vec<(pn_ir::ResourceId, PlaceId, PlaceId)> =
                    if let Some(entry) = ctx.res.once_to_resource.get(once_key).copied() {
                        vec![entry]
                    } else {
                        let mut seen_res = rustc_hash::FxHashSet::default();
                        let mut out = Vec::new();
                        for m in ctx
                            .res
                            .once_lookup
                            .find_matches(once_key, &ctx.prog.pts)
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
                for (ci, (res_id, idle_p, done_p)) in candidates.into_iter().enumerate() {
                    let suffix = if multi {
                        format!("_c{ci}")
                    } else {
                        String::new()
                    };
                    // Branch 1: first caller claims `idle_p`, executes `init_func`
                    // if resolved (holding the Once in-progress state so re-entrant
                    // calls block on `done_p`), and only then produces `done_p`.
                    if let Some(fid) = *init_func
                        && let Some(&(c_start, c_end, _)) = ctx.res.func_places.get(&fid)
                    {
                        let (enter_t, wait_p, finish_t) = ctx.add_wait_ret_subnet(
                            &format!("{fn_name}_bb{bb}_once_init{suffix}"),
                            bb_last,
                            SemanticAction::OnceRun {
                                unit: ctx.unit,
                                res: res_id,
                            },
                            SemanticAction::NoopControl,
                            *anchor,
                            None,
                            Some(res_id),
                        );
                        ctx.net.add_input(idle_p, enter_t, 1);
                        ctx.net.add_output(enter_t, c_start, 1);
                        ctx.net.add_input(c_end, finish_t, 1);
                        ctx.net.add_output(finish_t, done_p, 1);
                        ctx.connect_to_target(finish_t, *target);
                        if let Some(&c_unwind_end) = ctx.res.func_unwind_ends.get(&fid)
                            && let Some(udst) = ctx
                                .res
                                .func_unwind_ends
                                .get(&ctx.func.id)
                                .copied()
                                .or(ctx.res.unwind_sink)
                        {
                            let ut = ctx.net.add_transition(
                                format!("{fn_name}_bb{bb}_once_init{suffix}_unwind"),
                                Some(ctx.unit),
                                SemanticAction::UnwindPanic { unit: ctx.unit },
                                *anchor,
                            );
                            // Restore `idle_p` on initializer unwind so subsequent callers do not
                            // deadlock waiting forever on `done_p` while `idle_p == 0`. This matches
                            // `OnceLock::get_or_init` / `Once::call_once_force` retry semantics
                            // (note: `std::sync::Once::call_once` poisons instead of retrying, which
                            // also never deadlocks; CIR currently merges both under `OnceCell`).
                            ctx.net.add_input(wait_p, ut, 1);
                            ctx.net.add_input(c_unwind_end, ut, 1);
                            ctx.net.add_output(ut, idle_p, 1);
                            ctx.net.add_output(ut, udst, 1);
                        }
                    } else {
                        let init_t = ctx.net.add_transition(
                            format!("{fn_name}_bb{bb}_once_init{suffix}"),
                            Some(ctx.unit),
                            SemanticAction::OnceRun {
                                unit: ctx.unit,
                                res: res_id,
                            },
                            *anchor,
                        );
                        ctx.net.add_input(bb_last, init_t, 1);
                        ctx.net.add_input(idle_p, init_t, 1);
                        ctx.net.add_output(init_t, done_p, 1);
                        ctx.connect_to_target(init_t, *target);
                    }

                    // Branch 2: subsequent callers see `done_p` via Read arc (blocks if init reentrant!).
                    let fast_t = ctx.net.add_transition(
                        format!("{fn_name}_bb{bb}_once_done{suffix}"),
                        Some(ctx.unit),
                        SemanticAction::NoopControl,
                        *anchor,
                    );
                    ctx.net.add_input(bb_last, fast_t, 1);
                    ctx.net.add_arc(done_p, fast_t, NetArcKind::Read(1));
                    ctx.connect_to_target(fast_t, *target);
                }
                true
            }
            _ => false,
        }
    }
}
