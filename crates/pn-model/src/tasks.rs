//! Modeling plugin for thread/task creation and structured fork-join synchronization
//! (`std::thread::spawn`, `std::thread::scope`, `tokio::spawn`, `JoinHandle::join`, and `rayon::join`).
//!
//! # Key Invariants
//! - **Order-independent `Spawn`/`Join` resolution**: `compile_cir_to_net` pre-populates
//!   `LoweringCtx::{spawn_handle_end, vec_spawn_ends, ordered_spawn_ends}` in CFG order before
//!   lowering basic blocks, so a `Join` whose basic-block ID precedes its `Spawn` still resolves.
//! - **1-safe duplicate-callee hygiene**: Under the single-subnet MIR topology (`FuncStart(1)` /
//!   `FuncEnd(1)`), `ScopedThread` return joins and `RayonJoin` deduplicate by raw callee `c_end`
//!   *before* calling [`LoweringCtx::merge_normal_and_unwind_end`], ensuring repeated spawns/arms
//!   of the same callee never synthesize `Input(2)` (`NET005`) or duplicate merge places.
//! - **Clean unwind completion**: `Join`, `ScopedThread`, and `RayonJoin` accept both normal
//!   `FuncEnd` and clean panic `func_unwind_ends` so panicking children do not spuriously deadlock.

use pn_ir::{CirProgram, CirTerminator, DiagnosticDb, NetBuilder, PlaceId, SemanticAction, SpawnKind};

use crate::plugin::{LowerOptions, LoweringCtx, PrimitiveModel, ResourceTable};

pub struct TaskControlModel;

impl PrimitiveModel for TaskControlModel {
    fn name(&self) -> &'static str {
        "tasks"
    }

    fn register_resources(
        &self,
        _prog: &CirProgram,
        _db: &mut DiagnosticDb,
        _net: &mut NetBuilder,
        _res: &mut ResourceTable,
        _opts: &LowerOptions,
    ) {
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
            CirTerminator::Spawn {
                kind,
                callee_func,
                target,
                anchor,
                ..
            } => {
                let child_places = callee_func.and_then(|fid| ctx.res.func_places.get(&fid).copied());
                let child_unit = child_places.map(|(_, _, u)| u).unwrap_or(ctx.unit);
                let t = ctx.net.add_transition(
                    format!("{fn_name}_bb{bb}_spawn"),
                    Some(ctx.unit),
                    SemanticAction::Spawn {
                        parent: ctx.unit,
                        child: child_unit,
                    },
                    *anchor,
                );
                ctx.net.add_input(bb_last, t, 1);
                if let Some((c_start, _c_end, cu)) = child_places {
                    ctx.net.add_output(t, c_start, 1);
                    if ctx.opts.timer_ordering
                        && let Some(&(_, _, lead_place)) = ctx.res.unit_leading_timer.get(&cu)
                    {
                        ctx.net.add_output(t, lead_place, 1);
                    }
                    // Note: `ordered_spawn_ends`, `spawn_handle_end`, and `vec_spawn_ends`
                    // are pre-populated across all non-excluded blocks in CFG order by
                    // `prepopulate_spawn_targets` before block lowering.
                }
                if *kind == SpawnKind::ScopedThread {
                    // Ensure scoped threads return (normally or via clean panic unwind)
                    // before function return transition. Deduplicate by raw `c_end` so
                    // spawning the same closure twice never merges `Input(2)` onto 1-safe
                    // `c_end` (`NET005`) or creates duplicate `done_p` places.
                    if let Some((_, c_end, _)) = child_places
                        && ctx.scoped_return_ends.insert(c_end)
                    {
                        let (join_p, ret_t) = ctx.ensure_return_exit(*anchor);
                        let done_p = ctx.merge_normal_and_unwind_end_guarded(
                            &format!("{fn_name}_bb{bb}_scoped"),
                            c_end,
                            join_p,
                            *anchor,
                        );
                        ctx.net.add_input(done_p, ret_t, 1);
                    }
                }
                ctx.connect_to_target(t, *target);
                true
            }
            CirTerminator::Join {
                handle_key,
                matching_callees,
                ordered_fallback,
                vec_root_local,
                target,
                anchor,
                ..
            } => {
                let mut end_places: Vec<(PlaceId, Option<pn_ir::ExecUnitId>)> = Vec::new();
                if let Some(vl) = vec_root_local {
                    if let Some(q) = ctx.vec_spawn_ends.get_mut(vl) {
                        if let Some(pair) = q.pop_front() {
                            end_places.push(pair);
                        }
                    }
                }
                if end_places.is_empty() {
                    if let Some(hk) = handle_key {
                        if let Some(&pair) = ctx.spawn_handle_end.get(hk) {
                            end_places.push(pair);
                        }
                    }
                }
                if end_places.is_empty() && !matching_callees.is_empty() {
                    for fid in matching_callees {
                        if let Some(&(_, end_p, u)) = ctx.res.func_places.get(fid) {
                            end_places.push((end_p, Some(u)));
                        }
                    }
                }
                if end_places.is_empty() && *ordered_fallback {
                    if let Some(end_p) = ctx.ordered_spawn_ends.pop_front() {
                        end_places.push((end_p, None));
                    }
                }
                let mut expanded_ends: Vec<(PlaceId, Option<pn_ir::ExecUnitId>)> =
                    Vec::with_capacity(end_places.len());
                let mut seen_ends: rustc_hash::FxHashSet<PlaceId> =
                    rustc_hash::FxHashSet::default();
                for (end_p, u) in end_places {
                    if seen_ends.insert(end_p) {
                        expanded_ends.push((end_p, u));
                    }
                    if let Some(&uend_p) = ctx.res.func_end_to_unwind_end.get(&end_p)
                        && seen_ends.insert(uend_p)
                    {
                        expanded_ends.push((uend_p, u));
                    }
                }
                let end_places = expanded_ends;
                if end_places.is_empty() {
                    ctx.db
                        .push_warning(pn_ir::ApproximationWarning::UnresolvedJoinTarget {
                            func_name: fn_name.clone(),
                        });
                }

                // Under `--timer-order`, if this unit owns any `TimerEpoch` places, yield its
                // prior timer urgency upon entering `Join` (before blocking on `end_p`) so an
                // already-elapsed timer on the parent never inhibits a joined child's later timer.
                let join_pre_p = if !end_places.is_empty()
                    && ctx.opts.timer_ordering
                    && ctx
                        .res
                        .timer_site_places
                        .keys()
                        .any(|&(u, _, _)| u == ctx.unit)
                {
                    let park_t = ctx.net.add_transition(
                        format!("{fn_name}_bb{bb}_join_park"),
                        Some(ctx.unit),
                        SemanticAction::NoopControl,
                        *anchor,
                    );
                    let wait_p = ctx.add_control_place(
                        format!("{fn_name}_bb{bb}_join_wait"),
                        *anchor,
                    );
                    ctx.net.add_input(bb_last, park_t, 1);
                    ctx.net.add_output(park_t, wait_p, 1);
                    ctx.pending_timer_urgency_resets.push((ctx.unit, park_t));
                    wait_p
                } else {
                    bb_last
                };

                if end_places.len() <= 1 {
                    let target_u = end_places.first().and_then(|x| x.1);
                    let t = ctx.net.add_transition(
                        format!("{fn_name}_bb{bb}_join"),
                        Some(ctx.unit),
                        SemanticAction::Join {
                            waiter: ctx.unit,
                            target: target_u,
                        },
                        *anchor,
                    );
                    ctx.net.add_input(join_pre_p, t, 1);
                    if let Some((end_p, _)) = end_places.first() {
                        ctx.net.add_input(*end_p, t, 1);
                    }
                    ctx.connect_to_target(t, *target);
                } else {
                    // Disjunctive join targets: one transition per candidate callee end.
                    for (idx, (end_p, target_u)) in end_places.into_iter().enumerate() {
                        let t = ctx.net.add_transition(
                            format!("{fn_name}_bb{bb}_join_{idx}"),
                            Some(ctx.unit),
                            SemanticAction::Join {
                                waiter: ctx.unit,
                                target: target_u,
                            },
                            *anchor,
                        );
                        ctx.net.add_input(join_pre_p, t, 1);
                        ctx.net.add_input(end_p, t, 1);
                        ctx.connect_to_target(t, *target);
                    }
                }
                true
            }
            CirTerminator::RayonJoin {
                callees,
                target,
                anchor,
            } => {
                let (fork_t, wait_p, join_t) = ctx.add_wait_ret_subnet(
                    &format!("{fn_name}_bb{bb}_rayon"),
                    bb_last,
                    SemanticAction::NoopControl,
                    SemanticAction::Join {
                        waiter: ctx.unit,
                        target: None,
                    },
                    *anchor,
                    None,
                    None,
                );
                if ctx.opts.timer_ordering {
                    ctx.pending_timer_urgency_resets.push((ctx.unit, fork_t));
                }
                let mut seen_starts: Vec<PlaceId> = Vec::new();
                let mut seen_raw_ends: Vec<PlaceId> = Vec::new();
                for (ci, &fid) in callees.iter().enumerate() {
                    if let Some(&(cs, ce, _)) = ctx.res.func_places.get(&fid) {
                        if !seen_starts.contains(&cs) {
                            ctx.net.add_output(fork_t, cs, 1);
                            seen_starts.push(cs);
                        }
                        // Deduplicate by raw `ce` BEFORE `merge_normal_and_unwind_end_guarded`
                        // so duplicate unwindable callees do not synthesize two distinct `done_p`
                        // places demanding 2 tokens from a single 1-safe callee.
                        if !seen_raw_ends.contains(&ce) {
                            seen_raw_ends.push(ce);
                            let done_p = ctx.merge_normal_and_unwind_end_guarded(
                                &format!("{fn_name}_bb{bb}_rayon_c{ci}"),
                                ce,
                                wait_p,
                                *anchor,
                            );
                            ctx.net.add_input(done_p, join_t, 1);
                        }
                    }
                }
                ctx.connect_to_target(join_t, *target);
                true
            }
            _ => false,
        }
    }
}
