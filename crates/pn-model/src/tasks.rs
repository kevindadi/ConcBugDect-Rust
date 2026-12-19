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
                handle_local,
                vec_root_local,
                target,
                anchor,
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
                if let Some((c_start, c_end, cu)) = child_places {
                    ctx.net.add_output(t, c_start, 1);
                    if ctx.opts.timer_ordering
                        && let Some(&(_, _, lead_place)) = ctx.res.unit_leading_timer.get(&cu)
                    {
                        ctx.net.add_output(t, lead_place, 1);
                    }
                    ctx.ordered_spawn_ends.push_back(c_end);
                    if let Some(hk) = handle_local {
                        ctx.spawn_handle_end.insert(*hk, (c_end, Some(cu)));
                    }
                    if let Some(vec_l) = vec_root_local {
                        ctx.vec_spawn_ends
                            .entry(*vec_l)
                            .or_default()
                            .push_back((c_end, Some(cu)));
                    }
                }
                if *kind == SpawnKind::ScopedThread {
                    // Ensure scoped threads return (normally or via clean panic unwind)
                    // before function return transition.
                    if let Some((_, c_end, _)) = child_places {
                        let done_p = ctx.merge_normal_and_unwind_end(
                            &format!("{fn_name}_bb{bb}_scoped"),
                            c_end,
                            *anchor,
                        );
                        let (_, ret_t) = ctx.ensure_return_exit(*anchor);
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
                    ctx.net.add_input(bb_last, t, 1);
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
                        ctx.net.add_input(bb_last, t, 1);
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
                let (_, _, join_t) = ctx.add_wait_ret_subnet(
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
                let fork_t = pn_ir::TransId(join_t.0 - 1);
                let mut seen_starts: Vec<PlaceId> = Vec::new();
                let mut seen_done: Vec<PlaceId> = Vec::new();
                for (ci, &fid) in callees.iter().enumerate() {
                    if let Some(&(cs, ce, _)) = ctx.res.func_places.get(&fid) {
                        if !seen_starts.contains(&cs) {
                            ctx.net.add_output(fork_t, cs, 1);
                            seen_starts.push(cs);
                        }
                        let done_p = ctx.merge_normal_and_unwind_end(
                            &format!("{fn_name}_bb{bb}_rayon_c{ci}"),
                            ce,
                            *anchor,
                        );
                        if !seen_done.contains(&done_p) {
                            ctx.net.add_input(done_p, join_t, 1);
                            seen_done.push(done_p);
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
