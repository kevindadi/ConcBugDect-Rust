use pn_ir::{
    AliasKey, AtomicOpKind, AtomicOrd, CirProgram, CirTerminator, DiagnosticDb, NetArcKind,
    NetBuilder, PlaceId, PlaceRoleKind, PrimitiveLocalTag, ResourceKind, SemanticAction,
    SourceAnchorId,
};

use crate::alias_unifier::unify_alias_keys;
use crate::plugin::{LowerOptions, LoweringCtx, PrimitiveModel, ResourceTable};

pub struct AtomicModel;

impl PrimitiveModel for AtomicModel {
    fn name(&self) -> &'static str {
        "atomics"
    }

    fn register_resources(
        &self,
        prog: &CirProgram,
        db: &mut DiagnosticDb,
        net: &mut NetBuilder,
        res: &mut ResourceTable,
        opts: &LowerOptions,
    ) {
        let mut atomics = Vec::new();
        for func in &prog.funcs {
            for local in &func.locals {
                if let Some(PrimitiveLocalTag::Atomic) = local.tag {
                    atomics.push((
                        AliasKey::new(func.id, local.idx),
                        local.var_name,
                        local.anchor,
                    ));
                }
            }
        }
        if atomics.is_empty() {
            return;
        }

        let aks: Vec<AliasKey> = atomics.iter().map(|a| a.0).collect();
        for (ai, group) in unify_alias_keys(&aks, &prog.pts, opts.conservative_unknown_alias)
            .into_iter()
            .enumerate()
        {
            let (_, first_sym, first_anchor) = atomics[group[0]];
            let var_sym = group.iter().find_map(|&i| atomics[i].1).or(first_sym);
            let name = match var_sym {
                Some(sym) => format!("Atomic({}#{ai})", db.resolve(sym)),
                None => format!("Atomic_{ai}"),
            };
            let res_id = db.add_resource(
                name.clone(),
                var_sym,
                ResourceKind::AtomicCell {
                    default_ord: AtomicOrd::SeqCst,
                },
                first_anchor,
                1,
                1,
            );
            let pool = net.add_place(
                name,
                PlaceRoleKind::ResourcePool(res_id),
                1,
                Some(1),
                first_anchor,
            );
            for idx in group {
                let ak = atomics[idx].0;
                res.atomic_lookup
                    .insert(ak, (res_id, pool, AtomicOrd::SeqCst), &prog.pts);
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
        let CirTerminator::AtomicAccess {
            atomic_key,
            op,
            ord,
            target,
            anchor,
        } = term
        else {
            return false;
        };

        let matches = ctx
            .res
            .atomic_lookup
            .find_matches(atomic_key, &ctx.prog.pts);
        if matches.is_empty() {
            return false;
        }

        let fn_name = ctx.func_label().to_string();
        let intermediate = ctx.add_control_place(format!("{fn_name}_bb{bb}_atomic_in"), *anchor);
        let dispatch_t = ctx.net.add_transition(
            format!("{fn_name}_bb{bb}_atomic_dispatch"),
            Some(ctx.unit),
            SemanticAction::NoopControl,
            *anchor,
        );
        ctx.net.add_input(bb_last, dispatch_t, 1);
        ctx.net.add_output(dispatch_t, intermediate, 1);

        let seg_arcs = if ctx.opts.emit_atomic_ordering_segments {
            advance_ordering_segments(ctx, *ord)
        } else {
            Vec::new()
        };

        for (idx, (res_id, res_place, _)) in matches.into_iter().enumerate() {
            let action = match op {
                AtomicOpKind::Load => SemanticAction::AtomicLoad {
                    unit: ctx.unit,
                    res: res_id,
                    ord: *ord,
                },
                AtomicOpKind::Store => SemanticAction::AtomicStore {
                    unit: ctx.unit,
                    res: res_id,
                    ord: *ord,
                },
                AtomicOpKind::CmpXchg | AtomicOpKind::Rmw => SemanticAction::AtomicRmw {
                    unit: ctx.unit,
                    res: res_id,
                    ord: *ord,
                },
            };
            let t = ctx.net.add_transition(
                format!("{fn_name}_bb{bb}_atomic_{idx}"),
                Some(ctx.unit),
                action,
                *anchor,
            );
            ctx.net.add_input(intermediate, t, 1);
            ctx.net.add_input(res_place, t, 1);
            ctx.net.add_output(t, res_place, 1);
            if ctx.opts.model_weak_memory_store_buffer
                && matches!(op, AtomicOpKind::Store)
                && !ord.is_release_or_stronger()
            {
                let sb_place = if let Some(existing) = ctx.net.places().iter().find_map(|p| {
                    match p.role {
                        PlaceRoleKind::StoreBuffer { unit, res }
                            if unit == ctx.unit && res == res_id =>
                        {
                            Some(p.id)
                        }
                        _ => None,
                    }
                }) {
                    existing
                } else {
                    let sb_p = ctx.net.add_place(
                        format!("sb_u{}_r{}", ctx.unit.index(), res_id.index()),
                        PlaceRoleKind::StoreBuffer {
                            unit: ctx.unit,
                            res: res_id,
                        },
                        0,
                        Some(1),
                        *anchor,
                    );
                    let t_flush = ctx.net.add_transition(
                        format!("flush_u{}_r{}", ctx.unit.index(), res_id.index()),
                        Some(ctx.unit),
                        SemanticAction::AtomicFlush {
                            unit: ctx.unit,
                            res: res_id,
                        },
                        *anchor,
                    );
                    ctx.net.add_input(sb_p, t_flush, 1);
                    sb_p
                };
                ctx.net.add_arc(sb_place, t, NetArcKind::Inhibitor(1));
                ctx.net.add_output(t, sb_place, 1);
            }
            for &(seg_p, is_in) in &seg_arcs {
                if is_in {
                    ctx.net.add_input(seg_p, t, 1);
                } else {
                    ctx.net.add_output(t, seg_p, 1);
                }
            }
            ctx.connect_to_target(t, *target);
        }
        true
    }
}

fn advance_ordering_segments(ctx: &mut LoweringCtx<'_>, ord: AtomicOrd) -> Vec<(PlaceId, bool)> {
    let Some(cur_place) = ctx.seg_place else {
        return Vec::new();
    };
    let mut arcs = Vec::new();
    match ord {
        AtomicOrd::Relaxed => {
            arcs.push((cur_place, true));
            arcs.push((cur_place, false));
        }
        AtomicOrd::Acquire | AtomicOrd::Release | AtomicOrd::AcqRel => {
            ctx.seg_index = ctx.seg_index.saturating_add(1);
            let next_place = ctx.net.add_place(
                format!("seg_u{}_{}", ctx.unit.index(), ctx.seg_index),
                PlaceRoleKind::OrderingSeg {
                    unit: ctx.unit,
                    seg: ctx.seg_index,
                },
                0,
                Some(1),
                SourceAnchorId::NONE,
            );
            ctx.seg_place = Some(next_place);
            arcs.push((cur_place, true));
            arcs.push((next_place, false));
        }
        AtomicOrd::SeqCst => {
            ctx.seg_index = ctx.seg_index.saturating_add(1);
            let next_place = ctx.net.add_place(
                format!("seg_u{}_{}", ctx.unit.index(), ctx.seg_index),
                PlaceRoleKind::OrderingSeg {
                    unit: ctx.unit,
                    seg: ctx.seg_index,
                },
                0,
                Some(1),
                SourceAnchorId::NONE,
            );
            ctx.seg_place = Some(next_place);
            arcs.push((cur_place, true));
            arcs.push((next_place, false));
            if let Some(seqcst) = ctx.seqcst_place {
                arcs.push((seqcst, true));
                arcs.push((seqcst, false));
            }
        }
    }
    arcs
}
