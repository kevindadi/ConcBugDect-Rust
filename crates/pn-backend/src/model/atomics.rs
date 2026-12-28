//! Modeling plugin for Rust atomic operations (`core::sync::atomic::*`) under SC interleaving.
//!
//! Unifies atomic cells non-transitively via [`resolve_alloc_resources`] and lowers each
//! `CirTerminator::AtomicAccess` into an observable `AtomicLoad`, `AtomicStore`, or
//! `AtomicRmw` transition preserving the source [`AtomicOrd`] for `PN020` / `PN021` checks.

use crate::ir::{
    AliasKey, AtomicOpKind, AtomicOrd, CirProgram, CirTerminator, DiagnosticDb,
    NetBuilder, PlaceId, PlaceRoleKind, PrimitiveLocalTag, ResourceKind, SemanticAction,
};

use crate::model::alias_unifier::resolve_alloc_resources;
use crate::model::plugin::{LowerOptions, LoweringCtx, PrimitiveModel, ResourceTable};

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
        let mut seen = rustc_hash::FxHashSet::default();
        for func in &prog.funcs {
            for local in &func.locals {
                if let Some(PrimitiveLocalTag::Atomic) = local.tag {
                    let ak = AliasKey::new(func.id, local.idx);
                    if seen.insert(ak) {
                        atomics.push((ak, local.var_name, local.anchor));
                    }
                }
            }
            for blk in &func.blocks {
                if let CirTerminator::AtomicAccess {
                    atomic_key, anchor, ..
                } = &blk.term
                    && seen.insert(*atomic_key)
                {
                    let var_name = func
                        .locals
                        .get(atomic_key.local as usize)
                        .and_then(|l| l.var_name);
                    atomics.push((*atomic_key, var_name, *anchor));
                }
            }
        }
        if atomics.is_empty() {
            return;
        }

        let aks: Vec<AliasKey> = atomics.iter().map(|a| a.0).collect();
        let plan = resolve_alloc_resources(&aks, &prog.pts, opts.conservative_unknown_alias);
        if plan.conservative_merges > 0 {
            db.push_warning(crate::ir::ApproximationWarning::UnknownAliasConservative {
                detail: format!(
                    "AtomicCell: {} conservative cross-function unknown alias merge(s)",
                    plan.conservative_merges
                ),
            });
        }
        for (ai, resolved) in plan.resources.iter().enumerate() {
            let (_, first_sym, first_anchor) = atomics[resolved.members[0]];
            let var_sym = resolved
                .members
                .iter()
                .find_map(|&i| atomics[i].1)
                .or(first_sym);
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
            let member_aks: Vec<AliasKey> =
                resolved.members.iter().map(|&idx| atomics[idx].0).collect();
            res.atomic_lookup.insert_resolved_resource(
                resolved,
                &member_aks,
                (res_id, pool, AtomicOrd::SeqCst),
                &prog.pts,
            );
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
            ctx.connect_to_target(t, *target);
        }
        true
    }
}
