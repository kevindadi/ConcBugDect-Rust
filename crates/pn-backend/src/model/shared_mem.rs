//! Modeling plugin for shared-memory accesses (`unsafe` raw pointers, `static mut`, and
//! cross-thread interior mutability) feeding `PN010` (`DataRace`) and `PN021` checks.
//!
//! Unifies shared memory locations non-transitively via [`resolve_alloc_resources`] and
//! coalesces per-basic-block reads/writes (write wins per resource) via [`flush_block_shared_ops`].

use crate::ir::{
    AliasKey, CirProgram, CirStmtOp, CirTerminator, DiagnosticDb, NetBuilder, PlaceId,
    PrimitiveLocalTag, ResourceId, ResourceKind, SemanticAction, SharedAccessEvent, SourceAnchorId,
};
use rustc_hash::FxHashMap;

use crate::model::alias_unifier::resolve_alloc_resources;
use crate::model::plugin::{LowerOptions, LoweringCtx, PrimitiveModel, ResourceTable};

pub struct SharedMemModel;

impl PrimitiveModel for SharedMemModel {
    fn name(&self) -> &'static str {
        "shared_mem"
    }

    fn register_resources(
        &self,
        prog: &CirProgram,
        db: &mut DiagnosticDb,
        _net: &mut NetBuilder,
        res: &mut ResourceTable,
        opts: &LowerOptions,
    ) {
        if !opts.emit_shared_mem {
            return;
        }
        let mut shared_vars = Vec::new();
        let mut seen_keys = rustc_hash::FxHashSet::default();
        for func in &prog.funcs {
            let mut local_meta: FxHashMap<u32, (bool, Option<crate::ir::Spur>, SourceAnchorId)> =
                FxHashMap::default();
            for local in &func.locals {
                if let Some(PrimitiveLocalTag::RawPtrOrShared { is_static_mut }) = local.tag {
                    local_meta.insert(local.idx, (is_static_mut, local.var_name, local.anchor));
                }
            }
            let mut locals_with_projected_ops = rustc_hash::FxHashSet::default();
            for blk in &func.blocks {
                for op in &blk.ops {
                    if let CirStmtOp::SharedMemAccess { alias, anchor, .. } = op {
                        if !alias.proj.is_empty() {
                            locals_with_projected_ops.insert(alias.local);
                        }
                        if seen_keys.insert(*alias) {
                            let (is_static_mut, var_name, local_anchor) = local_meta
                                .get(&alias.local)
                                .copied()
                                .unwrap_or((false, None, *anchor));
                            shared_vars.push((
                                *alias,
                                is_static_mut,
                                var_name,
                                if local_anchor.is_valid() {
                                    local_anchor
                                } else {
                                    *anchor
                                },
                            ));
                        }
                    }
                }
            }
            for local in &func.locals {
                if let Some(PrimitiveLocalTag::RawPtrOrShared { is_static_mut }) = local.tag {
                    if locals_with_projected_ops.contains(&local.idx) {
                        continue;
                    }
                    let ak = AliasKey::new(func.id, local.idx);
                    if seen_keys.insert(ak) {
                        shared_vars.push((ak, is_static_mut, local.var_name, local.anchor));
                    }
                }
            }
        }
        if shared_vars.is_empty() {
            return;
        }
        let aks: Vec<AliasKey> = shared_vars.iter().map(|s| s.0).collect();
        let plan = resolve_alloc_resources(&aks, &prog.pts, opts.conservative_unknown_alias);
        if plan.conservative_merges > 0 {
            db.push_warning(crate::ir::ApproximationWarning::UnknownAliasConservative {
                detail: format!(
                    "SharedMem: {} conservative cross-function unknown alias merge(s)",
                    plan.conservative_merges
                ),
            });
        }
        for (gi, resolved) in plan.resources.iter().enumerate() {
            let (_, _, first_sym, first_anchor) = shared_vars[resolved.members[0]];
            let is_static_mut = resolved.members.iter().any(|&i| shared_vars[i].1);
            let var_sym = resolved
                .members
                .iter()
                .find_map(|&i| shared_vars[i].2)
                .or(first_sym);
            let name = match var_sym {
                Some(sym) => format!("{}#{gi}", db.resolve(sym)),
                None => format!("SharedMem_{gi}"),
            };
            let res_id = db.add_resource(
                name,
                var_sym,
                ResourceKind::SharedMemLoc { is_static_mut },
                first_anchor,
                1,
                1,
            );
            let member_aks: Vec<AliasKey> = resolved
                .members
                .iter()
                .map(|&idx| shared_vars[idx].0)
                .collect();
            res.shared_mem_lookup
                .insert_resolved_resource(resolved, &member_aks, res_id, &prog.pts);
        }
    }

    fn lower_stmt(&self, ctx: &mut LoweringCtx<'_>, _bb: u32, op: &CirStmtOp) -> bool {
        if !ctx.opts.emit_shared_mem {
            return false;
        }
        let CirStmtOp::SharedMemAccess {
            alias,
            is_write,
            bb,
            anchor,
            ..
        } = op
        else {
            return false;
        };
        let matches = ctx
            .res
            .shared_mem_lookup
            .find_matches(alias, &ctx.prog.pts);
        for res_id in matches {
            ctx.pending_shared_ops.push(SharedAccessEvent {
                res: res_id,
                is_write: *is_write,
                bb: *bb,
                anchor: *anchor,
            });
        }
        true
    }

    fn lower_term(
        &self,
        _ctx: &mut LoweringCtx<'_>,
        _bb: u32,
        _bb_last: PlaceId,
        _term: &CirTerminator,
    ) -> bool {
        false
    }
}

/// Merge all `SharedAccessEvent`s buffered inside `bb` (write beats read per resource)
/// and insert a single observable `SemanticAction::SharedMem` transition before the terminator.
pub fn flush_block_shared_ops(
    ctx: &mut LoweringCtx<'_>,
    bb: u32,
    anchor: SourceAnchorId,
) {
    if ctx.pending_shared_ops.is_empty() {
        return;
    }
    let mut merged: FxHashMap<ResourceId, SharedAccessEvent> = FxHashMap::default();
    for ev in ctx.pending_shared_ops.drain(..) {
        merged
            .entry(ev.res)
            .and_modify(|existing| {
                if ev.is_write && !existing.is_write {
                    *existing = ev;
                }
            })
            .or_insert(ev);
    }
    let mut events: Vec<SharedAccessEvent> = merged.into_values().collect();
    events.sort_by_key(|e| (e.res.0, e.is_write));

    let fn_name = ctx.func_label().to_string();
    let t = ctx.net.add_transition(
        format!("{fn_name}_bb{bb}_shared_mem"),
        Some(ctx.unit),
        SemanticAction::SharedMem(events),
        anchor,
    );
    let last_p = ctx.bb_last[&bb];
    ctx.net.add_input(last_p, t, 1);
    let next_p = ctx.add_control_place(format!("{fn_name}_bb{bb}_shared_ready"), anchor);
    ctx.net.add_output(t, next_p, 1);
    ctx.bb_last.insert(bb, next_p);
}
