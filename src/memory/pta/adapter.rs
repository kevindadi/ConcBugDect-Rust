//! Compatibility shim bridging the new engine to the legacy alias-query API.
//!
//! [`PtaAliasAnalysis`] reuses the existing [`AliasId`] / [`ApproximateAliasKind`]
//! types and exposes `alias` / `alias_atomic` / `points_to` backed by the new
//! [`PointerAnalysis`]. This lets Petri-net construction switch to the new
//! engine without changing call sites (migration happens in a later task).
//!
//! Fixed-size arrays with bounded constant indices (`< CONST_INDEX_CAP`) are
//! distinguished element-sensitively via `ProjElem::ConstIndex`, while dynamic
//! and slice indices merge into `ProjElem::Index` and soundly intersect all
//! `ConstIndex` elements on the same object.

extern crate rustc_middle;

use rustc_data_structures::fx::{FxHashMap, FxHashSet};
use rustc_middle::mir::interpret::{GlobalAlloc, Scalar};
use rustc_middle::mir::{
    Const, ConstValue, Local, Operand, ProjectionElem, Rvalue, StatementKind, TerminatorKind,
};
use rustc_middle::ty::{Instance, TyKind, TypeVisitableExt, TypingEnv};

use super::analysis::PointerAnalysis;
use super::result::PointsToResult;
use crate::frontend::callgraph::{CallGraph, CallGraphNode, CallSiteLocation, InstanceId};
use crate::frontend::crate_scope::CrateExpansionPolicy;
use crate::memory::pointsto::{AliasId, ApproximateAliasKind};

pub struct PtaAliasAnalysis<'tcx> {
    pta: PointerAnalysis<'tcx>,
    cg_instances: FxHashMap<InstanceId, Instance<'tcx>>,
    result: Option<PointsToResult>,
    build_us: u64,
    solve_us: u64,
    export_us: u64,
}

impl<'tcx> PtaAliasAnalysis<'tcx> {
    /// Context-insensitive (`k = 0`) shim. Prefer [`Self::with_k`].
    pub fn new(tcx: rustc_middle::ty::TyCtxt<'tcx>) -> Self {
        Self::with_k(tcx, 0)
    }

    /// Shim using call-site sensitivity depth `k` (k-CFA).
    pub fn with_k(tcx: rustc_middle::ty::TyCtxt<'tcx>, k: usize) -> Self {
        Self::with_policy(tcx, k, CrateExpansionPolicy::local_only(""))
    }

    /// Shim using call-site sensitivity depth `k` and a layered crate expansion policy.
    pub fn with_policy(
        tcx: rustc_middle::ty::TyCtxt<'tcx>,
        k: usize,
        expansion_policy: CrateExpansionPolicy,
    ) -> Self {
        Self {
            pta: PointerAnalysis::with_k_and_policy(tcx, k, expansion_policy),
            cg_instances: FxHashMap::default(),
            result: None,
            build_us: 0,
            solve_us: 0,
            export_us: 0,
        }
    }

    /// Build constraints for all call-graph instances and solve.
    ///
    /// Uses two-stage root seeding to avoid redundant `Context::empty()` clones:
    /// 1. Seed true entry / zero-in-degree `WithBody` call-graph roots (putting
    ///    `tcx.entry_fn(())` first) so reachable callees are built strictly under
    ///    their real k-CFA calling contexts.
    /// 2. Seed only any remaining unreached `WithBody` nodes (e.g. detached SCCs
    ///    or closures whose spawn edge wasn't reached via direct MIR calls).
    pub fn build_from_callgraph(&mut self, callgraph: &CallGraph<'tcx>) {
        self.sync_callgraph_instances(callgraph);
        let t_build = std::time::Instant::now();

        let entry_def = self.pta.tcx().entry_fn(()).map(|(def_id, _)| def_id);
        let mut primary_roots: Vec<Instance<'tcx>> = Vec::new();
        let mut all_with_body: Vec<Instance<'tcx>> = Vec::new();

        for idx in callgraph.graph.node_indices() {
            if let Some(CallGraphNode::WithBody(inst)) = callgraph.index_to_instance(idx) {
                all_with_body.push(*inst);
                let is_entry = entry_def == Some(inst.def_id());
                let in_deg = callgraph
                    .graph
                    .edges_directed(idx, petgraph::Direction::Incoming)
                    .count();
                if is_entry {
                    primary_roots.insert(0, *inst);
                } else if in_deg == 0 {
                    primary_roots.push(*inst);
                }
            }
        }

        self.pta.build_reachable(primary_roots);

        let stragglers: Vec<Instance<'tcx>> = all_with_body
            .into_iter()
            .filter(|inst| !self.pta.has_built_any_context(*inst))
            .collect();
        if !stragglers.is_empty() {
            self.pta.build_reachable(stragglers);
        }

        self.build_us += t_build.elapsed().as_micros() as u64;
        let t_solve = std::time::Instant::now();
        self.result = Some(self.pta.solve());
        self.solve_us += t_solve.elapsed().as_micros() as u64;
    }

    /// Incrementally build any newly discovered call-graph `WithBody` instances
    /// (e.g. after indirect-call resolution expands `CallGraph`) without
    /// discarding previously built constraints.
    pub fn extend_from_callgraph(&mut self, callgraph: &CallGraph<'tcx>) {
        self.sync_callgraph_instances(callgraph);
        let new_roots: Vec<Instance<'tcx>> = callgraph
            .graph
            .node_indices()
            .filter_map(|idx| match callgraph.index_to_instance(idx) {
                Some(CallGraphNode::WithBody(inst))
                    if !self.pta.has_built_any_context(*inst) =>
                {
                    Some(*inst)
                }
                _ => None,
            })
            .collect();
        if new_roots.is_empty() {
            return;
        }
        let t_build = std::time::Instant::now();
        let newly_built = self.pta.build_reachable(new_roots);
        self.build_us += t_build.elapsed().as_micros() as u64;
        if newly_built == 0 {
            return;
        }
        let t_solve = std::time::Instant::now();
        self.result = Some(self.pta.solve());
        self.solve_us += t_solve.elapsed().as_micros() as u64;
    }

    /// Apply conservative fallback for any virtual call site that still has
    /// zero resolved concrete targets after CallGraph+PTA expansion converges.
    pub fn finalize_virtual_fallbacks(&mut self) {
        let t_solve = std::time::Instant::now();
        if let Some(updated) = self.pta.finalize_unresolved_virtual_fallbacks() {
            self.result = Some(updated);
            self.solve_us += t_solve.elapsed().as_micros() as u64;
        }
    }

    fn sync_callgraph_instances(&mut self, callgraph: &CallGraph<'tcx>) {
        use petgraph::visit::EdgeRef;

        let tcx = self.pta.tcx();
        let entry_def = tcx.entry_fn(()).map(|(def_id, _)| def_id);
        let mut single_callsite: FxHashSet<Instance<'tcx>> = FxHashSet::default();

        for idx in callgraph.graph.node_indices() {
            if let Some(node) = callgraph.index_to_instance(idx) {
                self.cg_instances.insert(idx, *node.instance());
                if let CallGraphNode::WithBody(inst) = node
                    && entry_def != Some(inst.def_id())
                    && !tcx.is_closure_like(inst.def_id())
                {
                    let mut incoming = callgraph
                        .graph
                        .edges_directed(idx, petgraph::Direction::Incoming);
                    if let Some(first) = incoming.next()
                        && incoming.next().is_none()
                        && first.source() != idx
                        && first.weight().len() == 1
                        && matches!(first.weight()[0], CallSiteLocation::Direct(_))
                    {
                        single_callsite.insert(*inst);
                    }
                }
            }
        }
        self.pta.set_single_callsite_instances(single_callsite);
    }

    fn instance_of(&self, aid: AliasId) -> Option<Instance<'tcx>> {
        self.cg_instances.get(&aid.instance_id).copied()
    }

    /// Check if two locals may alias via the type-parameter heuristic: if both
    /// locals point to parameters of the same index and the same type, they may
    /// be the same object (e.g., two `&Mutex<T>` parameters could be the same).
    /// This mirrors the legacy engine's `point_to_same_type_param` heuristic.
    fn may_alias_via_type_param(
        &self,
        a: Instance<'tcx>,
        a_local: Local,
        b: Instance<'tcx>,
        b_local: Local,
    ) -> bool {
        // Get body for instance A
        let body_a = if self.pta.tcx().is_mir_available(a.def_id()) {
            let body = self.pta.tcx().instance_mir(a.def);
            if body.source.promoted.is_some() {
                return false;
            }
            body
        } else {
            return false;
        };
        // Get body for instance B
        let body_b = if self.pta.tcx().is_mir_available(b.def_id()) {
            let body = self.pta.tcx().instance_mir(b.def);
            if body.source.promoted.is_some() {
                return false;
            }
            body
        } else {
            return false;
        };

        // Check if locals are function parameters
        let param_idx_a = body_a.args_iter().position(|l| l == a_local);
        let param_idx_b = body_b.args_iter().position(|l| l == b_local);

        let param_idx_a = match param_idx_a {
            Some(i) => i,
            None => return false,
        };
        let param_idx_b = match param_idx_b {
            Some(i) => i,
            None => return false,
        };

        // Parameter indices must match (same position) unless same function
        let same_func = a.def_id() == b.def_id();
        if !same_func && param_idx_a != param_idx_b {
            return false;
        }

        // Types must match exactly
        let typing_env_a = TypingEnv::post_analysis_no_rigid_aliases(self.pta.tcx(), a.def_id());
        let ty_a = crate::util::safe_instantiate_mir_ty(
            self.pta.tcx(),
            a,
            typing_env_a,
            body_a.local_decls[a_local].ty,
        );
        let typing_env_b = TypingEnv::post_analysis_no_rigid_aliases(self.pta.tcx(), b.def_id());
        let ty_b = crate::util::safe_instantiate_mir_ty(
            self.pta.tcx(),
            b,
            typing_env_b,
            body_b.local_decls[b_local].ty,
        );

        ty_a == ty_b
    }

    /// May `aid1` and `aid2` alias? Uses context-collapsed points-to sets so the
    /// result is sound regardless of the configured k-CFA depth. Also applies
    /// the type-parameter heuristic: two parameters of the same type and index
    /// in different functions may alias.
    pub fn alias(&mut self, aid1: AliasId, aid2: AliasId) -> ApproximateAliasKind {
        // Same instance and local - check array_index and field for disambiguation
        if aid1.instance_id == aid2.instance_id && aid1.local == aid2.local {
            // If both have field values, they must match for aliasing
            match (aid1.field, aid2.field) {
                (Some(f1), Some(f2)) => {
                    return if f1 == f2 {
                        ApproximateAliasKind::Probably
                    } else {
                        ApproximateAliasKind::Unlikely
                    };
                }
                (Some(_), None) | (None, Some(_)) => {
                    // One has field, one doesn't - conservative: they could be same
                    return ApproximateAliasKind::Possibly;
                }
                (None, None) => {}
            }
            // If both have array indices, they must match
            if let (Some(i), Some(j)) = (aid1.array_index, aid2.array_index) {
                return if i == j {
                    ApproximateAliasKind::Probably
                } else {
                    ApproximateAliasKind::Unlikely
                };
            }
            // If neither has array index, they definitely alias
            if aid1.array_index.is_none() && aid2.array_index.is_none() {
                return ApproximateAliasKind::Probably;
            }
            // One has array_index, one doesn't - conservative: they could be same
            return ApproximateAliasKind::Possibly;
        }

        // Different instance but same local. We cannot conclude that different
        // `field`s disallow aliasing here: the two locals may belong to distinct
        // closure environments / receivers whose field indexes are unrelated
        // (e.g. `(env_a).0` vs `(env_b).1`), so a syntactic field mismatch is
        // unsound. Fall through to the points-to query, which projects the field
        // and compares the actual pointees (this is what keeps `self.mu` apart
        // from `self.rw1` while still merging the same field across functions).

        // Different instance or local - use points-to analysis
        let ia = self.instance_of(aid1);
        let ib = self.instance_of(aid2);
        match (ia, ib, &self.result) {
            (Some(ia), Some(ib), Some(result)) => {
                if self.pta.collapsed_may_alias_receiver(
                    result,
                    ia,
                    aid1.local.as_u32(),
                    aid1.field,
                    ib,
                    aid2.local.as_u32(),
                    aid2.field,
                ) {
                    return ApproximateAliasKind::Probably;
                }
                // Type-parameter heuristic: parameters of same type/index may
                // alias. Only applies when the field projections are compatible —
                // `self.a` and `self.b` (same `&Foo` parameter) are different
                // fields of one object and must not be merged.
                if self.may_alias_via_type_param(ia, aid1.local, ib, aid2.local) {
                    match (aid1.field, aid2.field) {
                        (Some(f1), Some(f2)) if f1 != f2 => {}
                        _ => return ApproximateAliasKind::Possibly,
                    }
                }
                ApproximateAliasKind::Unlikely
            }
            _ => ApproximateAliasKind::Unknown,
        }
    }

    /// Atomic-context alias query. Same semantics as [`Self::alias`] under the
    /// unified engine (the legacy split was an artifact of the heuristic layer).
    pub fn alias_atomic(&mut self, aid1: AliasId, aid2: AliasId) -> ApproximateAliasKind {
        self.alias(aid1, aid2)
    }

    /// Human-readable dump of the solved points-to relation (for differential
    /// comparison against the legacy engine). Call after [`Self::build`].
    pub fn format_report(&self) -> String {
        match &self.result {
            Some(r) => {
                let mut header = format!(
                    "pta-build-us: {}\npta-solve-us: {}\npta-export-us: {}\n",
                    self.build_us, self.solve_us, self.export_us
                );
                let body = self.pta.format_report(r);
                if let Some((first, rest)) = body.split_once('\n') {
                    header = format!("{first}\n{header}{rest}");
                    header
                } else {
                    format!("{header}{body}")
                }
            }
            None => String::from("=== PTA Points-To Report (unsolved) ===\n"),
        }
    }

    /// Resolve all possible indirect / trait-object / closure callees referenced by `(caller, local)`.
    pub fn resolve_indirect_callees(
        &self,
        caller: Instance<'tcx>,
        local: Local,
    ) -> Vec<Instance<'tcx>> {
        let Some(result) = self.result.as_ref() else {
            return Vec::new();
        };
        self.pta
            .resolve_indirect_callees(result, caller, local.as_u32())
    }

    /// Resolve concrete `impl` callees discovered for a virtual call at `(caller, bb)`.
    pub fn resolve_virtual_callees(
        &self,
        caller: Instance<'tcx>,
        bb: u32,
    ) -> Vec<Instance<'tcx>> {
        self.pta.resolve_virtual_callees(caller, bb)
    }

    /// May `pointer` point to `pointee`?
    pub fn points_to(&mut self, pointer: AliasId, pointee: AliasId) -> ApproximateAliasKind {
        let ip = self.instance_of(pointer);
        let it = self.instance_of(pointee);
        match (ip, it, &self.result) {
            (Some(ip), Some(it), Some(result)) => {
                if self.pta.collapsed_points_to_local(
                    result,
                    ip,
                    pointer.local.as_u32(),
                    it,
                    pointee.local.as_u32(),
                ) {
                    ApproximateAliasKind::Probably
                } else {
                    ApproximateAliasKind::Unlikely
                }
            }
            _ => ApproximateAliasKind::Unknown,
        }
    }

    /// Export solved points-to sets for a slice of `AliasKey`s into compiler-independent
    /// `pn_ir::PointsToIndex` (`RoaringBitmap` of interned `CiKey` allocation IDs + type-param groups).
    pub fn export_points_to_index(
        &mut self,
        keys: &[pn_ir::AliasKey],
        instance_map: &rustc_data_structures::fx::FxHashMap<u32, Instance<'tcx>>,
    ) -> pn_ir::PointsToIndex {
        use std::collections::HashMap;
        use roaring::RoaringBitmap;

        let t_export = std::time::Instant::now();
        let mut out = pn_ir::PointsToIndex::default();
        let Some(result) = self.result.as_ref() else {
            return out;
        };
        let summary_cikeys = self.pta.compute_summary_cikeys(result);
        let mut alloc_intern: HashMap<super::loc::CiKey, u32> = HashMap::new();
        let mut tparam_intern: HashMap<String, u32> = HashMap::new();

        for &ak in keys {
            let Some(&inst) = instance_map.get(&ak.func_id) else {
                continue;
            };
            let cikeys = self
                .pta
                .collapsed_receiver_points_to(result, inst, ak.local, ak.field);
            let mut bm = RoaringBitmap::new();
            for ck in cikeys {
                let is_sum = summary_cikeys.contains(&ck);
                let next_id = alloc_intern.len() as u32;
                let id = *alloc_intern.entry(ck).or_insert(next_id);
                bm.insert(id);
                if is_sum {
                    out.mark_summary_alloc(id);
                }
            }
            let is_empty_bm = bm.is_empty();
            out.insert_points_to(ak, bm);

            if (is_empty_bm || !self.pta.local_has_resolved_pointee(result, inst, ak.local))
                && self.pta.tcx().is_mir_available(inst.def_id())
            {
                let tcx = self.pta.tcx();
                let body = tcx.instance_mir(inst.def);
                if body.source.promoted.is_none() {
                    let local = Local::from_u32(ak.local);
                    if let Some(pos) = body.args_iter().position(|l| l == local) {
                        let typing_env = TypingEnv::post_analysis_no_rigid_aliases(tcx, inst.def_id());
                        let ty = crate::util::safe_instantiate_mir_ty(
                            tcx,
                            inst,
                            typing_env,
                            body.local_decls[local].ty,
                        );
                        let tp_key = if ty.has_non_region_param() {
                            let inner_ty = match ty.kind() {
                                TyKind::Ref(_, inner, _) => *inner,
                                _ => ty,
                            };
                            let canon_ty = match inner_ty.kind() {
                                TyKind::Adt(adt, args) => {
                                    let outer = tcx.def_path_str(adt.did());
                                    let is_wrapper = matches!(
                                        outer.as_str(),
                                        "alloc::sync::Arc"
                                            | "std::sync::Arc"
                                            | "alloc::rc::Rc"
                                            | "std::rc::Rc"
                                            | "alloc::boxed::Box"
                                            | "std::boxed::Box"
                                    );
                                    if is_wrapper
                                        && let Some(first_ty) = args.types().next()
                                        && let TyKind::Adt(inner_adt, _) = first_ty.kind()
                                    {
                                        format!("{outer}<{}>", tcx.def_path_str(inner_adt.did()))
                                    } else {
                                        outer
                                    }
                                }
                                _ => format!("{:?}", tcx.erase_and_anonymize_regions(inner_ty)),
                            };
                            format!("arg:{pos}:poly:{canon_ty}")
                        } else {
                            format!("arg:{pos}:{ty:?}")
                        };
                        let next_tp = tparam_intern.len() as u32;
                        let gid = *tparam_intern.entry(tp_key).or_insert(next_tp);
                        out.insert_type_param_group(ak, gid);
                    } else if let Some(proj_key) =
                        derive_indirect_resource_group_key(tcx, inst, body, local, ak.field)
                    {
                        let next_tp = tparam_intern.len() as u32;
                        let gid = *tparam_intern.entry(proj_key).or_insert(next_tp);
                        out.insert_type_param_group(ak, gid);
                    }
                }
            }
        }
        self.export_us = t_export.elapsed().as_micros() as u64;
        out
    }
}

/// Trace an unresolved `AliasKey` local up to 6 intraprocedural MIR assignment/deref steps
/// back to a parameter (`&self.field`) or global `static` item when whole-program PTA has no
/// concrete allocation bitmap (e.g. uncalled library API functions).
fn derive_indirect_resource_group_key<'tcx>(
    tcx: rustc_middle::ty::TyCtxt<'tcx>,
    inst: Instance<'tcx>,
    body: &rustc_middle::mir::Body<'tcx>,
    start_local: Local,
    tail_field: Option<u32>,
) -> Option<String> {
    let mut cur = start_local;
    let mut field_path: Vec<u32> = Vec::new();
    let mut found_static: Option<String> = None;

    for _ in 0..6 {
        if body.args_iter().any(|l| l == cur) {
            break;
        }
        let mut stepped = false;
        'bb_scan: for bb_data in body.basic_blocks.iter() {
            for stmt in &bb_data.statements {
                if let StatementKind::Assign(assign) = &stmt.kind
                    && assign.0.local == cur
                    && assign.0.projection.is_empty()
                {
                    let rvalue = &assign.1;
                    let place = match rvalue {
                        Rvalue::Use(Operand::Copy(p) | Operand::Move(p), _)
                        | Rvalue::Ref(_, _, p)
                        | Rvalue::RawPtr(_, p)
                        | Rvalue::CopyForDeref(p) => Some(p),
                        Rvalue::Use(Operand::Constant(c), _) => {
                            if let Const::Val(ConstValue::Scalar(Scalar::Ptr(ptr, _)), _) = c.const_
                                && let GlobalAlloc::Static(did) =
                                    tcx.global_alloc(ptr.provenance.alloc_id())
                            {
                                found_static = Some(tcx.def_path_str(did));
                            }
                            None
                        }
                        _ => None,
                    };
                    if found_static.is_some() {
                        break 'bb_scan;
                    }
                    if let Some(p) = place {
                        let mut prefix: Vec<u32> = p
                            .projection
                            .iter()
                            .filter_map(|elem| match elem {
                                ProjectionElem::Field(f, _) => Some(f.as_u32()),
                                _ => None,
                            })
                            .collect();
                        prefix.extend(field_path);
                        field_path = prefix;
                        cur = p.local;
                        stepped = true;
                        break 'bb_scan;
                    }
                }
            }
            if let TerminatorKind::Call {
                func,
                args,
                destination,
                ..
            } = &bb_data.terminator.kind
                && destination.local == cur
                && destination.projection.is_empty()
                && args.len() == 1
                && let Some((callee_did, _)) = func.const_fn_def()
            {
                let callee_path = tcx.def_path_str(callee_did);
                if callee_path.ends_with("::deref")
                    || callee_path.ends_with("::as_ref")
                    || callee_path.ends_with("::borrow")
                {
                    let p = match &args[0].node {
                        Operand::Copy(p) | Operand::Move(p) => Some(p),
                        _ => None,
                    };
                    if let Some(p) = p {
                        let mut prefix: Vec<u32> = p
                            .projection
                            .iter()
                            .filter_map(|elem| match elem {
                                ProjectionElem::Field(f, _) => Some(f.as_u32()),
                                _ => None,
                            })
                            .collect();
                        prefix.extend(field_path);
                        field_path = prefix;
                        cur = p.local;
                        stepped = true;
                        break 'bb_scan;
                    }
                }
            }
        }
        if found_static.is_some() || !stepped {
            break;
        }
    }

    if let Some(f) = tail_field {
        field_path.push(f);
    }

    if let Some(static_path) = found_static {
        return Some(format!("static:{static_path}:{field_path:?}"));
    }

    let pos = body.args_iter().position(|l| l == cur)?;
    if field_path.is_empty() {
        return None;
    }
    let typing_env = TypingEnv::post_analysis_no_rigid_aliases(tcx, inst.def_id());
    let arg_ty = crate::util::safe_instantiate_mir_ty(
        tcx,
        inst,
        typing_env,
        body.local_decls[cur].ty,
    );
    let inner_ty = match arg_ty.kind() {
        TyKind::Ref(_, inner, _) => *inner,
        _ => arg_ty,
    };
    let canon_ty = match inner_ty.kind() {
        TyKind::Adt(adt, _) => tcx.def_path_str(adt.did()),
        _ => format!("{:?}", tcx.erase_and_anonymize_regions(inner_ty)),
    };
    Some(format!("arg:{pos}:{canon_ty}:{field_path:?}"))
}
