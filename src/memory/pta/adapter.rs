//! Adapter bridging [`PointerAnalysis`] to the compiler frontend (`CallGraph`
//! fixed-point expansion and compiler-independent `pn_backend::ir::PointsToIndex` export).
//!
//! # Architecture & Key Invariants
//!
//! - **Two-stage call-graph seeding**: [`PtaAliasAnalysis::build_from_callgraph`]
//!   seeds entry / zero-in-degree roots first so reachable callees are built
//!   strictly under real k-CFA call-site contexts before translating detached
//!   stragglers under `Context::empty()`.
//! - **Read-only, order-independent export**: [`PtaAliasAnalysis::export_points_to_index`]
//!   queries only the synchronization-primitive and shared-memory [`pn_backend::ir::AliasKey`]s
//!   collected by the frontend without mutating `LocArena`.
//! - **Symmetric lattice-meet wildcard reconciliation**: Equal-length paths
//!   containing `ProjElem::Index` are reconciled against overlapping siblings on
//!   the same `CiBase` using their exact lattice meet ([`pta_path_meet`]). This
//!   ensures multi-dimensional array projections such as `[Index, ConstIndex(0)]`
//!   and `[ConstIndex(0), Index]` share the meet allocation `[ConstIndex(0),
//!   ConstIndex(0)]` while keeping disjoint slices (`[Index, ConstIndex(0)]` vs
//!   `[Index, ConstIndex(1)]`) strictly disjoint (zero false transitivity).
//! - **Truncated-path & scoped shared-memory reconciliation**: Truncated
//!   `AliasPath` keys (`AliasProj::Truncated`) inherit deeper overlapping sibling
//!   objects on the same base (complementing `analysis.rs`'s `LocArena` expansion
//!   for virtual scalar paths), and `SharedMemAccess` keys additionally receive
//!   strict descendant `AllocId`s without widening lock/sync-container keys.

extern crate rustc_middle;

use rustc_data_structures::fx::{FxHashMap, FxHashSet};
use rustc_middle::mir::interpret::{GlobalAlloc, Scalar};
use rustc_middle::mir::{
    Const, ConstValue, Local, Operand, ProjectionElem, Rvalue, StatementKind, TerminatorKind,
};
use rustc_middle::ty::{Instance, TyKind, TypeVisitableExt, TypingEnv};
use smallvec::SmallVec;

use pn_backend::ir::{AliasKey, AliasPath, AliasProj};

use super::analysis::{CiBase, ExportObjKey, PointerAnalysis};
use super::loc::ProjElem;
use super::result::PointsToResult;
use super::typeutil::const_indexable_array_len;
use crate::frontend::callgraph::{CallGraph, CallGraphNode, CallSiteLocation};
use crate::frontend::crate_scope::CrateExpansionPolicy;

pub struct PtaAliasAnalysis<'tcx> {
    pta: PointerAnalysis<'tcx>,
    result: Option<PointsToResult>,
    build_us: u64,
    solve_us: u64,
    export_us: u64,
}

impl<'tcx> PtaAliasAnalysis<'tcx> {
    /// Context-insensitive (`k = 0`) adapter. Prefer [`Self::with_k`].
    pub fn new(tcx: rustc_middle::ty::TyCtxt<'tcx>) -> Self {
        Self::with_k(tcx, 0)
    }

    /// Adapter using call-site sensitivity depth `k` (k-CFA).
    pub fn with_k(tcx: rustc_middle::ty::TyCtxt<'tcx>, k: usize) -> Self {
        Self::with_policy(tcx, k, CrateExpansionPolicy::local_only(""))
    }

    /// Adapter using call-site sensitivity depth `k` and a layered crate expansion policy.
    pub fn with_policy(
        tcx: rustc_middle::ty::TyCtxt<'tcx>,
        k: usize,
        expansion_policy: CrateExpansionPolicy,
    ) -> Self {
        Self {
            pta: PointerAnalysis::with_k_and_policy(tcx, k, expansion_policy),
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

        let tcx = self.pta.tcx();
        let entry_def = tcx.entry_fn(()).map(|(def_id, _)| def_id);
        let mut primary_roots: Vec<Instance<'tcx>> = Vec::new();
        let mut all_with_body: Vec<Instance<'tcx>> = Vec::new();

        for idx in callgraph.graph.node_indices() {
            if let Some(CallGraphNode::WithBody(inst)) = callgraph.index_to_instance(idx)
                && self.pta.expansion_policy().allows_def_for_cir(tcx, inst.def_id())
            {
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
        self.build_us += t_build.elapsed().as_micros() as u64;

        // Solve primary reachable functions in place (no snapshot clone) so
        // indirect and virtual call targets (including `Pin<Box<dyn Future>>`
        // coroutines) are built under their real call-site k-CFA contexts before
        // seeding genuinely detached stragglers under `Context::empty()`.
        let t_solve = std::time::Instant::now();
        self.pta.solve_in_place();
        self.solve_us += t_solve.elapsed().as_micros() as u64;

        let stragglers: Vec<Instance<'tcx>> = all_with_body
            .into_iter()
            .filter(|inst| !self.pta.has_built_any_context(*inst))
            .collect();
        if !stragglers.is_empty() {
            let t_strag = std::time::Instant::now();
            let newly_built = self.pta.build_reachable(stragglers);
            self.build_us += t_strag.elapsed().as_micros() as u64;
            if newly_built > 0 {
                let t_solve2 = std::time::Instant::now();
                self.pta.solve_in_place();
                self.solve_us += t_solve2.elapsed().as_micros() as u64;
            }
        }
        self.result = None;
    }

    /// Incrementally build any newly discovered call-graph `WithBody` instances
    /// (e.g. after indirect-call resolution expands `CallGraph`) without
    /// discarding previously built constraints.
    pub fn extend_from_callgraph(&mut self, callgraph: &CallGraph<'tcx>) {
        self.sync_callgraph_instances(callgraph);
        let tcx = self.pta.tcx();
        let new_roots: Vec<Instance<'tcx>> = callgraph
            .graph
            .node_indices()
            .filter_map(|idx| match callgraph.index_to_instance(idx) {
                Some(CallGraphNode::WithBody(inst))
                    if self.pta.expansion_policy().allows_def_for_cir(tcx, inst.def_id())
                        && !self.pta.has_built_any_context(*inst) =>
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
        self.pta.solve_in_place();
        self.solve_us += t_solve.elapsed().as_micros() as u64;
        self.result = None;
    }

    /// Apply conservative fallback for any virtual or indirect call site that
    /// still has zero resolved concrete targets after CallGraph+PTA expansion
    /// converges, then snapshot the final immutable points-to relation once.
    pub fn finalize_virtual_fallbacks(&mut self) {
        let t_solve = std::time::Instant::now();
        let _ = self.pta.finalize_unresolved_virtual_fallbacks_in_place();
        self.result = Some(self.pta.snapshot_result());
        self.solve_us += t_solve.elapsed().as_micros() as u64;
    }

    /// Whether `instance` was translated into the PTA engine.
    pub fn has_pta_func(&self, instance: Instance<'tcx>) -> bool {
        self.pta.func_id(instance).is_some()
    }

    fn sync_callgraph_instances(&mut self, callgraph: &CallGraph<'tcx>) {
        use petgraph::visit::EdgeRef;

        let tcx = self.pta.tcx();
        let entry_def = tcx.entry_fn(()).map(|(def_id, _)| def_id);
        let mut single_callsite: FxHashSet<Instance<'tcx>> = FxHashSet::default();

        for idx in callgraph.graph.node_indices() {
            if let Some(CallGraphNode::WithBody(inst)) = callgraph.index_to_instance(idx)
                && self.pta.expansion_policy().allows_def_for_cir(tcx, inst.def_id())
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
        self.pta.set_single_callsite_instances(single_callsite);
    }

    /// Human-readable dump of the solved points-to relation with build/solve/export timing.
    pub fn format_report(&self) -> String {
        let mut header = format!(
            "pta-build-us: {}\npta-solve-us: {}\npta-export-us: {}\n",
            self.build_us, self.solve_us, self.export_us
        );
        let body = match &self.result {
            Some(r) => self.pta.format_report(r),
            None => self.pta.format_report_live(),
        };
        if let Some((first, rest)) = body.split_once('\n') {
            header = format!("{first}\n{header}{rest}");
            header
        } else {
            format!("{header}{body}")
        }
    }

    /// Resolve all possible indirect / trait-object / closure callees referenced by `(caller, local)`.
    pub fn resolve_indirect_callees(
        &self,
        caller: Instance<'tcx>,
        local: Local,
    ) -> Vec<Instance<'tcx>> {
        match &self.result {
            Some(result) => self
                .pta
                .resolve_indirect_callees(result, caller, local.as_u32()),
            None => self
                .pta
                .resolve_indirect_callees_live(caller, local.as_u32()),
        }
    }

    /// Resolve concrete `impl` callees discovered for a virtual call at `(caller, bb)`.
    pub fn resolve_virtual_callees(
        &self,
        caller: Instance<'tcx>,
        bb: u32,
    ) -> Vec<Instance<'tcx>> {
        self.pta.resolve_virtual_callees(caller, bb)
    }

    /// Export solved points-to sets on demand for the requested synchronization-primitive
    /// `AliasKey`s into compiler-independent `pn_backend::ir::PointsToIndex` (`RoaringBitmap` of
    /// interned abstract allocation IDs + type-param groups).
    ///
    /// - Strictly read-only on `LocArena` (100% independent of key iteration order).
    /// - Order-independently reconciles wildcard `Index` objects against `ConstIndex`
    ///   siblings on the same base object (covering virtual scalar array projections).
    /// - Propagates prefix-to-descendant `AllocId`s **strictly** for `shared_mem_keys`
    ///   so whole-aggregate raw-pointer accesses (`*p = Pair { .. }`, `(*p).inner = ..`,
    ///   `ptr::write(p, ..)`, `*p = [1, 2]`, type-punned casts) soundly overlap any
    ///   descendant field/element access without affecting sync-container locks.
    pub fn export_points_to_index(
        &mut self,
        keys: &[AliasKey],
        shared_mem_keys: &FxHashSet<AliasKey>,
        instance_map: &FxHashMap<u32, Instance<'tcx>>,
    ) -> pn_backend::ir::PointsToIndex {
        use std::collections::HashMap;
        use roaring::RoaringBitmap;

        let t_export = std::time::Instant::now();
        let mut out = pn_backend::ir::PointsToIndex::default();
        if self.result.is_none() {
            self.result = Some(self.pta.snapshot_result());
        }
        let Some(result) = self.result.as_ref() else {
            return out;
        };
        let summary_objs = self.pta.compute_summary_objects(result);
        let mut summary_by_base: FxHashMap<CiBase, Vec<SmallVec<[ProjElem; 4]>>> =
            FxHashMap::default();
        for obj in &summary_objs {
            summary_by_base
                .entry(obj.base)
                .or_default()
                .push(obj.path.clone());
        }
        let mut alloc_intern: HashMap<ExportObjKey, u32> = HashMap::new();
        let mut tparam_intern: HashMap<String, u32> = HashMap::new();
        let mut seen_keys: FxHashSet<AliasKey> = FxHashSet::default();
        let mut exported_records: Vec<(AliasKey, Vec<ExportObjKey>)> = Vec::new();
        let mut truncated_records: Vec<(AliasKey, Vec<ExportObjKey>)> = Vec::new();
        let mut exported_by_base: FxHashMap<CiBase, Vec<(SmallVec<[ProjElem; 4]>, u32)>> =
            FxHashMap::default();
        let mut exported_seen_obj: FxHashSet<ExportObjKey> = FxHashSet::default();
        let mut any_wildcard_obj = false;
        let mut shared_mem_records: Vec<(AliasKey, Vec<ExportObjKey>)> = Vec::new();
        let mut shared_by_base: FxHashMap<CiBase, Vec<(SmallVec<[ProjElem; 4]>, u32)>> =
            FxHashMap::default();
        let mut shared_seen_obj: FxHashSet<ExportObjKey> = FxHashSet::default();

        for &ak in keys {
            if ak.has_coroutine_slot() || !seen_keys.insert(ak) {
                continue;
            }
            let Some(&inst) = instance_map.get(&ak.func_id) else {
                continue;
            };
            let (pta_proj, truncated) = alias_path_to_pta_elems(&ak.proj);
            let objs = self.pta.collapsed_receiver_objects(
                result,
                inst,
                ak.local,
                &pta_proj,
                truncated,
                ak.site_bb,
            );
            let inst_func = self.pta.func_id(inst);
            let is_shared_mem = shared_mem_keys.contains(&ak);

            let mut bm = RoaringBitmap::new();
            let mut has_resolved_target = false;
            let mut obj_vec: Vec<ExportObjKey> = Vec::with_capacity(objs.len());
            for obj in objs {
                if !matches!(
                    obj.base,
                    CiBase::Var { func: f, base: l } if Some(f) == inst_func && l == ak.local
                ) {
                    has_resolved_target = true;
                }
                if obj.path.iter().any(|e| matches!(e, ProjElem::Index)) {
                    any_wildcard_obj = true;
                }
                let is_sum = summary_objs.contains(&obj)
                    || summary_by_base.get(&obj.base).is_some_and(|prefixes| {
                        prefixes
                            .iter()
                            .any(|pre| pta_path_is_overlapping_prefix(pre, &obj.path))
                    });
                let next_id = alloc_intern.len() as u32;
                let id = *alloc_intern.entry(obj.clone()).or_insert(next_id);
                bm.insert(id);
                if is_sum {
                    out.mark_summary_alloc(id);
                }
                if exported_seen_obj.insert(obj.clone()) {
                    exported_by_base
                        .entry(obj.base)
                        .or_default()
                        .push((obj.path.clone(), id));
                }
                if is_shared_mem && shared_seen_obj.insert(obj.clone()) {
                    shared_by_base
                        .entry(obj.base)
                        .or_default()
                        .push((obj.path.clone(), id));
                }
                obj_vec.push(obj);
            }
            let is_empty_bm = bm.is_empty();
            out.insert_points_to(ak, bm);

            if is_shared_mem {
                shared_mem_records.push((ak, obj_vec.clone()));
            }
            if truncated {
                truncated_records.push((ak, obj_vec.clone()));
            }
            if obj_vec
                .iter()
                .any(|o| o.path.iter().any(|e| matches!(e, ProjElem::Index)))
            {
                exported_records.push((ak, obj_vec));
            }

            if (is_empty_bm || !has_resolved_target)
                && self.pta.tcx().is_mir_available(inst.def_id())
            {
                let tcx = self.pta.tcx();
                let body = tcx.instance_mir(inst.def);
                if body.source.promoted.is_none() {
                    let local = Local::from_u32(ak.local);
                    if let Some(pos) = body.args_iter().position(|l| l == local) {
                        let typing_env =
                            TypingEnv::post_analysis_no_rigid_aliases(tcx, inst.def_id());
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
                    } else if let Some(proj_key) = derive_indirect_resource_group_key(
                        tcx,
                        inst,
                        body,
                        local,
                        &ak.proj,
                        self.pta.expansion_policy(),
                    ) {
                        let next_tp = tparam_intern.len() as u32;
                        let gid = *tparam_intern.entry(proj_key).or_insert(next_tp);
                        out.insert_type_param_group(ak, gid);
                    }
                }
            }
        }

        // Order-independent, symmetric lattice-meet reconciliation between
        // wildcard `Index` objects and overlapping sibling objects on the same
        // base (handles both 1D `[Index]` vs `[ConstIndex(k)]` and N-D partial
        // wildcards `[Index, ConstIndex(0)]` vs `[ConstIndex(0), Index]` without
        // introducing false transitivity between `[Index, 0]` and `[Index, 1]`),
        // plus descendant reconciliation for truncated `AliasPath` keys.
        if any_wildcard_obj || !truncated_records.is_empty() {
            reconcile_wildcard_and_truncated_bitmaps(
                &exported_records,
                &truncated_records,
                &exported_by_base,
                &summary_by_base,
                &mut alloc_intern,
                &mut out,
            );
        }

        // Scoped prefix-to-descendant `AllocId` propagation strictly for
        // `SharedMemAccess` keys: if a shared-memory access touches `(base, parent)`
        // and another shared-memory access touches `(base, child)` where `parent`
        // is a strict overlapping prefix of `child`, include `AllocId(base, child)`
        // in the parent's bitmap. Sibling fields stay 100% disjoint, and non-shared-mem
        // lock/sync-container keys are never widened.
        if !shared_mem_records.is_empty() {
            for (ak, objs) in &shared_mem_records {
                let mut extra: Vec<u32> = Vec::new();
                for obj in objs {
                    if let Some(cands) = shared_by_base.get(&obj.base) {
                        for (child_path, child_id) in cands {
                            if obj.path.len() < child_path.len()
                                && pta_path_is_overlapping_prefix(&obj.path, child_path)
                            {
                                extra.push(*child_id);
                            }
                        }
                    }
                }
                if !extra.is_empty() {
                    let bm = out.points_to.entry(*ak).or_default();
                    for id in extra {
                        bm.insert(id);
                    }
                }
            }
        }

        self.export_us = t_export.elapsed().as_micros() as u64;
        out
    }
}

fn alias_path_to_pta_elems(path: &AliasPath) -> (SmallVec<[ProjElem; 8]>, bool) {
    let mut out = SmallVec::new();
    let mut truncated = false;
    for &elem in path.as_slice() {
        match elem {
            AliasProj::Field(f) => out.push(ProjElem::Field(f)),
            AliasProj::ConstIndex(k) => out.push(ProjElem::ConstIndex(k)),
            AliasProj::Index => out.push(ProjElem::Index),
            AliasProj::Deref => out.push(ProjElem::Deref),
            AliasProj::CoroutineSlot(_) => break,
            AliasProj::Truncated => {
                truncated = true;
                break;
            }
        }
    }
    (out, truncated)
}

fn pta_elem_overlaps(a: ProjElem, b: ProjElem) -> bool {
    match (a, b) {
        (x, y) if x == y => true,
        (ProjElem::Index, ProjElem::ConstIndex(_))
        | (ProjElem::ConstIndex(_), ProjElem::Index) => true,
        _ => false,
    }
}

fn pta_path_is_overlapping_prefix(prefix: &[ProjElem], full: &[ProjElem]) -> bool {
    if prefix.len() > full.len() {
        return false;
    }
    prefix
        .iter()
        .zip(full.iter())
        .all(|(&a, &b)| pta_elem_overlaps(a, b))
}

/// Symmetric lattice meet (most general unifier) of two equal-length access
/// paths. Returns `None` if lengths differ or any position is disjoint.
///
/// For any two overlapping wildcard paths (e.g. `[Index, ConstIndex(0)]` and
/// `[ConstIndex(0), Index]`), `meet(a, b) == meet(b, a)` yields their exact
/// overlapping cell `[ConstIndex(0), ConstIndex(0)]`. Using the meet's `AllocId`
/// guarantees symmetric may-alias without creating false transitivity between
/// disjoint slices (`[Index, ConstIndex(0)]` vs `[Index, ConstIndex(1)]`).
fn pta_path_meet(a: &[ProjElem], b: &[ProjElem]) -> Option<SmallVec<[ProjElem; 4]>> {
    if a.len() != b.len() {
        return None;
    }
    let mut out = SmallVec::with_capacity(a.len());
    for (&ea, &eb) in a.iter().zip(b.iter()) {
        let m = match (ea, eb) {
            (x, y) if x == y => x,
            (ProjElem::Index, ProjElem::ConstIndex(k))
            | (ProjElem::ConstIndex(k), ProjElem::Index) => ProjElem::ConstIndex(k),
            _ => return None,
        };
        out.push(m);
    }
    Some(out)
}

fn reconcile_wildcard_and_truncated_bitmaps(
    exported_records: &[(AliasKey, Vec<ExportObjKey>)],
    truncated_records: &[(AliasKey, Vec<ExportObjKey>)],
    exported_by_base: &FxHashMap<CiBase, Vec<(SmallVec<[ProjElem; 4]>, u32)>>,
    summary_by_base: &FxHashMap<CiBase, Vec<SmallVec<[ProjElem; 4]>>>,
    alloc_intern: &mut std::collections::HashMap<ExportObjKey, u32>,
    out: &mut pn_backend::ir::PointsToIndex,
) {
    for (ak, objs) in exported_records {
        let mut extra: Vec<(u32, bool)> = Vec::new();
        for obj in objs {
            if !obj.path.iter().any(|e| matches!(e, ProjElem::Index)) {
                continue;
            }
            if let Some(siblings) = exported_by_base.get(&obj.base) {
                for (sib_path, sib_id) in siblings {
                    if sib_path.len() != obj.path.len() || *sib_path == obj.path {
                        continue;
                    }
                    let Some(meet_path) = pta_path_meet(&obj.path, sib_path) else {
                        continue;
                    };
                    if meet_path == *sib_path {
                        extra.push((*sib_id, false));
                    } else {
                        let meet_obj = ExportObjKey {
                            base: obj.base,
                            path: meet_path,
                        };
                        let is_sum = summary_by_base.get(&obj.base).is_some_and(|prefixes| {
                            prefixes
                                .iter()
                                .any(|pre| pta_path_is_overlapping_prefix(pre, &meet_obj.path))
                        });
                        let next_id = alloc_intern.len() as u32;
                        let id = *alloc_intern.entry(meet_obj).or_insert(next_id);
                        extra.push((id, is_sum));
                    }
                }
            }
        }
        if !extra.is_empty() {
            {
                let bm = out.points_to.entry(*ak).or_default();
                for &(id, _) in &extra {
                    bm.insert(id);
                }
            }
            for (id, is_sum) in extra {
                if is_sum {
                    out.mark_summary_alloc(id);
                }
            }
        }
    }

    for (ak, objs) in truncated_records {
        let mut extra: Vec<u32> = Vec::new();
        for obj in objs {
            if let Some(siblings) = exported_by_base.get(&obj.base) {
                for (sib_path, sib_id) in siblings {
                    if sib_path.len() > obj.path.len()
                        && pta_path_is_overlapping_prefix(&obj.path, sib_path)
                    {
                        extra.push(*sib_id);
                    }
                }
            }
        }
        if !extra.is_empty() {
            let bm = out.points_to.entry(*ak).or_default();
            for id in extra {
                bm.insert(id);
            }
        }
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
    tail_proj: &AliasPath,
    expansion_policy: &CrateExpansionPolicy,
) -> Option<String> {
    let typing_env = TypingEnv::post_analysis_no_rigid_aliases(tcx, inst.def_id());
    let mut cur = start_local;
    let mut proj_steps: Vec<AliasProj> = Vec::new();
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
                        let mut prefix = extract_mir_proj_steps(
                            tcx,
                            inst,
                            body,
                            typing_env,
                            p,
                            expansion_policy,
                        );
                        prefix.extend(proj_steps);
                        proj_steps = prefix;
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
                        let mut prefix = extract_mir_proj_steps(
                            tcx,
                            inst,
                            body,
                            typing_env,
                            p,
                            expansion_policy,
                        );
                        prefix.extend(proj_steps);
                        proj_steps = prefix;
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

    for &e in tail_proj.as_slice() {
        if !matches!(e, AliasProj::CoroutineSlot(_) | AliasProj::Truncated) {
            proj_steps.push(e);
        }
    }

    if let Some(static_path) = found_static {
        return Some(format!("static:{static_path}:{proj_steps:?}"));
    }

    let pos = body.args_iter().position(|l| l == cur)?;
    if proj_steps.is_empty() {
        return None;
    }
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
    Some(format!("arg:{pos}:{canon_ty}:{proj_steps:?}"))
}

fn extract_mir_proj_steps<'tcx>(
    tcx: rustc_middle::ty::TyCtxt<'tcx>,
    inst: Instance<'tcx>,
    body: &rustc_middle::mir::Body<'tcx>,
    typing_env: TypingEnv<'tcx>,
    place: &rustc_middle::mir::Place<'tcx>,
    expansion_policy: &CrateExpansionPolicy,
) -> Vec<AliasProj> {
    place
        .iter_projections()
        .filter_map(|(base, elem)| match elem {
            ProjectionElem::Field(f, _) => Some(AliasProj::Field(f.as_u32())),
            ProjectionElem::ConstantIndex {
                offset,
                from_end: false,
                ..
            } => {
                let base_ty = crate::util::safe_instantiate_mir_ty(
                    tcx,
                    inst,
                    typing_env,
                    base.ty(body, tcx).ty,
                );
                if let Some(arr_len) =
                    const_indexable_array_len(tcx, typing_env, base_ty, expansion_policy)
                    && offset < arr_len as u64
                {
                    Some(AliasProj::ConstIndex(offset as u32))
                } else {
                    Some(AliasProj::Index)
                }
            }
            ProjectionElem::ConstantIndex { .. } | ProjectionElem::Index(_) => {
                Some(AliasProj::Index)
            }
            _ => None,
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use roaring::RoaringBitmap;
    use std::collections::HashMap;

    #[test]
    fn wildcard_meet_reconciliation_handles_2d_arrays_without_false_transitivity() {
        let base = CiBase::Var { func: 0, base: 1 };
        let path_row0: SmallVec<[ProjElem; 4]> =
            smallvec::smallvec![ProjElem::ConstIndex(0), ProjElem::Index];
        let path_col0: SmallVec<[ProjElem; 4]> =
            smallvec::smallvec![ProjElem::Index, ProjElem::ConstIndex(0)];
        let path_col1: SmallVec<[ProjElem; 4]> =
            smallvec::smallvec![ProjElem::Index, ProjElem::ConstIndex(1)];
        let path_cell11: SmallVec<[ProjElem; 4]> =
            smallvec::smallvec![ProjElem::ConstIndex(1), ProjElem::ConstIndex(1)];

        assert_eq!(
            pta_path_meet(&path_row0, &path_col0),
            Some(smallvec::smallvec![ProjElem::ConstIndex(0), ProjElem::ConstIndex(0)])
        );
        assert_eq!(
            pta_path_meet(&path_col0, &path_row0),
            Some(smallvec::smallvec![ProjElem::ConstIndex(0), ProjElem::ConstIndex(0)])
        );
        assert_eq!(pta_path_meet(&path_col0, &path_col1), None);

        let obj_row0 = ExportObjKey { base, path: path_row0.clone() };
        let obj_col0 = ExportObjKey { base, path: path_col0.clone() };
        let obj_col1 = ExportObjKey { base, path: path_col1.clone() };
        let obj_cell11 = ExportObjKey { base, path: path_cell11.clone() };

        let ak_row0 = AliasKey {
            func_id: 0,
            local: 1,
            proj: AliasPath::from_slice(&[AliasProj::ConstIndex(0), AliasProj::Index]),
            site_bb: None,
        };
        let ak_col0 = AliasKey {
            func_id: 0,
            local: 1,
            proj: AliasPath::from_slice(&[AliasProj::Index, AliasProj::ConstIndex(0)]),
            site_bb: None,
        };
        let ak_col1 = AliasKey {
            func_id: 0,
            local: 1,
            proj: AliasPath::from_slice(&[AliasProj::Index, AliasProj::ConstIndex(1)]),
            site_bb: None,
        };
        let ak_cell11 = AliasKey {
            func_id: 0,
            local: 1,
            proj: AliasPath::from_slice(&[AliasProj::ConstIndex(1), AliasProj::ConstIndex(1)]),
            site_bb: None,
        };

        let mut alloc_intern: HashMap<ExportObjKey, u32> = HashMap::new();
        alloc_intern.insert(obj_row0.clone(), 0);
        alloc_intern.insert(obj_col0.clone(), 1);
        alloc_intern.insert(obj_col1.clone(), 2);
        alloc_intern.insert(obj_cell11.clone(), 3);

        let mut out = pn_backend::ir::PointsToIndex::default();
        let bm = |id: u32| {
            let mut b = RoaringBitmap::new();
            b.insert(id);
            b
        };
        out.insert_points_to(ak_row0, bm(0));
        out.insert_points_to(ak_col0, bm(1));
        out.insert_points_to(ak_col1, bm(2));
        out.insert_points_to(ak_cell11, bm(3));

        let exported_records = vec![
            (ak_row0, vec![obj_row0]),
            (ak_col0, vec![obj_col0]),
            (ak_col1, vec![obj_col1]),
        ];
        let mut exported_by_base: FxHashMap<CiBase, Vec<(SmallVec<[ProjElem; 4]>, u32)>> =
            FxHashMap::default();
        exported_by_base.insert(
            base,
            vec![
                (path_row0, 0),
                (path_col0, 1),
                (path_col1, 2),
                (path_cell11, 3),
            ],
        );
        let summary_by_base = FxHashMap::default();

        reconcile_wildcard_and_truncated_bitmaps(
            &exported_records,
            &[],
            &exported_by_base,
            &summary_by_base,
            &mut alloc_intern,
            &mut out,
        );

        let bm_row0 = &out.points_to[&ak_row0];
        let bm_col0 = &out.points_to[&ak_col0];
        let bm_col1 = &out.points_to[&ak_col1];
        let bm_cell11 = &out.points_to[&ak_cell11];

        // Symmetric 2D wildcard overlap: `arr[0][*]` aliases both `arr[*][0]` and `arr[*][1]`.
        assert!(!bm_row0.is_disjoint(bm_col0));
        assert!(!bm_row0.is_disjoint(bm_col1));
        // Disjoint columns `arr[*][0]` and `arr[*][1]` MUST remain strictly disjoint!
        assert!(bm_col0.is_disjoint(bm_col1));
        // Concrete `arr[1][1]` aliases `arr[*][1]` and stays disjoint from `arr[0][*]` and `arr[*][0]`.
        assert!(!bm_col1.is_disjoint(bm_cell11));
        assert!(bm_row0.is_disjoint(bm_cell11));
        assert!(bm_col0.is_disjoint(bm_cell11));
    }

    #[test]
    fn truncated_alias_path_reconciles_with_virtual_depth16_descendant() {
        let base = CiBase::Var { func: 0, base: 7 };
        let path15: SmallVec<[ProjElem; 4]> = (0..15).map(|_| ProjElem::Field(0)).collect();
        let mut path16 = path15.clone();
        path16.push(ProjElem::Field(2));
        let mut other16: SmallVec<[ProjElem; 4]> = (0..15).map(|_| ProjElem::Field(1)).collect();
        other16.push(ProjElem::Field(2));

        let obj15 = ExportObjKey { base, path: path15.clone() };
        let obj16 = ExportObjKey { base, path: path16.clone() };
        let obj_other = ExportObjKey { base, path: other16.clone() };

        let mut ap15 = AliasPath::EMPTY;
        for _ in 0..17 {
            ap15.push(AliasProj::Field(0));
        }
        let ak_trunc = AliasKey {
            func_id: 0,
            local: 7,
            proj: ap15,
            site_bb: None,
        };
        let ak_deep = AliasKey::new(0, 8);
        let ak_other = AliasKey::new(0, 9);

        let mut alloc_intern = HashMap::new();
        alloc_intern.insert(obj15.clone(), 0);
        alloc_intern.insert(obj16, 1);
        alloc_intern.insert(obj_other, 2);

        let mut out = pn_backend::ir::PointsToIndex::default();
        let bm = |id: u32| {
            let mut b = RoaringBitmap::new();
            b.insert(id);
            b
        };
        out.insert_points_to(ak_trunc, bm(0));
        out.insert_points_to(ak_deep, bm(1));
        out.insert_points_to(ak_other, bm(2));

        let mut exported_by_base: FxHashMap<CiBase, Vec<(SmallVec<[ProjElem; 4]>, u32)>> =
            FxHashMap::default();
        exported_by_base.insert(base, vec![(path15, 0), (path16, 1), (other16, 2)]);
        let summary_by_base = FxHashMap::default();

        reconcile_wildcard_and_truncated_bitmaps(
            &[],
            &[(ak_trunc, vec![obj15])],
            &exported_by_base,
            &summary_by_base,
            &mut alloc_intern,
            &mut out,
        );

        assert!(!out.points_to[&ak_trunc].is_disjoint(&out.points_to[&ak_deep]));
        assert!(out.points_to[&ak_trunc].is_disjoint(&out.points_to[&ak_other]));
    }
}
