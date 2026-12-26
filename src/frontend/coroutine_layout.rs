extern crate rustc_abi;
extern crate rustc_middle;
extern crate rustc_span;

use rustc_abi::{FieldIdx, VariantIdx};
use rustc_data_structures::fx::FxHashSet;
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{
    BasicBlock, Body, CoroutineLayout, CoroutineSavedLocal, Place, ProjectionElem, TerminatorKind,
};
use rustc_middle::ty::{GenericArgs, Instance, Ty, TyCtxt, TyKind, TypeVisitableExt, TypingEnv};
use rustc_span::{Span, Symbol};

/// High-bit tag distinguishing a compiler-assigned `CoroutineSavedLocal` index
/// from plain closure/coroutine environment upvar indices (`0, 1, 2, ...`).
pub use pn_ir::COROUTINE_SAVED_FIELD_TAG;

#[inline]
pub const fn encode_saved_local(saved_local: CoroutineSavedLocal) -> u32 {
    COROUTINE_SAVED_FIELD_TAG | saved_local.as_u32()
}

#[inline]
pub const fn decode_saved_local(encoded: u32) -> Option<CoroutineSavedLocal> {
    if (encoded & COROUTINE_SAVED_FIELD_TAG) != 0 {
        Some(CoroutineSavedLocal::from_u32(encoded & !COROUTINE_SAVED_FIELD_TAG))
    } else {
        None
    }
}

/// Resolve `(variant_idx, field_idx)` on a `TyKind::Coroutine(cid, coro_args)`
/// place to its canonical `COROUTINE_SAVED_FIELD_TAG | saved_local` field key.
///
/// Using `CoroutineSavedLocal` (instead of variant-local field index) keeps
/// distinct saved locals disjoint across suspend points while unifying a saved
/// local that appears at different field indices in different suspend variants.
pub fn resolve_coroutine_saved_field<'tcx>(
    tcx: TyCtxt<'tcx>,
    cid: DefId,
    coro_args: GenericArgs<'tcx>,
    v_idx: VariantIdx,
    f: FieldIdx,
) -> Option<u32> {
    let layout = if !coro_args.has_non_region_param() {
        tcx.coroutine_layout(cid, coro_args).ok().or_else(|| {
            tcx.is_mir_available(cid)
                .then(|| tcx.optimized_mir(cid).coroutine_layout_raw())
                .flatten()
        })
    } else {
        tcx.is_mir_available(cid)
            .then(|| tcx.optimized_mir(cid).coroutine_layout_raw())
            .flatten()
    }?;
    let &saved_local = layout.variant_fields.get(v_idx)?.get(f)?;
    Some(encode_saved_local(saved_local))
}

#[derive(Clone, Debug)]
pub enum CoroutinePlaceSlot<'tcx> {
    SavedLocal {
        saved_local: CoroutineSavedLocal,
        variant_idx: VariantIdx,
        field_idx: FieldIdx,
        ty: Ty<'tcx>,
        var_name: Option<Symbol>,
        span: Span,
    },
    Upvar {
        upvar_idx: u32,
        ty: Ty<'tcx>,
    },
}

pub struct CoroutineLayoutResolver<'tcx> {
    pub tcx: TyCtxt<'tcx>,
    pub def_id: DefId,
    pub instance: Instance<'tcx>,
    pub typing_env: TypingEnv<'tcx>,
    pub coro_args: GenericArgs<'tcx>,
    pub layout: &'tcx CoroutineLayout<'tcx>,
    pub upvar_tys: Vec<Ty<'tcx>>,
}

impl<'tcx> CoroutineLayoutResolver<'tcx> {
    pub fn new(tcx: TyCtxt<'tcx>, instance: Instance<'tcx>, body: &Body<'tcx>) -> Option<Self> {
        let def_id = instance.def_id();
        if !tcx.is_coroutine(def_id) || instance.args.has_non_region_param() {
            return None;
        }
        let typing_env = TypingEnv::post_analysis_no_rigid_aliases(tcx, def_id);

        // Extract coroutine def_id & GenericArgs from the self state argument (`_1`),
        // peeling `Pin<T>` and `&`/`&mut`/raw pointers to reach `TyKind::Coroutine`.
        let mut coro_info = None;
        if let Some(arg1) = body.local_decls.get(rustc_middle::mir::Local::from_usize(1)) {
            let norm_ty = crate::util::safe_instantiate_mir_ty(tcx, instance, typing_env, arg1.ty);
            coro_info = peel_to_coroutine(tcx, norm_ty);
        }

        let (cid, coro_args) = coro_info.unwrap_or((def_id, instance.args));
        if coro_args.has_non_region_param() {
            return None;
        }
        let layout = tcx
            .coroutine_layout(cid, coro_args)
            .ok()
            .or_else(|| tcx.optimized_mir(cid).coroutine_layout_raw())?;

        let upvar_tys = if tcx.is_coroutine(cid) && !coro_args.is_empty() {
            coro_args
                .as_coroutine()
                .upvar_tys()
                .into_iter()
                .map(|uty| crate::util::safe_instantiate_mir_ty(tcx, instance, typing_env, uty))
                .collect()
        } else {
            Vec::new()
        };

        Some(Self {
            tcx,
            def_id: cid,
            instance,
            typing_env,
            coro_args,
            layout,
            upvar_tys,
        })
    }

    pub fn resolve_place(&self, place: &Place<'tcx>) -> Option<CoroutinePlaceSlot<'tcx>> {
        let mut current_variant: Option<VariantIdx> = None;
        let mut seen_deref = false;
        let mut upvar_candidate: Option<u32> = None;

        for elem in place.projection.iter() {
            match elem {
                ProjectionElem::Deref => {
                    seen_deref = true;
                }
                ProjectionElem::Downcast(_, v) => {
                    current_variant = Some(v);
                }
                ProjectionElem::Field(f, _) => {
                    if seen_deref && let Some(variant_idx) = current_variant {
                        let fields = self.layout.variant_fields.get(variant_idx)?;
                        let &saved_local = fields.get(f)?;
                        let saved_ty = self.layout.field_tys.get(saved_local)?;
                        let norm_ty = crate::util::safe_instantiate_mir_ty(
                            self.tcx,
                            self.instance,
                            self.typing_env,
                            saved_ty.ty,
                        );
                        return Some(CoroutinePlaceSlot::SavedLocal {
                            saved_local,
                            variant_idx,
                            field_idx: f,
                            ty: norm_ty,
                            var_name: saved_ty.debuginfo_name,
                            span: saved_ty.source_info.span,
                        });
                    }
                    if seen_deref && place.local.as_usize() == 1 && upvar_candidate.is_none() {
                        upvar_candidate = Some(f.as_u32());
                    }
                }
                _ => {}
            }
        }

        if let Some(upvar_idx) = upvar_candidate {
            if let Some(&uty) = self.upvar_tys.get(upvar_idx as usize) {
                return Some(CoroutinePlaceSlot::Upvar {
                    upvar_idx,
                    ty: uty,
                });
            }
        }
        None
    }

    pub fn canonical_field(&self, place: &Place<'tcx>) -> Option<u32> {
        match self.resolve_place(place) {
            Some(CoroutinePlaceSlot::SavedLocal { saved_local, .. }) => {
                Some(encode_saved_local(saved_local))
            }
            Some(CoroutinePlaceSlot::Upvar { upvar_idx, .. }) => Some(upvar_idx),
            None => place.projection.iter().rev().find_map(|elem| match elem {
                ProjectionElem::Field(f, _) => Some(f.as_u32()),
                _ => None,
            }),
        }
    }

    pub fn saved_local_meta(
        &self,
        saved_local: CoroutineSavedLocal,
    ) -> Option<(Ty<'tcx>, Option<Symbol>, Span)> {
        let entry = self.layout.field_tys.get(saved_local)?;
        let ty = crate::util::safe_instantiate_mir_ty(
            self.tcx,
            self.instance,
            self.typing_env,
            entry.ty,
        );
        Some((ty, entry.debuginfo_name, entry.source_info.span))
    }

    pub fn iter_saved_locals(
        &self,
    ) -> impl Iterator<Item = (CoroutineSavedLocal, Ty<'tcx>, Option<Symbol>, Span)> + '_ {
        self.layout.field_tys.iter_enumerated().map(|(sl, entry)| {
            let ty = crate::util::safe_instantiate_mir_ty(
                self.tcx,
                self.instance,
                self.typing_env,
                entry.ty,
            );
            (sl, ty, entry.debuginfo_name, entry.source_info.span)
        })
    }

    pub fn variant_saved_locals(&self, variant: VariantIdx) -> Option<&[CoroutineSavedLocal]> {
        self.layout
            .variant_fields
            .get(variant)
            .map(|fields| fields.raw.as_slice())
    }

    /// Collect saved locals dropped (or live) for each suspend variant (`variant_idx >= 3`),
    /// inspecting both the compiler-generated `coroutine_drop()` shim and `layout.variant_fields`.
    pub fn collect_variant_drop_saved_locals(&self) -> Vec<(VariantIdx, Vec<CoroutineSavedLocal>)> {
        use std::collections::{BTreeMap, VecDeque};

        let mut per_variant: BTreeMap<VariantIdx, Vec<CoroutineSavedLocal>> = BTreeMap::new();

        // 1. Seed from `layout.variant_fields` for every suspend variant (>= 3).
        for (v_idx, fields) in self.layout.variant_fields.iter_enumerated() {
            if v_idx.as_usize() < 3 {
                continue;
            }
            let entry = per_variant.entry(v_idx).or_default();
            for &sl in fields {
                if !entry.contains(&sl) {
                    entry.push(sl);
                }
            }
        }

        // 2. Also walk `body.coroutine_drop()` shim if present to catch any drop-ladder
        //    saved locals reached during mid-suspend cancellation.
        let body = self.tcx.optimized_mir(self.def_id);
        if let Some(drop_body) = body.coroutine_drop() {
            let mut cur_bb = BasicBlock::from_usize(0);
            let mut switch_targets = None;
            for _ in 0..4 {
                match &drop_body.basic_blocks[cur_bb].terminator.kind {
                    TerminatorKind::SwitchInt { targets, .. } => {
                        switch_targets = Some(targets);
                        break;
                    }
                    TerminatorKind::Goto { target, .. } => {
                        cur_bb = *target;
                    }
                    _ => break,
                }
            }

            if let Some(targets) = switch_targets {
                for (val, start_bb) in targets.iter() {
                    if val < 3 {
                        continue;
                    }
                    let v_idx = VariantIdx::from_usize(val as usize);
                    let entry = per_variant.entry(v_idx).or_default();
                    let mut visited = FxHashSet::default();
                    let mut queue = VecDeque::new();
                    if visited.insert(start_bb) {
                        queue.push_back(start_bb);
                    }
                    while let Some(bb) = queue.pop_front() {
                        let bdata = &drop_body.basic_blocks[bb];
                        if bdata.is_cleanup {
                            continue;
                        }
                        match &bdata.terminator.kind {
                            TerminatorKind::Drop { place, .. } => {
                                if let Some(CoroutinePlaceSlot::SavedLocal { saved_local, .. }) =
                                    self.resolve_place(place)
                                {
                                    if !entry.contains(&saved_local) {
                                        entry.push(saved_local);
                                    }
                                }
                            }
                            TerminatorKind::Call { func, args, .. } => {
                                if let Some((callee_def, _)) = func.const_fn_def()
                                    && self.tcx.def_path_str(callee_def).contains("::drop")
                                    && let Some(place) = args.first().and_then(|a| a.node.place())
                                    && let Some(CoroutinePlaceSlot::SavedLocal {
                                        saved_local, ..
                                    }) = self.resolve_place(&place)
                                {
                                    if !entry.contains(&saved_local) {
                                        entry.push(saved_local);
                                    }
                                }
                            }
                            _ => {}
                        }
                        for succ in bdata.terminator.successors() {
                            if !drop_body.basic_blocks[succ].is_cleanup && visited.insert(succ) {
                                queue.push_back(succ);
                            }
                        }
                    }
                }
            }
        }

        per_variant.into_iter().collect()
    }
}

fn peel_to_coroutine<'tcx>(
    tcx: TyCtxt<'tcx>,
    mut ty: Ty<'tcx>,
) -> Option<(DefId, GenericArgs<'tcx>)> {
    for _ in 0..8 {
        match *ty.kind() {
            TyKind::Coroutine(def_id, args) => return Some((def_id, args)),
            TyKind::Ref(_, inner, _) | TyKind::RawPtr(inner, _) => {
                ty = inner;
            }
            TyKind::Adt(adt, args) if tcx.def_path_str(adt.did()).ends_with("::Pin") => {
                if let Some(inner) = args.types().next() {
                    ty = inner;
                } else {
                    break;
                }
            }
            _ => break,
        }
    }
    None
}
