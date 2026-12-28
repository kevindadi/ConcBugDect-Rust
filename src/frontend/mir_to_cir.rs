//! Stage 1 translation: Rust MIR -> compiler-independent Concurrency IR (`CirProgram`).
//!
//! # MIR Lowering Contract
//! - **Entry requirement**: Only executable targets with `tcx.entry_fn(())` (`fn main` or
//!   `--example`) are lowered. Standalone library crates and `--test` harnesses are skipped.
//! - **`TerminatorKind` mapping**:
//!   - `Goto` -> `CirTerminator::Goto`
//!   - `SwitchInt` -> `CirTerminator::Switch` (with optional bool/enum `predicate_guard`;
//!     `Option::None`/`Result::Err` arms of channel receives are lifted to `ChannelRecv::eof_target`)
//!   - `Return` -> `CirTerminator::Return` (or `is_poll_pending = true` + `suspend_resume_bb`
//!     inside `async` coroutines)
//!   - `Drop` -> `LockRelease` | `SemaphoreRelease` | `ChannelClose` | `DropGlueCall` | `Drop`
//!   - `Call` -> priority-dispatched to `Panic`, lock/semaphore/condvar/notify/barrier/once/
//!     channel/atomic/spawn/join/`AsyncCombinator`/`AsyncTimerWait`/`AsyncTimeout`/
//!     `CancelUnsafeOp`/`BlockingSyscall`/`DropGlueCall`, or general `Call` (including direct
//!     `tokio::sync::oneshot::Receiver::await` lowering in `::poll` without double-emitting
//!     async `mpsc::send`/`recv`)
//!   - `UnwindResume` -> `Unwind`; `UnwindTerminate` -> `Panic { unwind: None }`;
//!     `CoroutineDrop` -> `CoroutineDrop`
//!   - `Assert` / `FalseEdge` / `FalseUnwind` / `Yield` / `InlineAsm` -> `Fallthrough`
//!     (assertion unwind edges, generator yield/drop targets, and asm side effects are abstracted)
//!   - `Unreachable` / `TailCall` -> `Terminal`
//! - **`StatementKind` mapping**:
//!   - `Assign` -> copy/ref/future-origin tracking, enum-unpacked sync lock-guard materialization
//!     (`if let Ok(g) = m.lock()`, `match`, `m.lock()?`, `try_lock()`, splitting synthetic CIR
//!     blocks when needed so post-acquire ops execute inside the critical section),
//!     `SharedMemRecognizerRegistry` -> `CirStmtOp::SharedMemAccess` (preserving projections and
//!     SSA basic-block tags), and bool/enum/coroutine-bool predicate tracking ->
//!     `CirStmtOp::PredicateAssign`
//!   - `SetDiscriminant` -> lazy enum `PredicateAssign` and `Poll::Pending` detection
//!   - All other statements (`StorageLive`/`Dead`, `FakeRead`, `Retag`, `Nop`, etc.) are no-ops.
//!
//! # Explicit Approximation Boundaries
//! - Sequentially consistent (SC) interleavings only (no hardware weak-memory store buffers).
//! - Non-predicate `SwitchInt` branches and loop counts are abstracted non-deterministically;
//!   pure arithmetic loops are cut under default `CycleRetentionPolicy::ResourceTouching`.
//! - MIR `unwind`, `panic`, and `cleanup` blocks are filtered out strictly during MIR -> CIR
//!   lowering (preserving original MIR `bb_id`s on surviving blocks so PTA and CIR share the
//!   exact same unmodified MIR without pre-optimization).
//! - Structural well-formedness is verified by `pn_backend::ir::validate_cir` (`CIR001`–`CIR006`) and
//!   white-box MIR conformance tests in `tests/mir_to_net.rs`.

extern crate rustc_abi;
extern crate rustc_data_structures;
extern crate rustc_hir;
extern crate rustc_middle;
extern crate rustc_span;

use std::collections::VecDeque;
use std::sync::Arc;

use pn_backend::ir::{
    AliasKey, ApproximationWarning, AtomicOpKind, AtomicOrd, ChannelEndpoint, ChannelKind,
    CirBlock, CirCoroutineDropVariant, CirDropRelease, CirFunc, CirLocal, CirProgram,
    CirSelectBranch, CirStmtOp, CirTerminator, DiagnosticDb, FileId, FutureAcquireKind, LockKind,
    PrimitiveLocalTag, SourceAnchor, SourceAnchorId, SpawnKind, Spur,
};
use rustc_data_structures::fx::{FxHashMap, FxHashSet};
use rustc_hir::def_id::DefId;
use rustc_middle::mir::interpret::GlobalAlloc;
use rustc_middle::mir::{
    AggregateKind, BasicBlock, Body, BorrowKind, Const, ConstValue, Local, Operand, Place,
    PlaceRef, ProjectionElem, RETURN_PLACE, RawPtrKind, Rvalue, StatementKind, TerminatorKind,
    UnOp, VarDebugInfoContents,
};
use rustc_middle::ty::{
    self, Instance, InstanceKind, TyCtxt, TyKind, TypeVisitableExt, TypingEnv,
};
use rustc_span::{BytePos, Span};

use crate::config::CycleRetentionPolicy;
use crate::frontend::api_regex::{ChannelCtorKind, ChannelEndpointFamily, KeyApiRegex};
use crate::frontend::blocking::{
    BlockingCollector, CondVarId, LockGuardId, LockGuardTy, is_builtin_sync_lock_acquire,
    is_guard_wrapper_forward,
};
use crate::frontend::callgraph::{
    CallGraph, CallGraphNode, InstanceId, ThreadControlKind, classify_async_join_by_ty,
    classify_thread_control, collect_custom_drop_defs_matching,
};
use crate::frontend::coroutine_layout::{
    CoroutineLayoutResolver, CoroutinePlaceSlot, decode_saved_local, encode_saved_local,
};
use crate::frontend::crate_scope::{CrateExpansionPolicy, should_ignore_function};
use crate::frontend::mir_utils::{AtomicApi, atomic_api_from_name, place_to_alias_path};
use crate::memory::alias_engine::AliasEngine;
use crate::memory::pointsto::AliasId;
use crate::memory::pta::builder::{compute_const_usize_locals, compute_ssa_eligible_locals};
use crate::options::Options;
use crate::util::{format_name, has_pn_attribute};

/// Extract compiler-independent `CirProgram` + `DiagnosticDb` from the monomorphized CallGraph.
pub fn extract_mir_cir<'tcx>(
    tcx: TyCtxt<'tcx>,
    callgraph: &CallGraph<'tcx>,
    alias_engine: &mut AliasEngine<'tcx>,
    options: &Options,
    key_api_regex: &KeyApiRegex,
    expansion_policy: &CrateExpansionPolicy,
) -> (CirProgram, DiagnosticDb) {
    let mut db = DiagnosticDb::new();

    // Build lookup maps between InstanceId/DefId and numeric func_id (`InstanceId::index() as u32`).
    let mut inst_by_func_id: FxHashMap<u32, Instance<'tcx>> = FxHashMap::default();
    for (idx, node) in callgraph.node_references_manual() {
        inst_by_func_id.insert(idx.index() as u32, *node.instance());
    }

    let reachable =
        compute_reachable_instances(tcx, callgraph, options, key_api_regex, expansion_policy);
    let detected_channel_bounds = detect_mpsc_bound(
        tcx,
        callgraph,
        reachable.as_ref(),
        key_api_regex,
        expansion_policy,
    );

    // Collect only functions that actually produce translated MIR bodies so external/WithoutBody
    // callees (e.g. `std::thread::scope`) do not mask higher-order closure arguments.
    let mut func_id_by_def: FxHashMap<DefId, u32> = FxHashMap::default();
    let mut seen_defs: FxHashSet<DefId> = FxHashSet::default();
    let mut translated_nodes: Vec<(InstanceId, Instance<'tcx>)> = Vec::new();
    for (node_idx, node) in callgraph.node_references_manual() {
        if let Some(ref set) = reachable {
            if !set.contains(&node_idx) {
                continue;
            }
        }
        let instance = *node.instance();
        let def_id = instance.def_id();
        if !matches!(instance.def, InstanceKind::Item(_))
            || instance.args.has_non_region_param()
            || !tcx.is_mir_available(def_id)
        {
            continue;
        }
        let fn_name_fmt = format_name(def_id);
        if !expansion_policy.allows_def_for_cir(tcx, def_id)
            || should_ignore_function(&fn_name_fmt)
        {
            continue;
        }
        if !seen_defs.insert(def_id) {
            continue;
        }
        let body = tcx.instance_mir(instance.def);
        if body.source.promoted.is_some() {
            continue;
        }
        func_id_by_def.entry(def_id).or_insert(node_idx.index() as u32);
        translated_nodes.push((node_idx, instance));
    }

    let entry_def_id = tcx.entry_fn(()).map(|(id, _)| id);
    let entry_func = entry_def_id.and_then(|d| func_id_by_def.get(&d).copied());

    let mut funcs = Vec::new();
    let mut all_alias_keys: Vec<AliasKey> = Vec::new();
    let mut shared_mem_alias_keys: FxHashSet<AliasKey> = FxHashSet::default();
    let mut embedded_specs: Vec<(Spur, String, SourceAnchorId)> = Vec::new();

    for (node_idx, instance) in translated_nodes {
        let def_id = instance.def_id();
        let body = tcx.instance_mir(instance.def);

        // Extract optional #[pn::spec("...")] / #[pn::pn_spec("...")] attributes on this function.
        for val in crate::util::extract_pn_attr_str(tcx, def_id, "spec")
            .into_iter()
            .chain(crate::util::extract_pn_attr_str(tcx, def_id, "pn_spec"))
        {
            let sym = db.intern(&tcx.def_path_str(def_id));
            let anchor = intern_span(tcx, &mut db, def_id, body.span, None);
            embedded_specs.push((sym, val, anchor));
        }

        let func_id = node_idx.index() as u32;
        let cir_func = extract_single_func(
            tcx,
            callgraph,
            &func_id_by_def,
            node_idx,
            func_id,
            instance,
            body,
            entry_def_id == Some(def_id),
            detected_channel_bounds,
            options.config.effective_cycle_policy(),
            key_api_regex,
            expansion_policy,
            &mut db,
            &mut all_alias_keys,
            &mut shared_mem_alias_keys,
        );
        funcs.push(cir_func);
    }

    let pts = alias_engine.export_points_to_index(
        &all_alias_keys,
        &shared_mem_alias_keys,
        &inst_by_func_id,
    );

    let current_crate_name = tcx
        .crate_name(rustc_hir::def_id::LOCAL_CRATE)
        .to_string();
    let cir_crate_name = if options.targets_current_crate(&current_crate_name) {
        options.crate_name.clone()
    } else {
        current_crate_name
    };

    let prog = CirProgram {
        crate_name: cir_crate_name,
        entry_func,
        funcs,
        pts,
        embedded_specs,
    };
    (prog, db)
}

trait CallGraphExt<'tcx> {
    fn node_references_manual(&self) -> Vec<(InstanceId, &CallGraphNode<'tcx>)>;
}

impl<'tcx> CallGraphExt<'tcx> for CallGraph<'tcx> {
    fn node_references_manual(&self) -> Vec<(InstanceId, &CallGraphNode<'tcx>)> {
        self.graph
            .node_indices()
            .filter_map(|idx| self.graph.node_weight(idx).map(|w| (idx, w)))
            .collect()
    }
}

fn compute_reachable_instances<'tcx>(
    tcx: TyCtxt<'tcx>,
    callgraph: &CallGraph<'tcx>,
    options: &Options,
    key_api_regex: &KeyApiRegex,
    expansion_policy: &CrateExpansionPolicy,
) -> Option<FxHashSet<InstanceId>> {
    if !options.config.entry_reachable {
        return None;
    }
    let (main_func, _) = tcx.entry_fn(())?;
    let mut reachable = callgraph.reachable_from_entry(tcx, main_func);

    if options.config.translate_concurrent_roots {
        let mut roots = FxHashSet::default();
        for (inst_id, node) in callgraph.node_references_manual() {
            let CallGraphNode::WithBody(instance) = node else {
                continue;
            };
            if !instance.def_id().is_local() {
                continue;
            }
            let body = tcx.instance_mir(instance.def);
            let mut blocking = BlockingCollector::new(
                inst_id,
                instance,
                body,
                tcx,
                key_api_regex,
                expansion_policy,
            );
            blocking.analyze();
            if !blocking.lockguards.is_empty() || !blocking.condvars.is_empty() {
                roots.insert(inst_id);
                continue;
            }
            if body_uses_concurrency_apis(tcx, body, key_api_regex) {
                roots.insert(inst_id);
            }
        }
        let from_roots = callgraph.reachable_from_roots(roots.into_iter());
        reachable.extend(from_roots);
    }
    Some(reachable)
}

fn body_uses_concurrency_apis<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    key_api_regex: &KeyApiRegex,
) -> bool {
    for decl in &body.local_decls {
        let ty_str = format!("{:?}", decl.ty);
        if key_api_regex.is_concurrent_root_type(&ty_str) {
            return true;
        }
    }
    for bb in body.basic_blocks.iter() {
        let term = &bb.terminator;
        if let TerminatorKind::Call { func, .. } = &term.kind {
            if let Some((def_id, _)) = func.const_fn_def() {
                let path = tcx.def_path_str(def_id);
                if key_api_regex.is_concurrent_root_call(&path) {
                    return true;
                }
            }
        }
    }
    false
}

#[derive(Clone, Copy, Debug, Default)]
struct DetectedChannelBounds {
    tokio_mpsc: Option<u16>,
    std_sync: Option<u16>,
    has_std_unbounded: bool,
}

fn detect_mpsc_bound<'tcx>(
    tcx: TyCtxt<'tcx>,
    callgraph: &CallGraph<'tcx>,
    reachable: Option<&FxHashSet<InstanceId>>,
    key_api_regex: &KeyApiRegex,
    expansion_policy: &CrateExpansionPolicy,
) -> DetectedChannelBounds {
    let mut bounds = DetectedChannelBounds::default();
    for (node_idx, node) in callgraph.node_references_manual() {
        if let Some(set) = reachable
            && !set.contains(&node_idx)
        {
            continue;
        }
        let inst = *node.instance();
        let def_id = inst.def_id();
        if !matches!(inst.def, InstanceKind::Item(_))
            || inst.args.has_non_region_param()
            || !tcx.is_mir_available(def_id)
            || !expansion_policy.allows_def_for_cir(tcx, def_id)
        {
            continue;
        }
        let body = tcx.instance_mir(inst.def);
        for bb in body.basic_blocks.iter() {
            if let TerminatorKind::Call { func, args, .. } = &bb.terminator.kind
                && let Some((cdef, _)) = func.const_fn_def()
            {
                let p = tcx.def_path_str(cdef);
                let Some(ctor_kind) = key_api_regex.classify_channel_constructor(&p) else {
                    continue;
                };
                match ctor_kind {
                    ChannelCtorKind::StdMpscUnbounded => {
                        bounds.has_std_unbounded = true;
                    }
                    ChannelCtorKind::StdSyncChannel | ChannelCtorKind::TokioMpscBounded => {
                        if let Some(arg) = args.first()
                            && let Operand::Constant(c) = &arg.node
                            && let Some(s) = c.const_.try_to_scalar_int()
                        {
                            let raw = u16::try_from(s.to_bits(s.size())).unwrap_or(u16::MAX);
                            if ctor_kind == ChannelCtorKind::StdSyncChannel {
                                // Preserve capacity 0 for synchronous rendezvous channels.
                                bounds.std_sync.get_or_insert(raw);
                            } else {
                                // Tokio panics on capacity 0 so clamp only Tokio channels.
                                bounds.tokio_mpsc.get_or_insert(raw.max(1));
                            }
                        }
                    }
                }
            }
        }
    }
    bounds
}

fn intern_span<'tcx>(
    tcx: TyCtxt<'tcx>,
    db: &mut DiagnosticDb,
    enclosing_def: DefId,
    span: Span,
    var_name: Option<Spur>,
) -> SourceAnchorId {
    let sm = tcx.sess.source_map();
    let callsite_span = span.source_callsite();
    let macro_callsite = if callsite_span != span {
        Some(intern_span(tcx, db, enclosing_def, callsite_span, None))
    } else {
        None
    };

    let lo = sm.lookup_char_pos(span.lo());
    let hi = sm.lookup_char_pos(span.hi());
    let sf = &lo.file;
    let file_name = sf.name.prefer_remapped_unconditionally().to_string();
    let src_opt = sf.src.as_ref().map(|s| Arc::from(s.as_str()));
    let file_id: FileId = db.register_file(&file_name, src_opt);
    let rel_lo = span.lo().0.saturating_sub(sf.start_pos.0);
    let rel_hi = span.hi().0.saturating_sub(sf.start_pos.0);
    let enclosing_fn = db.intern(&tcx.def_path_str(enclosing_def));
    let _ = BytePos(0);

    db.add_anchor(SourceAnchor {
        file: file_id,
        byte_start: rel_lo,
        byte_end: rel_hi,
        start_line: lo.line as u32,
        start_col: (lo.col.0 + 1) as u32,
        end_line: hi.line as u32,
        end_col: (hi.col.0 + 1) as u32,
        enclosing_fn,
        var_name,
        macro_callsite,
        macro_name: None,
    })
}

type PlaceSlot = (Local, Option<u32>, Option<u32>);

fn canonical_place_field<'tcx>(
    coro_layout: Option<&CoroutineLayoutResolver<'tcx>>,
    body: &Body<'tcx>,
    place: &Place<'tcx>,
) -> Option<u32> {
    if let Some(cl) = coro_layout
        && let Some(field) = cl.canonical_field(body, place)
    {
        return Some(field);
    }
    place_field(place)
}

fn canonical_place_slot<'tcx>(
    coro_layout: Option<&CoroutineLayoutResolver<'tcx>>,
    body: &Body<'tcx>,
    place: &Place<'tcx>,
) -> PlaceSlot {
    if let Some(cl) = coro_layout {
        match cl.resolve_place(body, place) {
            Some(CoroutinePlaceSlot::SavedLocal { saved_local, .. }) => {
                return (place.local, None, Some(encode_saved_local(saved_local)));
            }
            Some(CoroutinePlaceSlot::Upvar { upvar_idx, .. }) => {
                return (place.local, None, Some(upvar_idx));
            }
            None => {}
        }
    }
    place_slot(place)
}

fn place_slot<'tcx>(place: &Place<'tcx>) -> PlaceSlot {
    let mut downcast = None;
    let mut field = None;
    for elem in place.projection.iter() {
        match elem {
            ProjectionElem::Downcast(_, v) => downcast = Some(v.as_u32()),
            ProjectionElem::Field(f, _) => {
                field = Some(f.as_u32());
            }
            _ => {}
        }
    }
    (place.local, downcast, field)
}

#[derive(Clone, Debug)]
struct FutureState {
    kind: FutureAcquireKind,
    receiver: AliasKey,
    pair_key: Option<Spur>,
    duration_ns: Option<u64>,
    barrier_parties: Option<u16>,
    inner_func: Option<u32>,
}

#[allow(clippy::too_many_arguments)]
fn extract_single_func<'tcx>(
    tcx: TyCtxt<'tcx>,
    callgraph: &CallGraph<'tcx>,
    func_id_by_def: &FxHashMap<DefId, u32>,
    instance_id: InstanceId,
    func_id: u32,
    instance: Instance<'tcx>,
    body: &'tcx Body<'tcx>,
    is_entry: bool,
    detected_channel_bounds: DetectedChannelBounds,
    cycle_policy: CycleRetentionPolicy,
    key_api_regex: &KeyApiRegex,
    expansion_policy: &CrateExpansionPolicy,
    db: &mut DiagnosticDb,
    all_alias_keys: &mut Vec<AliasKey>,
    shared_mem_alias_keys: &mut FxHashSet<AliasKey>,
) -> CirFunc {
    let def_id = instance.def_id();
    let def_path = db.intern(&tcx.def_path_str(def_id));
    let is_coroutine = tcx.is_coroutine(def_id);
    let typing_env = TypingEnv::post_analysis_no_rigid_aliases(tcx, def_id);
    let ssa_eligible_locals = compute_ssa_eligible_locals(tcx, body, instance, typing_env);
    let const_usize_locals = compute_const_usize_locals(tcx, body, typing_env);

    // Map local -> source variable name from MIR debug info.
    let mut local_var_names: FxHashMap<Local, Spur> = FxHashMap::default();
    for vdi in &body.var_debug_info {
        if let VarDebugInfoContents::Place(place) = vdi.value {
            if place.projection.is_empty() {
                let sym = db.intern(vdi.name.as_str());
                local_var_names.entry(place.local).or_insert(sym);
            }
        }
    }

    // Collect sync blocking primitives via existing proven BlockingCollector.
    let mut blocking = BlockingCollector::new(
        instance_id,
        &instance,
        body,
        tcx,
        key_api_regex,
        expansion_policy,
    );
    blocking.analyze();

    // Track local copies/refs for JoinHandle Vecs and receiver/future/guard forwarding.
    let mut local_ref_source: FxHashMap<Local, Local> = FxHashMap::default();
    let mut local_ref_place_slot: FxHashMap<Local, PlaceSlot> = FxHashMap::default();
    let mut local_copy_source: FxHashMap<Local, (Local, Option<u32>)> = FxHashMap::default();
    let mut select_out_discr_locals: FxHashSet<Local> = FxHashSet::default();
    let mut future_origins: FxHashMap<PlaceSlot, FutureState> = FxHashMap::default();
    let mut local_u64_const: FxHashMap<Local, u64> = FxHashMap::default();
    let mut semaphore_init_permits: FxHashMap<Local, u16> = FxHashMap::default();
    let mut barrier_init_parties: FxHashMap<Local, u16> = FxHashMap::default();
    let mut condvar_wait_slots: FxHashSet<(Local, Option<u32>)> = FxHashSet::default();
    let mut local_duration_ns: FxHashMap<Local, u64> = FxHashMap::default();
    let mut interval_period_ns: FxHashMap<PlaceSlot, u64> = FxHashMap::default();
    let mut interval_ticks_seen: FxHashMap<PlaceSlot, u32> = FxHashMap::default();
    let mut interval_tick_site_ord: FxHashMap<(PlaceSlot, BasicBlock), u32> = FxHashMap::default();
    let mut tuple_branch_durations: FxHashMap<PlaceSlot, Vec<Option<u64>>> = FxHashMap::default();
    let mut tuple_branch_barriers: FxHashMap<PlaceSlot, Vec<Option<(AliasKey, u16)>>> =
        FxHashMap::default();
    let mut closure_tuple_upvar: FxHashMap<Local, PlaceSlot> = FxHashMap::default();
    let mut joinhandle_vec_locals: FxHashSet<Local> = FxHashSet::default();
    let mut vec_alias_source: FxHashMap<Local, Local> = FxHashMap::default();
    let mut iter_vec_source: FxHashMap<Local, Local> = FxHashMap::default();
    let mut option_vec_source: FxHashMap<Local, Local> = FxHashMap::default();
    let mut handle_vec_source: FxHashMap<Local, Local> = FxHashMap::default();
    let mut pushed_handle_to_vec: FxHashMap<Local, u32> = FxHashMap::default();
    // Map poll destination local -> canonical guard/permit slot + all alias slots along move/copy chain.
    let mut poll_dest_to_guards: FxHashMap<Local, Vec<(Local, Option<u32>)>> = FxHashMap::default();
    let mut guard_canonical_slot: FxHashMap<(Local, Option<u32>), (Local, Option<u32>)> =
        FxHashMap::default();
    let mut known_tokio_guard_slots: FxHashSet<(Local, Option<u32>)> = FxHashSet::default();
    let mut known_sem_permit_slots: FxHashSet<(Local, Option<u32>)> = FxHashSet::default();
    let mut dropped_guard_slots: FxHashSet<(Local, Option<u32>)> = FxHashSet::default();

    // Detect JoinHandle Vecs and primitive types on local_decls.
    let mut cir_locals: Vec<CirLocal> = Vec::with_capacity(body.local_decls.len());
    let mut raw_ptr_locals: FxHashSet<Local> = FxHashSet::default();
    let mut interior_mut_shared_locals: FxHashSet<Local> = FxHashSet::default();
    let mut channel_pair_by_local: FxHashMap<Local, Spur> = FxHashMap::default();
    let mut tokio_guards: FxHashMap<(Local, Option<u32>), (LockKind, AliasKey)> =
        FxHashMap::default();
    let mut sem_permits: FxHashMap<(Local, Option<u32>), (u16, AliasKey)> = FxHashMap::default();

    for (local, decl) in body.local_decls.iter_enumerated() {
        let ty = crate::util::safe_instantiate_mir_ty(tcx, instance, typing_env, decl.ty);
        let ty_debug = format!("{ty:?}");
        let ty_str = db.intern(&ty_debug);
        let var_name = local_var_names.get(&local).copied();
        let anchor = intern_span(tcx, db, def_id, decl.source_info.span, var_name);

        if ty_debug.contains("Vec") && ty_debug.contains("JoinHandle") {
            joinhandle_vec_locals.insert(local);
        }

        let mut tag = None;
        let guard_id = LockGuardId::new(instance_id, local);
        if let Some(info) = blocking.lockguards.get(&guard_id) {
            let kind = map_sync_lock_kind(&info.lockguard_ty);
            let receiver = blocking.lock_objects.get(&guard_id).map(|a| to_alias_key(*a));
            if let Some(rk) = receiver {
                all_alias_keys.push(rk);
            } else {
                all_alias_keys.push(AliasKey::new(func_id, local.as_u32()));
            }
            tag = Some(PrimitiveLocalTag::LockGuard {
                kind,
                receiver,
                field: None,
            });
        } else if blocking
            .condvars
            .contains_key(&CondVarId::new(instance_id, local))
        {
            all_alias_keys.push(AliasKey::new(func_id, local.as_u32()));
            tag = Some(PrimitiveLocalTag::Condvar);
        } else if let Some(ch_tag) = classify_channel_local(
            tcx,
            db,
            peel_refs(ty),
            detected_channel_bounds,
            key_api_regex,
        ) {
            if let PrimitiveLocalTag::ChannelEndpoint { pair_key, .. } = &ch_tag {
                channel_pair_by_local.insert(local, *pair_key);
            }
            all_alias_keys.push(AliasKey::new(func_id, local.as_u32()));
            tag = Some(ch_tag);
        } else if is_tokio_notify_ty(tcx, peel_refs(ty), key_api_regex) {
            all_alias_keys.push(AliasKey::new(func_id, local.as_u32()));
            tag = Some(PrimitiveLocalTag::TokioNotify);
        } else if is_tokio_semaphore_ty(tcx, peel_refs(ty), key_api_regex) {
            all_alias_keys.push(AliasKey::new(func_id, local.as_u32()));
            tag = Some(PrimitiveLocalTag::Semaphore {
                initial_permits: None,
            });
        } else if is_barrier_ty(tcx, peel_refs(ty), key_api_regex) {
            all_alias_keys.push(AliasKey::new(func_id, local.as_u32()));
            tag = Some(PrimitiveLocalTag::Barrier { parties: None });
        } else if is_once_ty(tcx, peel_refs(ty), key_api_regex) {
            all_alias_keys.push(AliasKey::new(func_id, local.as_u32()));
            tag = Some(PrimitiveLocalTag::OnceCell);
        } else if is_atomic_ty(tcx, peel_refs(ty), key_api_regex) {
            all_alias_keys.push(AliasKey::new(func_id, local.as_u32()));
            tag = Some(PrimitiveLocalTag::Atomic);
        } else if matches!(ty.kind(), TyKind::RawPtr(..)) {
            raw_ptr_locals.insert(local);
            all_alias_keys.push(AliasKey::new(func_id, local.as_u32()));
            tag = Some(PrimitiveLocalTag::RawPtrOrShared {
                is_static_mut: false,
            });
        } else if joinhandle_vec_locals.contains(&local) {
            tag = Some(PrimitiveLocalTag::JoinHandleVec);
        }

        cir_locals.push(CirLocal {
            idx: local.as_u32(),
            field: None,
            var_name,
            ty_str,
            tag,
            anchor,
        });
    }

    // Resolve exact coroutine state layout (`tcx.coroutine_layout`) when this body is a coroutine.
    let coro_layout = CoroutineLayoutResolver::new(tcx, instance, body);
    let mut saved_local_meta: FxHashMap<u32, (Option<Spur>, SourceAnchorId)> = FxHashMap::default();
    if let Some(ref cl) = coro_layout {
        let self_local = Local::from_usize(1);
        for (saved_local, ty, var_sym, span) in cl.iter_saved_locals() {
            let enc = encode_saved_local(saved_local);
            let v_spur = var_sym.map(|s| db.intern(s.as_str()));
            let sl_anchor = intern_span(tcx, db, def_id, span, v_spur);
            saved_local_meta.insert(enc, (v_spur, sl_anchor));
            if is_tokio_guard_ty(tcx, ty, key_api_regex) {
                known_tokio_guard_slots.insert((self_local, Some(enc)));
            } else if is_tokio_semaphore_permit_ty(tcx, ty, key_api_regex) {
                known_sem_permit_slots.insert((self_local, Some(enc)));
            }
        }
    }

    // Collect coroutine projected sync guards from BlockingCollector.
    let mut projected_guards: Vec<CirLocal> = Vec::new();
    for (gid, info) in &blocking.lockguards {
        if gid.field.is_some() {
            let kind = map_sync_lock_kind(&info.lockguard_ty);
            let receiver = blocking.lock_objects.get(gid).map(|a| to_alias_key(*a));
            if let Some(rk) = receiver {
                all_alias_keys.push(rk);
            } else {
                let fallback_gk = AliasKey::with_field(func_id, gid.local.as_u32(), gid.field);
                if !fallback_gk.has_coroutine_slot() {
                    all_alias_keys.push(fallback_gk);
                }
            }
            let sl_meta = gid.field.and_then(|f| saved_local_meta.get(&f).copied());
            let var_name = sl_meta
                .and_then(|(v, _)| v)
                .or_else(|| local_var_names.get(&gid.local).copied());
            let anchor = sl_meta
                .map(|(_, a)| a)
                .filter(|a| a.is_valid())
                .unwrap_or_else(|| intern_span(tcx, db, def_id, info.span, var_name));
            projected_guards.push(CirLocal {
                idx: gid.local.as_u32(),
                field: gid.field,
                var_name,
                ty_str: db.intern("ProjectedLockGuard"),
                tag: Some(PrimitiveLocalTag::LockGuard {
                    kind,
                    receiver,
                    field: gid.field,
                }),
                anchor,
            });
        }
    }

    // Pre-scan local_decls and coroutine/statement places for Tokio guards & semaphore permits.
    for (local, decl) in body.local_decls.iter_enumerated() {
        let ty = crate::util::safe_instantiate_mir_ty(tcx, instance, typing_env, decl.ty);
        if is_tokio_guard_ty(tcx, ty, key_api_regex) {
            known_tokio_guard_slots.insert((local, None));
        } else if is_tokio_semaphore_permit_ty(tcx, ty, key_api_regex) {
            known_sem_permit_slots.insert((local, None));
        }
    }
    for bb in body.basic_blocks.iter() {
        for stmt in &bb.statements {
            if let StatementKind::Assign(assign) = &stmt.kind {
                let (dest, _) = &**assign;
                let ty = match coro_layout
                    .as_ref()
                    .and_then(|cl| cl.resolve_place(body, dest))
                {
                    Some(CoroutinePlaceSlot::SavedLocal { ty, .. }) => ty,
                    _ => crate::util::safe_instantiate_mir_ty(tcx, instance, typing_env, dest.ty(body, tcx).ty),
                };
                let f = canonical_place_field(coro_layout.as_ref(), body, dest);
                if is_tokio_guard_ty(tcx, ty, key_api_regex) {
                    known_tokio_guard_slots.insert((dest.local, f));
                } else if is_tokio_semaphore_permit_ty(tcx, ty, key_api_regex) {
                    known_sem_permit_slots.insert((dest.local, f));
                }
            }
        }
        let term = &bb.terminator;
        match &term.kind {
            TerminatorKind::Drop { place, .. } => {
                let ty = match coro_layout
                    .as_ref()
                    .and_then(|cl| cl.resolve_place(body, place))
                {
                    Some(CoroutinePlaceSlot::SavedLocal { ty, .. }) => ty,
                    _ => crate::util::safe_instantiate_mir_ty(tcx, instance, typing_env, place.ty(body, tcx).ty),
                };
                let f = canonical_place_field(coro_layout.as_ref(), body, place);
                if is_tokio_guard_ty(tcx, ty, key_api_regex) {
                    known_tokio_guard_slots.insert((place.local, f));
                    dropped_guard_slots.insert((place.local, f));
                } else if is_tokio_semaphore_permit_ty(tcx, ty, key_api_regex) {
                    known_sem_permit_slots.insert((place.local, f));
                    dropped_guard_slots.insert((place.local, f));
                }
            }
            TerminatorKind::Call { func, args, .. } => {
                if let Some((callee_def, _)) = func.const_fn_def()
                    && !func_id_by_def.contains_key(&callee_def)
                    && is_canonical_drop_call(&tcx.def_path_str(callee_def))
                    && let Some(p) = args.first().and_then(|a| a.node.place())
                {
                    let ty = match coro_layout
                        .as_ref()
                        .and_then(|cl| cl.resolve_place(body, &p))
                    {
                        Some(CoroutinePlaceSlot::SavedLocal { ty, .. }) => ty,
                        _ => crate::util::safe_instantiate_mir_ty(tcx, instance, typing_env, p.ty(body, tcx).ty),
                    };
                    let f = canonical_place_field(coro_layout.as_ref(), body, &p);
                    if is_tokio_guard_ty(tcx, ty, key_api_regex) {
                        known_tokio_guard_slots.insert((p.local, f));
                        dropped_guard_slots.insert((p.local, f));
                    } else if is_tokio_semaphore_permit_ty(tcx, ty, key_api_regex) {
                        known_sem_permit_slots.insert((p.local, f));
                        dropped_guard_slots.insert((p.local, f));
                    }
                }
            }
            _ => {}
        }
    }

    // Three-pass pre-pass for copy/ref chains, 2-hop coroutine Future origins, poll->guard extraction, and Vec<JoinHandle>.
    let flow_key = |p: &Place<'tcx>| -> (Local, Option<u32>) {
        let saved = coro_layout
            .as_ref()
            .and_then(|cl| cl.resolve_enclosing_saved_local(body, p))
            .map(encode_saved_local);
        (p.local, saved)
    };
    let mut assign_forward_from_slot: FxHashMap<
        (Local, Option<u32>),
        Vec<((Local, Option<u32>), (Local, Option<u32>))>,
    > = FxHashMap::default();
    for _pass in 0..3 {
        for (bb_idx, bb) in body.basic_blocks.iter_enumerated() {
            for stmt in &bb.statements {
                if let StatementKind::Assign(assign) = &stmt.kind {
                    let (dest, rvalue) = &**assign;
                    let dest_slot = canonical_place_slot(coro_layout.as_ref(), body, dest);
                    let dest_field = canonical_place_field(coro_layout.as_ref(), body, dest);
                    match rvalue {
                        Rvalue::Ref(_, _, p) | Rvalue::CopyForDeref(p) => {
                            let p_slot = canonical_place_slot(coro_layout.as_ref(), body, p);
                            local_ref_source.insert(dest.local, p.local);
                            local_ref_place_slot.insert(dest.local, p_slot);
                            local_copy_source.insert(dest.local, (p.local, place_field(p)));
                            if condvar_wait_slots.contains(&flow_key(p)) {
                                condvar_wait_slots.insert(flow_key(dest));
                            }
                            if let Some(&ns) = local_duration_ns.get(&p.local) {
                                local_duration_ns.insert(dest.local, ns);
                            }
                            if let Some(&period) = interval_period_ns
                                .get(&p_slot)
                                .or_else(|| interval_period_ns.get(&(p.local, None, None)))
                            {
                                interval_period_ns.insert(dest_slot, period);
                                interval_period_ns.insert((dest.local, None, None), period);
                            }
                            if let Some(durs) = tuple_branch_durations.get(&p_slot).cloned() {
                                tuple_branch_durations.insert(dest_slot, durs);
                            }
                            if let Some(bars) = tuple_branch_barriers.get(&p_slot).cloned() {
                                tuple_branch_barriers.insert(dest_slot, bars);
                            }
                            if let Some(fo) = future_origins
                                .get(&p_slot)
                                .cloned()
                            {
                                future_origins.insert(dest_slot, fo);
                            }
                            assign_forward_from_slot
                                .entry(flow_key(p))
                                .or_default()
                                .push(((dest.local, dest_field), flow_key(dest)));
                        }
                        Rvalue::Discriminant(p) => {
                            let p_ty_str = format!("{:?}", p.ty(body, tcx).ty);
                            if p_ty_str.contains("__tokio_select_util") {
                                select_out_discr_locals.insert(dest.local);
                            }
                        }
                        Rvalue::Use(Operand::Constant(c), _) => {
                            if let Some(v) = extract_u64_from_const(c) {
                                local_u64_const.insert(dest.local, v);
                            }
                            if let Some(ns) = extract_duration_from_const(tcx, typing_env, c) {
                                local_duration_ns.insert(dest.local, ns);
                            }
                        }
                        Rvalue::Aggregate(kind, fields) => {
                            match &**kind {
                                AggregateKind::Adt(adt_did, ..)
                                    if tcx.def_path_str(*adt_did).ends_with("::Duration")
                                        && fields.len() >= 2 =>
                                {
                                    if let Some(secs) =
                                        extract_u64_operand(&fields.raw[0], &local_u64_const)
                                    {
                                        let nanos =
                                            extract_u64_operand(&fields.raw[1], &local_u64_const)
                                                .unwrap_or(0)
                                                .min(999_999_999);
                                        local_duration_ns.insert(
                                            dest.local,
                                            secs.saturating_mul(1_000_000_000).saturating_add(nanos),
                                        );
                                    }
                                }
                                AggregateKind::Tuple if !fields.is_empty() => {
                                    if dest.projection.is_empty() {
                                        for (fi, op) in fields.iter().enumerate() {
                                            if let Some(p) = op.place()
                                                && let Some(fo) = future_origins
                                                    .get(&canonical_place_slot(
                                                        coro_layout.as_ref(),
                                                        body,
                                                        &p,
                                                    ))
                                                    .or_else(|| {
                                                        future_origins.get(&(p.local, None, None))
                                                    })
                                                    .cloned()
                                            {
                                                future_origins.insert(
                                                    (dest.local, None, Some(fi as u32)),
                                                    fo,
                                                );
                                            }
                                        }
                                    }
                                    let durs: Vec<Option<u64>> = fields
                                        .iter()
                                        .map(|op| {
                                            op.place().and_then(|p| {
                                                future_origins
                                                    .get(&canonical_place_slot(
                                                        coro_layout.as_ref(),
                                                        body,
                                                        &p,
                                                    ))
                                                    .or_else(|| {
                                                        future_origins.get(&(p.local, None, None))
                                                    })
                                                    .and_then(|fo| fo.duration_ns)
                                            })
                                        })
                                        .collect();
                                    if durs.iter().any(|d| d.is_some()) {
                                        tuple_branch_durations.insert(dest_slot, durs);
                                    }
                                    let bars: Vec<Option<(AliasKey, u16)>> = fields
                                        .iter()
                                        .map(|op| {
                                            op.place().and_then(|p| {
                                                future_origins
                                                    .get(&canonical_place_slot(
                                                        coro_layout.as_ref(),
                                                        body,
                                                        &p,
                                                    ))
                                                    .or_else(|| {
                                                        future_origins.get(&(p.local, None, None))
                                                    })
                                                    .and_then(|fo| {
                                                        matches!(
                                                            fo.kind,
                                                            FutureAcquireKind::TokioBarrierWait
                                                        )
                                                        .then_some((
                                                            fo.receiver,
                                                            fo.barrier_parties.unwrap_or(2),
                                                        ))
                                                    })
                                            })
                                        })
                                        .collect();
                                    if bars.iter().any(|b| b.is_some()) {
                                        tuple_branch_barriers.insert(dest_slot, bars);
                                    }
                                }
                                AggregateKind::Closure(..) => {
                                    for op in fields {
                                        if let Some(p) = op.place() {
                                            let p_slot = canonical_place_slot(
                                                coro_layout.as_ref(),
                                                body,
                                                &p,
                                            );
                                            if tuple_branch_durations.contains_key(&p_slot)
                                                || tuple_branch_barriers.contains_key(&p_slot)
                                            {
                                                closure_tuple_upvar.insert(dest.local, p_slot);
                                                break;
                                            }
                                        }
                                    }
                                }
                                _ => {}
                            }
                        }
                        Rvalue::Use(Operand::Move(p) | Operand::Copy(p), _) => {
                            local_copy_source.insert(dest.local, (p.local, place_field(p)));
                            if select_out_discr_locals.contains(&p.local) {
                                select_out_discr_locals.insert(dest.local);
                            }
                            if let Some(&v) = local_u64_const.get(&p.local) {
                                local_u64_const.insert(dest.local, v);
                            }
                            if let Some(&sp) = semaphore_init_permits.get(&p.local) {
                                semaphore_init_permits.insert(dest.local, sp);
                            }
                            if let Some(&bp) = barrier_init_parties.get(&p.local) {
                                barrier_init_parties.insert(dest.local, bp);
                            }
                            if condvar_wait_slots.contains(&flow_key(p)) {
                                condvar_wait_slots.insert(flow_key(dest));
                            }
                            if let Some(&ns) = local_duration_ns.get(&p.local) {
                                local_duration_ns.insert(dest.local, ns);
                            }
                            let p_slot = canonical_place_slot(coro_layout.as_ref(), body, p);
                            if let Some(&period) = interval_period_ns
                                .get(&p_slot)
                                .or_else(|| interval_period_ns.get(&(p.local, None, None)))
                            {
                                interval_period_ns.insert(dest_slot, period);
                                interval_period_ns.insert((dest.local, None, None), period);
                            }
                            if let Some(durs) = tuple_branch_durations.get(&p_slot).cloned() {
                                tuple_branch_durations.insert(dest_slot, durs);
                            }
                            if let Some(bars) = tuple_branch_barriers.get(&p_slot).cloned() {
                                tuple_branch_barriers.insert(dest_slot, bars);
                            }
                            if let Some(&tl) = closure_tuple_upvar.get(&p.local) {
                                closure_tuple_upvar.insert(dest.local, tl);
                            }
                            if let Some(fo) = future_origins.get(&p_slot).cloned() {
                                future_origins.insert(dest_slot, fo);
                            } else if p.projection.is_empty()
                                && let Some(fo) =
                                    future_origins.get(&(p.local, None, None)).cloned()
                            {
                                future_origins.insert(dest_slot, fo);
                            }
                            assign_forward_from_slot
                                .entry(flow_key(p))
                                .or_default()
                                .push(((dest.local, dest_field), flow_key(dest)));
                        }
                        _ => {}
                    }
                }
            }
            let term = &bb.terminator;
            if let TerminatorKind::Call {
                func,
                args,
                destination,
                ..
            } = &term.kind
            {
                if let Some((callee_def, _)) = func.const_fn_def() {
                    let callee_path = tcx.def_path_str(callee_def);
                    if let Some(dur_ns) = extract_duration_call_ns(
                        &callee_path,
                        args,
                        &local_u64_const,
                        &local_duration_ns,
                        tcx,
                        typing_env,
                    ) {
                        local_duration_ns.insert(destination.local, dur_ns);
                    }
                    if key_api_regex.is_tokio_interval(&callee_path) {
                        let dur_arg_idx = usize::from(callee_path.ends_with("::interval_at"));
                        if let Some(period_ns) = args.get(dur_arg_idx).and_then(|a| {
                            extract_duration_operand(
                                &a.node,
                                &local_duration_ns,
                                tcx,
                                typing_env,
                            )
                        }) {
                            let dest_slot =
                                canonical_place_slot(coro_layout.as_ref(), body, destination);
                            interval_period_ns.insert(dest_slot, period_ns);
                            interval_period_ns.insert((destination.local, None, None), period_ns);
                        }
                    }
                    if key_api_regex.is_tokio_semaphore_new(&callee_path)
                        && let Some(n) = args
                            .first()
                            .and_then(|a| extract_u64_operand(&a.node, &local_u64_const))
                    {
                        semaphore_init_permits
                            .insert(destination.local, n.min(u16::MAX as u64) as u16);
                    }
                    if key_api_regex.is_barrier_new(&callee_path)
                        && let Some(n) = args
                            .first()
                            .and_then(|a| extract_u64_operand(&a.node, &local_u64_const))
                    {
                        barrier_init_parties
                            .insert(destination.local, n.clamp(1, u16::MAX as u64) as u16);
                    }
                    if (callee_path.ends_with("::new") || callee_path.ends_with("::clone"))
                        && let Some(arg0) = args.first().and_then(|a| a.node.place())
                    {
                        if let Some(&sp) = semaphore_init_permits.get(&arg0.local) {
                            semaphore_init_permits.insert(destination.local, sp);
                        }
                        if let Some(&bp) = barrier_init_parties.get(&arg0.local) {
                            barrier_init_parties.insert(destination.local, bp);
                        }
                    }
                    if (has_pn_attribute(tcx, callee_def, "pn_condvar_wait")
                        || key_api_regex.condvar_wait.is_match(&format_name(callee_def)))
                        && !body.local_decls[destination.local].ty.is_unit()
                    {
                        condvar_wait_slots.insert(flow_key(destination));
                    }
                    if callee_path.contains("::push") {
                        if let (Some(vec_ref), Some(handle_arg)) = (
                            args.first().and_then(|a| a.node.place()).map(|p| p.local),
                            args.get(1).and_then(|a| a.node.place()).map(|p| p.local),
                        ) {
                            let vec_local =
                                local_ref_source.get(&vec_ref).copied().unwrap_or(vec_ref);
                            let root = vec_alias_source
                                .get(&vec_local)
                                .copied()
                                .unwrap_or(vec_local);
                            if joinhandle_vec_locals.contains(&root) {
                                vec_alias_source.insert(vec_local, root);
                                pushed_handle_to_vec.insert(handle_arg, root.as_u32());
                            }
                        }
                    } else if let Some((kind, recv_arg_idx)) =
                        key_api_regex.classify_tokio_future_create(&callee_path)
                    {
                        let dest_slot =
                            canonical_place_slot(coro_layout.as_ref(), body, destination);
                        match kind {
                            FutureAcquireKind::TokioSleep => {
                                let duration_ns = if callee_path.ends_with("::sleep") {
                                    args.first().and_then(|a| {
                                        extract_duration_operand(
                                            &a.node,
                                            &local_duration_ns,
                                            tcx,
                                            typing_env,
                                        )
                                    })
                                } else {
                                    None
                                };
                                let rk = AliasKey::new(func_id, destination.local.as_u32());
                                future_origins.insert(
                                    dest_slot,
                                    FutureState {
                                        kind,
                                        receiver: rk,
                                        pair_key: None,
                                        duration_ns,
                                        barrier_parties: None,
                                        inner_func: None,
                                    },
                                );
                            }
                            FutureAcquireKind::TokioIntervalTick => {
                                let iv_slot = args
                                    .first()
                                    .and_then(|a| a.node.place())
                                    .map(|p| {
                                        if let Some(&ref_slot) = local_ref_place_slot.get(&p.local) {
                                            return ref_slot;
                                        }
                                        let mut cur = p.local;
                                        for _ in 0..8 {
                                            if let Some(&ref_slot) = local_ref_place_slot.get(&cur)
                                            {
                                                return ref_slot;
                                            }
                                            if let Some(&(c, _)) = local_copy_source.get(&cur) {
                                                cur = c;
                                            } else {
                                                break;
                                            }
                                        }
                                        canonical_place_slot(coro_layout.as_ref(), body, &p)
                                    })
                                    .unwrap_or((destination.local, None, None));
                                let period_ns = interval_period_ns
                                    .get(&iv_slot)
                                    .or_else(|| interval_period_ns.get(&(iv_slot.0, None, None)))
                                    .copied();
                                let tick_ord = *interval_tick_site_ord
                                    .entry((iv_slot, bb_idx))
                                    .or_insert_with(|| {
                                        let next =
                                            interval_ticks_seen.get(&iv_slot).copied().unwrap_or(0);
                                        interval_ticks_seen.insert(iv_slot, next.saturating_add(1));
                                        next
                                    });
                                let duration_ns = if tick_ord == 0 { Some(0) } else { period_ns };
                                let rk = AliasKey::new(func_id, destination.local.as_u32());
                                future_origins.insert(
                                    dest_slot,
                                    FutureState {
                                        kind,
                                        receiver: rk,
                                        pair_key: None,
                                        duration_ns,
                                        barrier_parties: None,
                                        inner_func: None,
                                    },
                                );
                            }
                            FutureAcquireKind::Timeout => {
                                let duration_ns = args.first().and_then(|a| {
                                    extract_duration_operand(
                                        &a.node,
                                        &local_duration_ns,
                                        tcx,
                                        typing_env,
                                    )
                                });
                                let inner_func = args.get(1).and_then(|a| {
                                    let raw_ty =
                                        crate::util::safe_instantiate_mir_ty(tcx, instance, typing_env, a.node.ty(body, tcx));
                                    let inner = unwrap_combinator_future_ty(tcx, raw_ty);
                                    match *inner.kind() {
                                        TyKind::Coroutine(cid, _) => {
                                            func_id_by_def.get(&cid).copied()
                                        }
                                        TyKind::CoroutineClosure(cid, _) => func_id_by_def
                                            .get(&tcx.coroutine_for_closure(cid))
                                            .copied(),
                                        _ => None,
                                    }
                                });
                                let rk = AliasKey::new(func_id, destination.local.as_u32());
                                future_origins.insert(
                                    dest_slot,
                                    FutureState {
                                        kind,
                                        receiver: rk,
                                        pair_key: None,
                                        duration_ns,
                                        barrier_parties: None,
                                        inner_func,
                                    },
                                );
                            }
                            _ => {
                                let resolved_kind = if matches!(
                                    kind,
                                    FutureAcquireKind::TokioSemaphoreAcquire { .. }
                                ) && (callee_path.ends_with("::acquire_many")
                                    || callee_path.ends_with("::acquire_many_owned"))
                                {
                                    let permits = args
                                        .get(1)
                                        .and_then(|a| {
                                            extract_u64_operand(&a.node, &local_u64_const)
                                        })
                                        .map(|n| n.clamp(1, u16::MAX as u64) as u16)
                                        .unwrap_or(1);
                                    FutureAcquireKind::TokioSemaphoreAcquire { permits }
                                } else {
                                    kind
                                };
                                if let Some(recv_p) =
                                    args.get(recv_arg_idx).and_then(|a| a.node.place())
                                {
                                    let recv_key = place_alias_key(
                                        tcx,
                                        body,
                                        instance,
                                        typing_env,
                                        func_id,
                                        &recv_p,
                                        bb_idx.as_u32(),
                                        &ssa_eligible_locals,
                                        &const_usize_locals,
                                        expansion_policy,
                                    );
                                    all_alias_keys.push(recv_key);
                                    let mut pair_key =
                                        channel_pair_by_local.get(&recv_p.local).copied();
                                    if pair_key.is_none() {
                                        let recv_ty =
                                            crate::util::safe_instantiate_mir_ty(tcx, instance, TypingEnv::post_analysis_no_rigid_aliases(
                                                    tcx, def_id,
                                                ), recv_p.ty(body, tcx).ty);
                                        let peeled = peel_refs(recv_ty);
                                        if let Some(PrimitiveLocalTag::ChannelEndpoint {
                                            pair_key: pk,
                                            ..
                                        }) = classify_channel_local(
                                            tcx,
                                            db,
                                            peeled,
                                            detected_channel_bounds,
                                            key_api_regex,
                                        ) {
                                            pair_key = Some(pk);
                                        }
                                    }
                                    let barrier_parties = if matches!(
                                        resolved_kind,
                                        FutureAcquireKind::TokioBarrierWait
                                    ) {
                                        let mut cur = recv_p.local;
                                        let mut parties = barrier_init_parties.get(&cur).copied();
                                        for _ in 0..8 {
                                            if parties.is_some() {
                                                break;
                                            }
                                            if let Some(&src) = local_ref_source.get(&cur) {
                                                cur = src;
                                            } else if let Some(&(src, _)) =
                                                local_copy_source.get(&cur)
                                            {
                                                cur = src;
                                            } else {
                                                break;
                                            }
                                            parties = barrier_init_parties.get(&cur).copied();
                                        }
                                        parties
                                    } else {
                                        None
                                    };
                                    future_origins.insert(
                                        dest_slot,
                                        FutureState {
                                            kind: resolved_kind,
                                            receiver: recv_key,
                                            pair_key,
                                            duration_ns: None,
                                            barrier_parties,
                                            inner_func: None,
                                        },
                                    );
                                }
                            }
                        }
                    } else if let Some(fo) = extract_into_future_forward(
                        coro_layout.as_ref(),
                        body,
                        &callee_path,
                        args,
                        &future_origins,
                    ) {
                        future_origins.insert(
                            canonical_place_slot(coro_layout.as_ref(), body, destination),
                            fo,
                        );
                    }
                    if (callee_path.contains("Pin")
                        && (callee_path.ends_with("::new_unchecked")
                            || callee_path.ends_with("::as_mut")))
                        && let Some(arg0) = args.first().and_then(|a| a.node.place())
                    {
                        let arg0_slot = canonical_place_slot(coro_layout.as_ref(), body, &arg0);
                        let dest_slot =
                            canonical_place_slot(coro_layout.as_ref(), body, destination);
                        if let Some(durs) = tuple_branch_durations.get(&arg0_slot).cloned() {
                            tuple_branch_durations.insert(dest_slot, durs);
                        }
                        if let Some(bars) = tuple_branch_barriers.get(&arg0_slot).cloned() {
                            tuple_branch_barriers.insert(dest_slot, bars);
                        }
                    }
                    let callee_krate = tcx.crate_name(callee_def.krate);
                    let is_result_or_option_unwrap = matches!(
                        callee_krate.as_str(),
                        "core" | "std"
                    ) && (callee_path.contains("Result")
                        || callee_path.contains("Option")
                        || callee_path.contains("result::")
                        || callee_path.contains("option::")
                        || callee_path.contains("Try")
                        || callee_path.contains("try_trait::"))
                        && matches!(
                            callee_path.rsplit("::").next().unwrap_or(""),
                            "unwrap" | "expect" | "unwrap_unchecked" | "ok" | "branch"
                        );
                    if is_result_or_option_unwrap
                        && let Some(arg0) = args.first().and_then(|a| a.node.place())
                    {
                        if condvar_wait_slots.contains(&flow_key(&arg0)) {
                            condvar_wait_slots.insert(flow_key(destination));
                        }
                        let dest_field =
                            canonical_place_field(coro_layout.as_ref(), body, destination);
                        assign_forward_from_slot
                            .entry(flow_key(&arg0))
                            .or_default()
                            .push(((destination.local, dest_field), flow_key(destination)));
                    }
                }
            }
        }
    }

    for cl in &mut cir_locals {
        if let Some(PrimitiveLocalTag::Semaphore { initial_permits }) = &mut cl.tag
            && let Some(&n) = semaphore_init_permits.get(&Local::from_usize(cl.idx as usize))
        {
            *initial_permits = Some(n);
        } else if let Some(PrimitiveLocalTag::Barrier { parties }) = &mut cl.tag
            && let Some(&n) = barrier_init_parties.get(&Local::from_usize(cl.idx as usize))
        {
            *parties = Some(n);
        }
    }

    // BFS from every poll call destination slot along `assign_forward_from_slot`
    // to locate ALL downstream Tokio lock guard or semaphore permit slots (both temp locals and coroutine fields).
    for bb in body.basic_blocks.iter() {
        if let TerminatorKind::Call {
            func, destination, ..
        } = &bb.terminator.kind
        {
            if let Some((callee_def, _)) = func.const_fn_def() {
                let path = tcx.def_path_str(callee_def);
                if path.contains("::poll") {
                    let start = flow_key(destination);
                    let mut queue = std::collections::VecDeque::from([start]);
                    let mut visited = FxHashSet::default();
                    visited.insert(start);
                    let mut found: Vec<(Local, Option<u32>)> = Vec::new();
                    while let Some(cur) = queue.pop_front() {
                        if let Some(nexts) = assign_forward_from_slot.get(&cur) {
                            for &((nl, nf), next_flow) in nexts {
                                if known_tokio_guard_slots.contains(&(nl, nf))
                                    || known_sem_permit_slots.contains(&(nl, nf))
                                {
                                    if !found.contains(&(nl, nf)) {
                                        found.push((nl, nf));
                                    }
                                }
                                if visited.insert(next_flow) {
                                    queue.push_back(next_flow);
                                }
                            }
                        }
                    }
                    if !found.is_empty() {
                        let canon = found
                            .iter()
                            .copied()
                            .rfind(|slot| dropped_guard_slots.contains(slot))
                            .or_else(|| found.iter().copied().rfind(|&(_, f)| f.is_some()))
                            .unwrap_or_else(|| *found.last().unwrap());
                        for &slot in &found {
                            guard_canonical_slot.insert(slot, canon);
                        }
                        poll_dest_to_guards.insert(destination.local, found);
                    }
                }
            }
        }
    }

    // Pre-populate `tokio_guards` & `sem_permits` for every Future::poll call so that
    // Drop/LockRelease blocks occurring in any basic-block index order emit LockRelease / SemaphoreRelease.
    for bb in body.basic_blocks.iter() {
        if let TerminatorKind::Call {
            func,
            args,
            destination,
            ..
        } = &bb.terminator.kind
            && let Some((callee_def, _)) = func.const_fn_def()
        {
            let path = tcx.def_path_str(callee_def);
            if path.contains("::poll")
                && let Some(fut_place) = args.first().and_then(|a| a.node.place())
            {
                let slot = canonical_place_slot(coro_layout.as_ref(), body, &fut_place);
                if let Some(fo) = future_origins
                    .get(&slot)
                    .or_else(|| future_origins.get(&(fut_place.local, None, None)))
                {
                    let slots = poll_dest_to_guards.get(&destination.local).cloned().unwrap_or_else(
                        || {
                            vec![(
                                destination.local,
                                canonical_place_field(coro_layout.as_ref(), body, destination),
                            )]
                        },
                    );
                    let canon = slots
                        .first()
                        .and_then(|s| guard_canonical_slot.get(s).copied())
                        .unwrap_or_else(|| *slots.last().unwrap());
                    guard_canonical_slot.entry(canon).or_insert(canon);
                    match fo.kind {
                        FutureAcquireKind::TokioMutexLock => {
                            tokio_guards.insert(canon, (LockKind::TokioMutex, fo.receiver));
                        }
                        FutureAcquireKind::TokioRwLockRead => {
                            tokio_guards.insert(canon, (LockKind::TokioRwLockRead, fo.receiver));
                        }
                        FutureAcquireKind::TokioRwLockWrite => {
                            tokio_guards.insert(canon, (LockKind::TokioRwLockWrite, fo.receiver));
                        }
                        FutureAcquireKind::TokioSemaphoreAcquire { permits } => {
                            sem_permits.insert(canon, (permits, fo.receiver));
                        }
                        _ => {}
                    }
                }
            }
        }
    }

    // Map per-suspend-variant drop cleanup from `tcx.coroutine_layout` + `body.coroutine_drop()`.
    let coroutine_drops = build_coroutine_drop_variants(
        coro_layout.as_ref(),
        func_id,
        &blocking,
        &tokio_guards,
        &sem_permits,
        &guard_canonical_slot,
    );
    let mut union_drop_releases: Vec<CirDropRelease> = Vec::new();
    for var in &coroutine_drops {
        for rel in &var.releases {
            if !union_drop_releases.contains(rel) {
                union_drop_releases.push(rel.clone());
            }
        }
    }

    // Propagate references derived from raw-pointer dereferences (`&(*raw)`,
    // `&mut (*raw)`, and copies/reborrows of them) into `raw_ptr_locals` so
    // subsequent reads/writes through `*r` emit `SharedMemAccess` at the actual
    // access site in addition to the borrow creation site.
    let mut derived_raw_ref_locals: FxHashSet<Local> = FxHashSet::default();
    for _ in 0..3 {
        for bb in body.basic_blocks.iter() {
            if bb.is_cleanup {
                continue;
            }
            for stmt in &bb.statements {
                if let StatementKind::Assign(assign) = &stmt.kind {
                    let (dest, rvalue) = &**assign;
                    if !dest.projection.is_empty() {
                        continue;
                    }
                    let derived = match rvalue {
                        Rvalue::Ref(_, _, p) => {
                            let has_deref = p
                                .projection
                                .iter()
                                .any(|e| matches!(e, ProjectionElem::Deref));
                            (raw_ptr_locals.contains(&p.local)
                                || derived_raw_ref_locals.contains(&p.local))
                                && has_deref
                        }
                        Rvalue::Use(Operand::Copy(p) | Operand::Move(p), _)
                        | Rvalue::CopyForDeref(p)
                            if p.projection.is_empty() =>
                        {
                            derived_raw_ref_locals.contains(&p.local)
                        }
                        _ => false,
                    };
                    if derived {
                        derived_raw_ref_locals.insert(dest.local);
                    }
                }
            }
        }
    }
    for local in &derived_raw_ref_locals {
        raw_ptr_locals.insert(*local);
        interior_mut_shared_locals.insert(*local);
        all_alias_keys.push(AliasKey::new(func_id, local.as_u32()));
    }

    // Main pass over basic blocks -> CirBlock
    let shared_mem_registry = crate::frontend::shared_mem::SharedMemRecognizerRegistry::builtin();
    let mut blocks = Vec::with_capacity(body.basic_blocks.len());
    let mut pending_assign_acquires: Vec<PendingAssignLockAcquire> = Vec::new();
    let mut any_concurrent = !blocking.lockguards.is_empty() || !blocking.condvars.is_empty();

    for (bb_idx, bb) in body.basic_blocks.iter_enumerated() {
        let bb_id = bb_idx.index() as u32;
        let bb_span = bb.terminator.source_info.span;
        let bb_anchor = intern_span(tcx, db, def_id, bb_span, None);

        // Do not model MIR cleanup/unwind blocks: keep a dense placeholder during
        // intra-procedural passes so `bb_id` indexing stays aligned with unmodified
        // PTA MIR, then prune all cleanup/unwind/panic blocks cleanly before CFG cycles.
        if bb.is_cleanup {
            blocks.push(CirBlock {
                id: bb_id,
                is_cleanup: true,
                ops: Vec::new(),
                term: CirTerminator::Unwind {
                    cleanup_target: None,
                    anchor: bb_anchor,
                },
                anchor: bb_anchor,
            });
            continue;
        }

        let mut ops = Vec::new();
        for stmt in &bb.statements {
            if let StatementKind::Assign(assign) = &stmt.kind {
                let (dest, rvalue) = &**assign;
                if let Rvalue::Use(Operand::Move(p) | Operand::Copy(p), _) = rvalue {
                    if !bb.is_cleanup
                        && let Some(&vroot) = option_vec_source.get(&p.local)
                    {
                        handle_vec_source.insert(dest.local, vroot);
                    }
                    // Materialize `LockAcquire` for sync lock guards unpacked from
                    // `Result` / `Option` / `ControlFlow` via `Assign` (`if let Ok(g) = m.lock()`,
                    // `match m.lock()`, `m.lock()?`, `if let Some(g) = m.try_lock()`),
                    // paired 1-to-1 with `Drop(g)` without double-emitting on `.unwrap()` or
                    // `Condvar::wait` results.
                    if let Some(wrapper_place) =
                        extract_enum_wrapper_source(tcx, instance, typing_env, body, p)
                    {
                        let wrapper_slot = flow_key_place_ref(coro_layout.as_ref(), body, wrapper_place);
                        if !condvar_wait_slots.contains(&wrapper_slot) {
                            let dest_field = canonical_place_field(coro_layout.as_ref(), body, dest);
                            let dest_gid =
                                LockGuardId::with_field(instance_id, dest.local, dest_field);
                            if let Some(info) = blocking.lockguards.get(&dest_gid)
                                && let Some(&recv_alias) = blocking.lock_objects.get(&dest_gid)
                            {
                                let guard_key = AliasKey::with_field(
                                    func_id,
                                    dest.local.as_u32(),
                                    dest_field,
                                );
                                let recv_key = to_alias_key(recv_alias);
                                all_alias_keys.push(recv_key);
                                any_concurrent = true;
                                let acq_anchor = intern_span(
                                    tcx,
                                    db,
                                    def_id,
                                    stmt.source_info.span,
                                    local_var_names.get(&dest.local).copied(),
                                );
                                pending_assign_acquires.push(PendingAssignLockAcquire {
                                    bb_id,
                                    shared_ops_before: ops.len(),
                                    kind: map_sync_lock_kind(&info.lockguard_ty),
                                    guard_key,
                                    receiver_key: recv_key,
                                    anchor: acq_anchor,
                                });
                            }
                        }
                    }
                }
                if !bb.is_cleanup {
                    let stmt_anchor = intern_span(
                        tcx,
                        db,
                        def_id,
                        stmt.source_info.span,
                        local_var_names.get(&dest.local).copied(),
                    );
                    for ev in shared_mem_registry.recognize_assign(
                        tcx,
                        instance,
                        typing_env,
                        body,
                        dest,
                        rvalue,
                        &raw_ptr_locals,
                        &const_usize_locals,
                        expansion_policy,
                    ) {
                        emit_shared_mem_event(
                            body,
                            func_id,
                            bb_id,
                            &ssa_eligible_locals,
                            ev,
                            stmt_anchor,
                            db,
                            &mut interior_mut_shared_locals,
                            all_alias_keys,
                            shared_mem_alias_keys,
                            &mut any_concurrent,
                            &mut ops,
                        );
                    }
                }
            }
        }

        let term = if bb.is_empty_unreachable() {
            CirTerminator::Terminal {
                label: "unreachable".into(),
                anchor: bb_anchor,
            }
        } else {
            lower_mir_terminator(
                tcx,
                callgraph,
                func_id_by_def,
                instance_id,
                func_id,
                &instance,
                body,
                bb_idx,
                &bb.terminator,
                is_coroutine,
                coro_layout.as_ref(),
                detected_channel_bounds,
                key_api_regex,
                expansion_policy,
                &blocking,
                &local_ref_source,
                &local_copy_source,
                &ssa_eligible_locals,
                &const_usize_locals,
                &select_out_discr_locals,
                &future_origins,
                &tuple_branch_durations,
                &tuple_branch_barriers,
                &closure_tuple_upvar,
                &joinhandle_vec_locals,
                &mut vec_alias_source,
                &mut iter_vec_source,
                &mut option_vec_source,
                &mut handle_vec_source,
                &pushed_handle_to_vec,
                &poll_dest_to_guards,
                &guard_canonical_slot,
                &channel_pair_by_local,
                &barrier_init_parties,
                &condvar_wait_slots,
                &mut tokio_guards,
                &mut sem_permits,
                &union_drop_releases,
                &local_var_names,
                db,
                &mut ops,
                &shared_mem_registry,
                &mut interior_mut_shared_locals,
                all_alias_keys,
                shared_mem_alias_keys,
                &mut any_concurrent,
            )
        };

        blocks.push(CirBlock {
            id: bb_id,
            is_cleanup: bb.is_cleanup,
            ops,
            term,
            anchor: bb_anchor,
        });
    }

    for local in interior_mut_shared_locals {
        if let Some(existing) = cir_locals.get_mut(local.as_usize())
            && existing.tag.is_none()
        {
            existing.tag = Some(PrimitiveLocalTag::RawPtrOrShared {
                is_static_mut: false,
            });
        }
    }

    // Register discovered Tokio 2-hop guards and semaphore permits in `cir_locals` / `projected_guards`.
    for ((local, field), (kind, recv_key)) in tokio_guards {
        let ty_str = db.intern("TokioLockGuard");
        let sl_meta = field
            .filter(|f| decode_saved_local(*f).is_some())
            .and_then(|f| saved_local_meta.get(&f).copied());
        let var_name = sl_meta
            .and_then(|(v, _)| v)
            .or_else(|| local_var_names.get(&local).copied());
        let anchor = sl_meta.map(|(_, a)| a).unwrap_or(SourceAnchorId::NONE);
        let entry = CirLocal {
            idx: local.as_u32(),
            field,
            var_name,
            ty_str,
            tag: Some(PrimitiveLocalTag::LockGuard {
                kind,
                receiver: Some(recv_key),
                field,
            }),
            anchor,
        };
        if field.is_some() {
            projected_guards.push(entry);
        } else if let Some(existing) = cir_locals.get_mut(local.as_usize()) {
            existing.tag = entry.tag;
        }
    }
    for ((local, field), (permits, recv_key)) in sem_permits {
        let ty_str = db.intern("TokioSemaphorePermit");
        let sl_meta = field
            .filter(|f| decode_saved_local(*f).is_some())
            .and_then(|f| saved_local_meta.get(&f).copied());
        let var_name = sl_meta
            .and_then(|(v, _)| v)
            .or_else(|| local_var_names.get(&local).copied());
        let anchor = sl_meta.map(|(_, a)| a).unwrap_or(SourceAnchorId::NONE);
        let entry = CirLocal {
            idx: local.as_u32(),
            field,
            var_name,
            ty_str,
            tag: Some(PrimitiveLocalTag::SemaphorePermit {
                permits,
                receiver: Some(recv_key),
                field,
            }),
            anchor,
        };
        if field.is_some() {
            projected_guards.push(entry);
        } else if let Some(existing) = cir_locals.get_mut(local.as_usize()) {
            existing.tag = entry.tag;
        }
    }

    populate_channel_recv_eof_targets(tcx, body, is_coroutine, &mut blocks);

    let (pred_meta, pred_front_inserts) = populate_bool_predicates(
        tcx,
        body,
        coro_layout.as_ref(),
        &blocking,
        is_coroutine,
        any_concurrent,
        &mut blocks,
        &mut cir_locals,
    );

    materialize_assign_lock_acquires(&mut blocks, pending_assign_acquires, &pred_front_inserts);

    prune_unwind_panic_and_cleanup_blocks(&mut blocks);

    apply_cfg_cycle_policy(&mut blocks, cycle_policy);

    let predicates = collect_predicate_decls(tcx, body, &blocks, &pred_meta);

    CirFunc {
        id: func_id,
        def_path,
        is_coroutine,
        is_entry,
        is_concurrent_root: any_concurrent,
        locals: cir_locals,
        projected_guards,
        coroutine_drops,
        predicates,
        blocks,
    }
}

/// Recorded sync lock-guard materialization from an enum-unpacking `Assign`
/// statement (`_g = move ((_res as Ok).0)` / `Some` / `ControlFlow::Continue`).
#[derive(Clone, Debug)]
struct PendingAssignLockAcquire {
    bb_id: u32,
    shared_ops_before: usize,
    kind: LockKind,
    guard_key: AliasKey,
    receiver_key: AliasKey,
    anchor: SourceAnchorId,
}

/// Materialize recorded assign-unpacked sync `LockAcquire` operations into the
/// CIR CFG, splitting a synthetic continuation block whenever the original block
/// has a non-`Goto` terminator or statements executing *after* guard unpack so
/// post-acquire accesses stay strictly inside the critical section.
fn materialize_assign_lock_acquires(
    blocks: &mut Vec<CirBlock>,
    pending: Vec<PendingAssignLockAcquire>,
    pred_front_inserts: &FxHashMap<usize, usize>,
) {
    if pending.is_empty() {
        return;
    }
    let mut by_bb: FxHashMap<u32, Vec<PendingAssignLockAcquire>> = FxHashMap::default();
    let mut bb_order: Vec<u32> = Vec::new();
    for item in pending {
        if !by_bb.contains_key(&item.bb_id) {
            bb_order.push(item.bb_id);
        }
        by_bb.entry(item.bb_id).or_default().push(item);
    }

    for bb_id in bb_order {
        let Some(items) = by_bb.remove(&bb_id) else {
            continue;
        };
        let mut cur_idx = bb_id as usize;
        let front_shift = pred_front_inserts.get(&cur_idx).copied().unwrap_or(0);
        let mut ops_consumed = 0usize;

        for item in items {
            if cur_idx >= blocks.len() {
                break;
            }
            let target_abs = front_shift.saturating_add(item.shared_ops_before);
            let split_at = target_abs
                .saturating_sub(ops_consumed)
                .min(blocks[cur_idx].ops.len());

            if split_at == blocks[cur_idx].ops.len()
                && let CirTerminator::Goto { target } = blocks[cur_idx].term
            {
                blocks[cur_idx].term = CirTerminator::LockAcquire {
                    kind: item.kind,
                    guard_key: item.guard_key,
                    receiver_key: item.receiver_key,
                    target: Some(target),
                    unwind: None,
                    anchor: item.anchor,
                };
                ops_consumed = ops_consumed.saturating_add(split_at);
                continue;
            }

            let synth_id = blocks.len() as u32;
            let tail_ops = blocks[cur_idx].ops.split_off(split_at);
            let orig_term = std::mem::replace(
                &mut blocks[cur_idx].term,
                CirTerminator::LockAcquire {
                    kind: item.kind,
                    guard_key: item.guard_key,
                    receiver_key: item.receiver_key,
                    target: Some(synth_id),
                    unwind: None,
                    anchor: item.anchor,
                },
            );
            let is_cleanup = blocks[cur_idx].is_cleanup;
            let blk_anchor = blocks[cur_idx].anchor;
            blocks.push(CirBlock {
                id: synth_id,
                is_cleanup,
                ops: tail_ops,
                term: orig_term,
                anchor: blk_anchor,
            });
            ops_consumed = ops_consumed.saturating_add(split_at);
            cur_idx = synth_id as usize;
        }
    }
}

/// If `src` extracts a payload through an enum `Downcast` on a non-guard wrapper
/// (`Result::Ok`, `Option::Some`, `ControlFlow::Continue`), return the wrapper
/// `PlaceRef` immediately preceding that enum downcast. Coroutine state variant
/// downcasts (`TyKind::Coroutine`) are excluded so reloading an already-acquired
/// guard across an `.await` never double-emits `LockAcquire`.
fn extract_enum_wrapper_source<'tcx>(
    tcx: TyCtxt<'tcx>,
    instance: Instance<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &Body<'tcx>,
    src: &Place<'tcx>,
) -> Option<PlaceRef<'tcx>> {
    let mut found = None;
    for (base, elem) in src.iter_projections() {
        if matches!(elem, ProjectionElem::Downcast(..)) {
            let base_ty = crate::util::safe_instantiate_mir_ty(
                tcx,
                instance,
                typing_env,
                base.ty(body, tcx).ty,
            );
            if let TyKind::Adt(adt, _) = base_ty.kind()
                && adt.is_enum()
                && LockGuardTy::from_local_ty(base_ty, tcx).is_none()
            {
                found = Some(base);
            }
        }
    }
    found
}

fn flow_key_place_ref<'tcx>(
    coro_layout: Option<&CoroutineLayoutResolver<'tcx>>,
    body: &Body<'tcx>,
    place_ref: PlaceRef<'tcx>,
) -> (Local, Option<u32>) {
    if place_ref.projection.is_empty() {
        return (place_ref.local, None);
    }
    if let Some(cl) = coro_layout {
        for (base, elem) in place_ref.iter_projections() {
            if let ProjectionElem::Field(f, _) = elem {
                let base_place_ty = base.ty(body, cl.tcx);
                if let Some(variant_idx) = base_place_ty.variant_index {
                    let base_ty = crate::util::safe_instantiate_mir_ty(
                        cl.tcx,
                        cl.instance,
                        cl.typing_env,
                        base_place_ty.ty,
                    );
                    if let TyKind::Coroutine(cid, _) = *base_ty.kind()
                        && cid == cl.def_id
                        && let Some(&saved_local) = cl
                            .layout
                            .variant_fields
                            .get(variant_idx)
                            .and_then(|fields| fields.get(f))
                    {
                        return (place_ref.local, Some(encode_saved_local(saved_local)));
                    }
                }
            }
        }
    }
    (place_ref.local, None)
}

fn resolve_safe_copy_root(local: Local, safe_copy_source: &FxHashMap<Local, Local>) -> Local {
    let mut cur = local;
    let mut visited = FxHashSet::default();
    for _ in 0..8 {
        if !visited.insert(cur) {
            break;
        }
        if let Some(&src) = safe_copy_source.get(&cur) {
            cur = src;
        } else {
            break;
        }
    }
    cur
}

#[derive(Clone, Debug)]
struct EnumPredicateTypeInfo {
    num_variants: u8,
    variant_to_slot: FxHashMap<u32, u8>,
    discr_to_slot: FxHashMap<u128, u8>,
}

fn classify_enum_predicate_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: rustc_middle::ty::Ty<'tcx>,
) -> Option<EnumPredicateTypeInfo> {
    let TyKind::Adt(def, _) = ty.kind() else {
        return None;
    };
    if !def.is_enum() {
        return None;
    }
    let n = def.variants().len();
    if !(2..=8).contains(&n) {
        return None;
    }
    let def_path = tcx.def_path_str(def.did());
    if def_path.contains("task::poll::Poll") || def_path.contains("CoroutineState") {
        return None;
    }
    let mut variant_to_slot = FxHashMap::default();
    let mut discr_to_slot = FxHashMap::default();
    for (slot_idx, (vidx, discr)) in def.discriminants(tcx).enumerate() {
        let s = slot_idx as u8;
        variant_to_slot.insert(vidx.as_u32(), s);
        discr_to_slot.insert(discr.val, s);
    }
    Some(EnumPredicateTypeInfo {
        num_variants: n as u8,
        variant_to_slot,
        discr_to_slot,
    })
}

/// Record all blocks where each local is read (used to verify block-local
/// alias safety for single-assignment copy/negation temporaries).
fn collect_local_read_blocks<'tcx>(body: &'tcx Body<'tcx>) -> FxHashMap<Local, FxHashSet<BasicBlock>> {
    use crate::frontend::mir_utils::{operand_place, rvalue_read_places};

    let mut reads: FxHashMap<Local, FxHashSet<BasicBlock>> = FxHashMap::default();
    for (bb_idx, bb) in body.basic_blocks.iter_enumerated() {
        for stmt in &bb.statements {
            if let StatementKind::Assign(assign) = &stmt.kind {
                let (dest, rvalue) = &**assign;
                if !dest.projection.is_empty() {
                    reads.entry(dest.local).or_default().insert(bb_idx);
                }
                for p in rvalue_read_places(rvalue) {
                    reads.entry(p.local).or_default().insert(bb_idx);
                }
            }
        }
        match &bb.terminator.kind {
            TerminatorKind::SwitchInt { discr, .. } => {
                if let Some(p) = operand_place(discr) {
                    reads.entry(p.local).or_default().insert(bb_idx);
                }
            }
            TerminatorKind::Call { func, args, .. } => {
                if let Some(p) = operand_place(func) {
                    reads.entry(p.local).or_default().insert(bb_idx);
                }
                for a in args {
                    if let Some(p) = operand_place(&a.node) {
                        reads.entry(p.local).or_default().insert(bb_idx);
                    }
                }
            }
            TerminatorKind::Assert { cond, .. } => {
                if let Some(p) = operand_place(cond) {
                    reads.entry(p.local).or_default().insert(bb_idx);
                }
            }
            TerminatorKind::Drop { place, .. } => {
                reads.entry(place.local).or_default().insert(bb_idx);
            }
            TerminatorKind::Yield { value, .. } => {
                if let Some(p) = operand_place(value) {
                    reads.entry(p.local).or_default().insert(bb_idx);
                }
            }
            _ => {}
        }
    }
    reads
}

/// Returns `true` if `target` is reassigned or mutably borrowed after `after_stmt_idx`
/// within `bb` (including by the block's `Call` terminator destination).
fn local_written_after_in_bb(
    bb: &rustc_middle::mir::BasicBlockData<'_>,
    after_stmt_idx: usize,
    target: Local,
) -> bool {
    for stmt in bb.statements.iter().skip(after_stmt_idx + 1) {
        if let StatementKind::Assign(assign) = &stmt.kind {
            let (dest, rvalue) = &**assign;
            if dest.local == target {
                return true;
            }
            match rvalue {
                Rvalue::Ref(_, BorrowKind::Mut { .. }, p)
                | Rvalue::RawPtr(RawPtrKind::Mut, p)
                    if p.local == target =>
                {
                    return true;
                }
                _ => {}
            }
        }
    }
    if let TerminatorKind::Call { destination, .. } = &bb.terminator.kind
        && destination.local == target
    {
        return true;
    }
    false
}

#[allow(clippy::too_many_arguments)]
fn populate_bool_predicates<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &'tcx Body<'tcx>,
    coro_layout: Option<&CoroutineLayoutResolver<'tcx>>,
    blocking: &BlockingCollector<'_, '_, 'tcx>,
    is_coroutine: bool,
    any_concurrent: bool,
    blocks: &mut [CirBlock],
    _cir_locals: &mut [CirLocal],
) -> (FxHashMap<u32, (u8, bool)>, FxHashMap<usize, usize>) {
    let mut decl_meta: FxHashMap<u32, (u8, bool)> = FxHashMap::default();
    let mut front_inserts: FxHashMap<usize, usize> = FxHashMap::default();
    if !(any_concurrent || !blocking.lockguards.is_empty() || !blocking.condvars.is_empty()) {
        return (decl_meta, front_inserts);
    }

    // Count direct assignments and detect mutable borrows per plain local so
    // reassigned or `&mut`/`*mut`-aliased locals are never unsoundly folded into
    // copy/negation aliases.
    let mut assign_counts: FxHashMap<Local, usize> = FxHashMap::default();
    let mut mut_borrowed_locals: FxHashSet<Local> = FxHashSet::default();
    for bb in body.basic_blocks.iter() {
        for stmt in &bb.statements {
            if let StatementKind::Assign(assign) = &stmt.kind {
                let (dest, rvalue) = &**assign;
                if dest.projection.is_empty() {
                    *assign_counts.entry(dest.local).or_insert(0) += 1;
                }
                match rvalue {
                    Rvalue::Ref(_, BorrowKind::Mut { .. }, p)
                    | Rvalue::RawPtr(RawPtrKind::Mut, p)
                        if p.projection.is_empty() =>
                    {
                        mut_borrowed_locals.insert(p.local);
                    }
                    _ => {}
                }
            }
        }
        if let TerminatorKind::Call { destination, .. } = &bb.terminator.kind
            && destination.projection.is_empty()
        {
            *assign_counts.entry(destination.local).or_insert(0) += 1;
        }
    }
    let read_blocks = collect_local_read_blocks(body);

    let is_safe_alias_temp = |dest_local: Local,
                              src_local: Local,
                              bb_idx: BasicBlock,
                              bb: &rustc_middle::mir::BasicBlockData<'tcx>,
                              stmt_idx: usize|
     -> bool {
        if dest_local == src_local {
            return false;
        }
        if assign_counts.get(&dest_local).copied().unwrap_or(0) != 1
            || mut_borrowed_locals.contains(&dest_local)
        {
            return false;
        }
        let src_immutable = assign_counts.get(&src_local).copied().unwrap_or(0) <= 1
            && !mut_borrowed_locals.contains(&src_local);
        if src_immutable {
            return true;
        }
        // When `src_local` is mutated elsewhere, only alias a single-assignment
        // temporary that is read exclusively within `bb_idx` and before any
        // subsequent write/mut-borrow to `src_local` in `bb_idx`.
        let only_read_in_bb = read_blocks
            .get(&dest_local)
            .is_none_or(|bset| bset.iter().all(|&b| b == bb_idx));
        only_read_in_bb && !local_written_after_in_bb(bb, stmt_idx, src_local)
    };

    // Build predicate-safe copy map first, then track negated bool temps (`_t = !flag`),
    // enum discriminant locals (`_d = discriminant(e)`), and coroutine-saved bool loads
    // (`_t = ((*env as ...).f)`).
    let mut safe_copy_source: FxHashMap<Local, Local> = FxHashMap::default();
    let mut negated_bool_source: FxHashMap<Local, Local> = FxHashMap::default();
    let mut discr_source: FxHashMap<Local, ((Local, Option<u32>), EnumPredicateTypeInfo)> =
        FxHashMap::default();
    let mut coro_bool_source: FxHashMap<Local, (Local, Option<u32>)> = FxHashMap::default();
    let mut enum_slot_info: FxHashMap<(Local, Option<u32>), EnumPredicateTypeInfo> =
        FxHashMap::default();

    for (l_idx, decl) in body.local_decls.iter_enumerated() {
        if let Some(info) = classify_enum_predicate_ty(tcx, decl.ty) {
            enum_slot_info.insert((l_idx, None), info);
        }
    }

    // Pass 1: single-assignment, non-mutated copy temps (`_t = copy _flag`).
    for (bb_idx, bb) in body.basic_blocks.iter_enumerated() {
        if bb.is_cleanup {
            continue;
        }
        for (stmt_idx, stmt) in bb.statements.iter().enumerate() {
            if let StatementKind::Assign(assign) = &stmt.kind {
                let (dest, rvalue) = &**assign;
                if !dest.projection.is_empty() {
                    continue;
                }
                if let Rvalue::Use(Operand::Copy(src) | Operand::Move(src), _) = rvalue
                    && src.projection.is_empty()
                    && is_safe_alias_temp(dest.local, src.local, bb_idx, bb, stmt_idx)
                {
                    safe_copy_source.insert(dest.local, src.local);
                }
            }
        }
    }

    // Pass 2: negated bool temps, enum discriminants, and coroutine-saved bool loads.
    for (bb_idx, bb) in body.basic_blocks.iter_enumerated() {
        if bb.is_cleanup {
            continue;
        }
        for (stmt_idx, stmt) in bb.statements.iter().enumerate() {
            if let StatementKind::Assign(assign) = &stmt.kind {
                let (dest, rvalue) = &**assign;
                if !dest.projection.is_empty() {
                    continue;
                }
                match rvalue {
                    Rvalue::UnaryOp(UnOp::Not, Operand::Copy(src) | Operand::Move(src))
                        if src.projection.is_empty()
                            && body.local_decls[src.local].ty.is_bool() =>
                    {
                        let root = resolve_safe_copy_root(src.local, &safe_copy_source);
                        // Never alias self-negation (`flag = !flag`) or reassigned/mut-borrowed
                        // locals; those emit havoc (`PredicateAssign { variant: None }`) instead.
                        if is_safe_alias_temp(dest.local, root, bb_idx, bb, stmt_idx) {
                            negated_bool_source.insert(dest.local, root);
                        }
                    }
                    Rvalue::Discriminant(adt_p) => {
                        let (slot, adt_ty) = match coro_layout.and_then(|cl| cl.resolve_place(body, adt_p)) {
                            Some(CoroutinePlaceSlot::SavedLocal {
                                saved_local, ty, ..
                            }) => ((adt_p.local, Some(encode_saved_local(saved_local))), ty),
                            _ if adt_p.projection.is_empty() => {
                                let r = resolve_safe_copy_root(adt_p.local, &safe_copy_source);
                                ((r, None), body.local_decls[r].ty)
                            }
                            _ => continue,
                        };
                        if let Some(info) = classify_enum_predicate_ty(tcx, adt_ty) {
                            enum_slot_info.insert(slot, info.clone());
                            if assign_counts.get(&dest.local).copied().unwrap_or(0) == 1
                                && !mut_borrowed_locals.contains(&dest.local)
                            {
                                discr_source.insert(dest.local, (slot, info));
                            }
                        }
                    }
                    Rvalue::Use(Operand::Copy(src) | Operand::Move(src), _) => {
                        if assign_counts.get(&dest.local).copied().unwrap_or(0) == 1
                            && !mut_borrowed_locals.contains(&dest.local)
                            && let Some(CoroutinePlaceSlot::SavedLocal {
                                saved_local, ty, ..
                            }) = coro_layout.and_then(|cl| cl.resolve_place(body, src))
                            && ty.is_bool()
                        {
                            coro_bool_source.insert(
                                dest.local,
                                (src.local, Some(encode_saved_local(saved_local))),
                            );
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    let include_cleanup_bool_preds = false;

    let mut switch_counts: FxHashMap<Local, usize> = FxHashMap::default();
    let mut lazy_switch_counts: FxHashMap<(Local, Option<u32>), (usize, u8)> = FxHashMap::default();
    for (bb_idx, bb) in body.basic_blocks.iter_enumerated() {
        if (bb.is_cleanup && !include_cleanup_bool_preds) || (is_coroutine && bb_idx.index() == 0) {
            continue;
        }
        if let TerminatorKind::SwitchInt { discr, .. } = &bb.terminator.kind
            && let Some(p) = discr.place()
            && p.projection.is_empty()
        {
            let root = resolve_safe_copy_root(p.local, &safe_copy_source);
            let bool_root = negated_bool_source.get(&root).copied().unwrap_or(root);
            // Check `coro_bool_source` BEFORE `ty.is_bool()` because a temp loaded
            // from a coroutine-saved bool always has `ty.is_bool() == true`!
            if !bb.is_cleanup
                && let Some(&slot) = coro_bool_source.get(&bool_root)
            {
                let entry = lazy_switch_counts.entry(slot).or_insert((0, 2));
                entry.0 += 1;
            } else if body.local_decls[root].ty.is_bool() {
                *switch_counts.entry(bool_root).or_insert(0) += 1;
            } else if !bb.is_cleanup
                && let Some((slot, info)) = discr_source.get(&root)
            {
                let entry = lazy_switch_counts
                    .entry(*slot)
                    .or_insert((0, info.num_variants));
                entry.0 += 1;
            }
        }
    }

    let mut const_assigned: FxHashSet<Local> = FxHashSet::default();
    let mut lazy_const_assigned: FxHashSet<(Local, Option<u32>)> = FxHashSet::default();
    for bb in body.basic_blocks.iter() {
        if bb.is_cleanup && !include_cleanup_bool_preds {
            continue;
        }
        for stmt in &bb.statements {
            match &stmt.kind {
                StatementKind::SetDiscriminant { place, .. } => {
                    if bb.is_cleanup {
                        continue;
                    }
                    let slot = match coro_layout.and_then(|cl| cl.resolve_place(body, place)) {
                        Some(CoroutinePlaceSlot::SavedLocal {
                            saved_local, ty, ..
                        }) if classify_enum_predicate_ty(tcx, ty).is_some() => {
                            Some((place.local, Some(encode_saved_local(saved_local))))
                        }
                        _ if place.projection.is_empty() => Some((place.local, None)),
                        _ => None,
                    };
                    if let Some(s) = slot {
                        lazy_const_assigned.insert(s);
                    }
                }
                StatementKind::Assign(assign) => {
                    let (dest, rvalue) = &**assign;
                    if dest.projection.is_empty()
                        && body.local_decls[dest.local].ty.is_bool()
                        && let Rvalue::Use(Operand::Constant(c), _) = rvalue
                        && c.const_.try_to_scalar_int().is_some()
                    {
                        const_assigned.insert(dest.local);
                    } else if bb.is_cleanup {
                        continue;
                    } else if let Some(CoroutinePlaceSlot::SavedLocal {
                        saved_local, ty, ..
                    }) = coro_layout.and_then(|cl| cl.resolve_place(body, dest))
                    {
                        if ty.is_bool()
                            && matches!(rvalue, Rvalue::Use(Operand::Constant(c), _) if c.const_.try_to_scalar_int().is_some())
                        {
                            lazy_const_assigned
                                .insert((dest.local, Some(encode_saved_local(saved_local))));
                        } else if classify_enum_predicate_ty(tcx, ty).is_some()
                            && matches!(
                                rvalue,
                                Rvalue::Aggregate(..) | Rvalue::Use(Operand::Constant(_), _)
                            )
                        {
                            lazy_const_assigned
                                .insert((dest.local, Some(encode_saved_local(saved_local))));
                        }
                    } else if dest.projection.is_empty()
                        && enum_slot_info.contains_key(&(dest.local, None))
                        && matches!(
                            rvalue,
                            Rvalue::Aggregate(..) | Rvalue::Use(Operand::Constant(_), _)
                        )
                    {
                        lazy_const_assigned.insert((dest.local, None));
                    }
                }
                _ => {}
            }
        }
    }

    let mut tracked_locals: Vec<Local> = switch_counts
        .into_iter()
        .filter_map(|(local, cnt)| {
            if cnt >= 2 || (cnt >= 1 && const_assigned.contains(&local)) {
                Some(local)
            } else {
                None
            }
        })
        .collect();
    tracked_locals.sort_by_key(|l| l.as_u32());

    let mut tracked_lazy: Vec<((Local, Option<u32>), u8)> = lazy_switch_counts
        .into_iter()
        .filter_map(|(slot, (cnt, nv))| {
            if nv >= 2 && (cnt >= 2 || (cnt >= 1 && lazy_const_assigned.contains(&slot))) {
                Some((slot, nv))
            } else {
                None
            }
        })
        .collect();
    tracked_lazy.sort_by_key(|((l, f), _)| (l.as_u32(), f.unwrap_or(u32::MAX)));

    if tracked_locals.is_empty() && tracked_lazy.is_empty() {
        return (decl_meta, front_inserts);
    }

    let mut pred_id_by_local: FxHashMap<Local, u32> = FxHashMap::default();
    for (i, &l) in tracked_locals.iter().enumerate() {
        let id = i as u32;
        pred_id_by_local.insert(l, id);
        decl_meta.insert(id, (2, false));
    }

    let mut lazy_pred_id_by_slot: FxHashMap<(Local, Option<u32>), (u32, u8)> = FxHashMap::default();
    let base_lazy_id = tracked_locals.len() as u32;
    for (offset, (slot, nv)) in tracked_lazy.into_iter().enumerate() {
        let id = base_lazy_id + offset as u32;
        lazy_pred_id_by_slot.insert(slot, (id, nv));
        decl_meta.insert(id, (nv, true));
    }

    for (bb_idx, bb) in body.basic_blocks.iter_enumerated() {
        if bb.is_cleanup && !include_cleanup_bool_preds {
            continue;
        }
        let bb_id = bb_idx.index();
        for stmt in &bb.statements {
            match &stmt.kind {
                StatementKind::SetDiscriminant {
                    place,
                    variant_index,
                } => {
                    if bb.is_cleanup {
                        continue;
                    }
                    let slot = match coro_layout.and_then(|cl| cl.resolve_place(body, place)) {
                        Some(CoroutinePlaceSlot::SavedLocal { saved_local, .. }) => {
                            Some((place.local, Some(encode_saved_local(saved_local))))
                        }
                        _ if place.projection.is_empty() => Some((place.local, None)),
                        _ => None,
                    };
                    if let Some(s) = slot
                        && let Some(&(pred_id, _)) = lazy_pred_id_by_slot.get(&s)
                        && let Some(variant) = enum_slot_info
                            .get(&s)
                            .and_then(|info| info.variant_to_slot.get(&variant_index.as_u32()).copied())
                        && let Some(cir_blk) = blocks.get_mut(bb_id)
                    {
                        cir_blk.ops.push(CirStmtOp::PredicateAssign {
                            pred_id,
                            variant: Some(variant),
                            anchor: cir_blk.anchor,
                        });
                    }
                }
                StatementKind::Assign(assign) => {
                    let (dest, rvalue) = &**assign;
                    // Taking `&mut` / `*mut` to a tracked bool or lazy enum/coro-bool
                    // slot may mutate it indirectly, so invalidate (havoc) the predicate.
                    if let Rvalue::Ref(_, BorrowKind::Mut { .. }, borrowed)
                    | Rvalue::RawPtr(RawPtrKind::Mut, borrowed) = rvalue
                    {
                        if borrowed.projection.is_empty()
                            && let Some(&pred_id) = pred_id_by_local.get(&borrowed.local)
                            && let Some(cir_blk) = blocks.get_mut(bb_id)
                        {
                            cir_blk.ops.push(CirStmtOp::PredicateAssign {
                                pred_id,
                                variant: None,
                                anchor: cir_blk.anchor,
                            });
                        } else if !bb.is_cleanup {
                            let slot = match coro_layout
                                .and_then(|cl| cl.resolve_place(body, borrowed))
                            {
                                Some(CoroutinePlaceSlot::SavedLocal { saved_local, .. }) => {
                                    Some((borrowed.local, Some(encode_saved_local(saved_local))))
                                }
                                _ if borrowed.projection.is_empty() => Some((borrowed.local, None)),
                                _ => None,
                            };
                            if let Some(s) = slot
                                && let Some(&(pred_id, _)) = lazy_pred_id_by_slot.get(&s)
                                && let Some(cir_blk) = blocks.get_mut(bb_id)
                            {
                                cir_blk.ops.push(CirStmtOp::PredicateAssign {
                                    pred_id,
                                    variant: None,
                                    anchor: cir_blk.anchor,
                                });
                            }
                        }
                    }

                    if dest.projection.is_empty()
                        && let Some(&pred_id) = pred_id_by_local.get(&dest.local)
                    {
                        let variant = match rvalue {
                            Rvalue::Use(Operand::Constant(c), _) => c
                                .const_
                                .try_to_scalar_int()
                                .and_then(|s| {
                                    (s.to_bits(s.size()) <= 1).then_some(s.to_bits(s.size()) as u8)
                                }),
                            Rvalue::Use(Operand::Copy(src) | Operand::Move(src), _)
                                if src.projection.is_empty()
                                    && resolve_safe_copy_root(src.local, &safe_copy_source)
                                        == dest.local =>
                            {
                                continue;
                            }
                            _ => None,
                        };
                        if let Some(cir_blk) = blocks.get_mut(bb_id) {
                            cir_blk.ops.push(CirStmtOp::PredicateAssign {
                                pred_id,
                                variant,
                                anchor: cir_blk.anchor,
                            });
                        }
                    } else if !bb.is_cleanup {
                        let slot = match coro_layout.and_then(|cl| cl.resolve_place(body, dest)) {
                            Some(CoroutinePlaceSlot::SavedLocal { saved_local, .. }) => {
                                Some((dest.local, Some(encode_saved_local(saved_local))))
                            }
                            _ if dest.projection.is_empty() => Some((dest.local, None)),
                            _ => None,
                        };
                        if let Some(s) = slot
                            && let Some(&(pred_id, nv)) = lazy_pred_id_by_slot.get(&s)
                        {
                            let variant = if let Some(info) = enum_slot_info.get(&s) {
                                match rvalue {
                                    Rvalue::Aggregate(kind, _) => match &**kind {
                                        AggregateKind::Adt(_, vidx, _, _, _) => {
                                            info.variant_to_slot.get(&vidx.as_u32()).copied()
                                        }
                                        _ => None,
                                    },
                                    Rvalue::Use(Operand::Constant(c), _) => c
                                        .const_
                                        .try_to_scalar_int()
                                        .and_then(|si| {
                                            info.discr_to_slot.get(&si.to_bits(si.size())).copied()
                                        }),
                                    _ => None,
                                }
                            } else {
                                match rvalue {
                                    Rvalue::Use(Operand::Constant(c), _) => c
                                        .const_
                                        .try_to_scalar_int()
                                        .and_then(|si| {
                                            let b = si.to_bits(si.size());
                                            (b < nv as u128).then_some(b as u8)
                                        }),
                                    _ => None,
                                }
                            };
                            if let Some(cir_blk) = blocks.get_mut(bb_id) {
                                cir_blk.ops.push(CirStmtOp::PredicateAssign {
                                    pred_id,
                                    variant,
                                    anchor: cir_blk.anchor,
                                });
                            }
                        }
                    }
                }
                _ => {}
            }
        }

        if let TerminatorKind::Call {
            destination,
            target: Some(tgt),
            ..
        } = &bb.terminator.kind
            && let Some(tgt_blk) = blocks.get_mut(tgt.index())
        {
            if destination.projection.is_empty()
                && let Some(&pred_id) = pred_id_by_local.get(&destination.local)
            {
                tgt_blk.ops.insert(
                    0,
                    CirStmtOp::PredicateAssign {
                        pred_id,
                        variant: None,
                        anchor: tgt_blk.anchor,
                    },
                );
                *front_inserts.entry(tgt.index()).or_insert(0) += 1;
            } else if !bb.is_cleanup {
                let slot = match coro_layout.and_then(|cl| cl.resolve_place(body, destination)) {
                    Some(CoroutinePlaceSlot::SavedLocal { saved_local, .. }) => {
                        Some((destination.local, Some(encode_saved_local(saved_local))))
                    }
                    _ if destination.projection.is_empty() => Some((destination.local, None)),
                    _ => None,
                };
                if let Some(s) = slot
                    && let Some(&(pred_id, _)) = lazy_pred_id_by_slot.get(&s)
                {
                    tgt_blk.ops.insert(
                        0,
                        CirStmtOp::PredicateAssign {
                            pred_id,
                            variant: None,
                            anchor: tgt_blk.anchor,
                        },
                    );
                    *front_inserts.entry(tgt.index()).or_insert(0) += 1;
                }
            }
        }

        if let TerminatorKind::SwitchInt { discr, targets } = &bb.terminator.kind
            && !(is_coroutine && bb_id == 0)
            && let Some(p) = discr.place()
            && p.projection.is_empty()
        {
            let root = resolve_safe_copy_root(p.local, &safe_copy_source);
            let is_neg = negated_bool_source.contains_key(&root);
            let bool_root = negated_bool_source.get(&root).copied().unwrap_or(root);
            if !bb.is_cleanup
                && let Some(&slot) = coro_bool_source.get(&bool_root)
                && let Some(&(pred_id, _)) = lazy_pred_id_by_slot.get(&slot)
                && let Some(cir_blk) = blocks.get_mut(bb_id)
                && let CirTerminator::Switch {
                    targets: cir_targets,
                    predicate_guard,
                    ..
                } = &mut cir_blk.term
                && predicate_guard.is_none()
            {
                let mut bb_variant: FxHashMap<u32, Option<u8>> = FxHashMap::default();
                let mut explicit_vals = Vec::new();
                for (val, b) in targets.iter() {
                    let v = (val <= 1).then_some(if is_neg { 1 - val as u8 } else { val as u8 });
                    explicit_vals.push(val);
                    bb_variant
                        .entry(b.as_u32())
                        .and_modify(|e| {
                            if *e != v {
                                *e = None;
                            }
                        })
                        .or_insert(v);
                }
                if explicit_vals.len() == 1 && explicit_vals[0] <= 1 {
                    let raw_other = 1 - explicit_vals[0] as u8;
                    let other_v = Some(if is_neg { 1 - raw_other } else { raw_other });
                    let other_bb = targets.otherwise().as_u32();
                    bb_variant
                        .entry(other_bb)
                        .and_modify(|e| {
                            if *e != other_v {
                                *e = None;
                            }
                        })
                        .or_insert(other_v);
                }
                let guards: Vec<Option<u8>> = cir_targets
                    .iter()
                    .map(|t| bb_variant.get(t).copied().flatten())
                    .collect();
                if guards.iter().any(Option::is_some) {
                    *predicate_guard = Some((pred_id, guards));
                }
            } else if let Some(&pred_id) = pred_id_by_local.get(&bool_root)
                && let Some(cir_blk) = blocks.get_mut(bb_id)
                && let CirTerminator::Switch {
                    targets: cir_targets,
                    predicate_guard,
                    ..
                } = &mut cir_blk.term
            {
                let mut bb_variant: FxHashMap<u32, Option<u8>> = FxHashMap::default();
                let mut explicit_vals = Vec::new();
                for (val, b) in targets.iter() {
                    let v = (val <= 1).then_some(if is_neg { 1 - val as u8 } else { val as u8 });
                    explicit_vals.push(val);
                    bb_variant
                        .entry(b.as_u32())
                        .and_modify(|e| {
                            if *e != v {
                                *e = None;
                            }
                        })
                        .or_insert(v);
                }
                if explicit_vals.len() == 1 && explicit_vals[0] <= 1 {
                    let raw_other = 1 - explicit_vals[0] as u8;
                    let other_v = Some(if is_neg { 1 - raw_other } else { raw_other });
                    let other_bb = targets.otherwise().as_u32();
                    bb_variant
                        .entry(other_bb)
                        .and_modify(|e| {
                            if *e != other_v {
                                *e = None;
                            }
                        })
                        .or_insert(other_v);
                }
                let guards: Vec<Option<u8>> = cir_targets
                    .iter()
                    .map(|t| bb_variant.get(t).copied().flatten())
                    .collect();
                if guards.iter().any(Option::is_some) {
                    *predicate_guard = Some((pred_id, guards));
                }
            } else if !bb.is_cleanup
                && let Some((slot, info)) = discr_source.get(&root)
                && let Some(&(pred_id, nv)) = lazy_pred_id_by_slot.get(slot)
                && let Some(cir_blk) = blocks.get_mut(bb_id)
                && let CirTerminator::Switch {
                    targets: cir_targets,
                    predicate_guard,
                    ..
                } = &mut cir_blk.term
                && predicate_guard.is_none()
            {
                let mut bb_variant: FxHashMap<u32, Option<u8>> = FxHashMap::default();
                let mut seen_slots = FxHashSet::default();
                for (val, b) in targets.iter() {
                    let v = info.discr_to_slot.get(&val).copied();
                    if let Some(sv) = v {
                        seen_slots.insert(sv);
                    }
                    bb_variant
                        .entry(b.as_u32())
                        .and_modify(|e| {
                            if *e != v {
                                *e = None;
                            }
                        })
                        .or_insert(v);
                }
                let missing: Vec<u8> = (0..nv).filter(|sv| !seen_slots.contains(sv)).collect();
                if missing.len() == 1 {
                    let other_v = Some(missing[0]);
                    let other_bb = targets.otherwise().as_u32();
                    bb_variant
                        .entry(other_bb)
                        .and_modify(|e| {
                            if *e != other_v {
                                *e = None;
                            }
                        })
                        .or_insert(other_v);
                }
                let guards: Vec<Option<u8>> = cir_targets
                    .iter()
                    .map(|t| bb_variant.get(t).copied().flatten())
                    .collect();
                if guards.iter().any(Option::is_some) {
                    *predicate_guard = Some((pred_id, guards));
                }
            }
        }
    }
    (decl_meta, front_inserts)
}

fn populate_channel_recv_eof_targets<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &'tcx Body<'tcx>,
    is_coroutine: bool,
    blocks: &mut [CirBlock],
) {
    let mut updates: Vec<(usize, u32, usize, u32)> = Vec::new();
    for recv_idx in 0..blocks.len() {
        let Some(mut cur_bb) = (match &blocks[recv_idx].term {
            CirTerminator::ChannelRecv {
                target: Some(t),
                eof_target: None,
                ..
            } => Some(*t),
            _ => None,
        }) else {
            continue;
        };

        let mut tracked_locals: FxHashSet<Local> = FxHashSet::default();
        if let Some(recv_bb) = body.basic_blocks.get(BasicBlock::from_usize(recv_idx))
            && let TerminatorKind::Call { destination, .. } = &recv_bb.terminator.kind
        {
            tracked_locals.insert(destination.local);
        }
        if tracked_locals.is_empty() {
            continue;
        }

        let mut visited = FxHashSet::default();
        for _hop in 0..8 {
            if !visited.insert(cur_bb) {
                break;
            }
            let cur_usize = cur_bb as usize;
            let Some(mir_bb) = body.basic_blocks.get(BasicBlock::from_usize(cur_usize)) else {
                break;
            };
            if mir_bb.is_cleanup || (is_coroutine && cur_usize == 0) {
                break;
            }

            for stmt in &mir_bb.statements {
                if let StatementKind::Assign(assign) = &stmt.kind {
                    let (dest, rv) = &**assign;
                    let src_local = match rv {
                        Rvalue::Use(Operand::Move(p) | Operand::Copy(p), _)
                        | Rvalue::Ref(_, _, p)
                        | Rvalue::CopyForDeref(p)
                        | Rvalue::Cast(_, Operand::Move(p) | Operand::Copy(p), _) => Some(p.local),
                        _ => None,
                    };
                    if let Some(sl) = src_local
                        && tracked_locals.contains(&sl)
                    {
                        tracked_locals.insert(dest.local);
                    }
                }
            }

            if let TerminatorKind::SwitchInt { discr, targets } = &mir_bb.terminator.kind
                && let Some(discr_p) = discr.place()
            {
                // Determine whether `discr_p` inspects an `Option`, `Result`, or `Poll` discriminant
                // derived from this `ChannelRecv` destination.
                let mut is_option_discr = false;
                let mut is_result_discr = false;
                let mut is_poll_discr = false;
                for stmt in &mir_bb.statements {
                    if let StatementKind::Assign(assign) = &stmt.kind
                        && assign.0.local == discr_p.local
                        && let Rvalue::Discriminant(adt_p) = &assign.1
                    {
                        let adt_ty = format!("{:?}", adt_p.ty(body, tcx).ty);
                        if adt_ty.contains("task::poll::Poll") || adt_ty.contains("Poll<") {
                            is_poll_discr = true;
                        } else if tracked_locals.contains(&adt_p.local)
                            && (adt_ty.contains("option::Option") || adt_ty.contains("Option<"))
                        {
                            is_option_discr = true;
                        } else if tracked_locals.contains(&adt_p.local)
                            && (adt_ty.contains("result::Result") || adt_ty.contains("Result<"))
                        {
                            is_result_discr = true;
                        }
                    }
                }
                if !is_option_discr && !is_result_discr && !is_poll_discr {
                    for b in targets.all_targets() {
                        if let Some(CirTerminator::Return {
                            is_poll_pending: true,
                            ..
                        }) = blocks.get(b.index()).map(|cb| &cb.term)
                        {
                            is_poll_discr = true;
                            break;
                        }
                    }
                }
                if is_poll_discr {
                    // Advance along Poll::Ready (discriminant 0), handling both
                    // explicit `0: bb_ready` and `[1: bb_pending, otherwise: bb_ready]`.
                    let ready_bb = targets
                        .iter()
                        .find(|(v, _)| *v == 0)
                        .map(|(_, b)| b.as_u32())
                        .or_else(|| {
                            let explicit: Vec<_> = targets.iter().collect();
                            if explicit.len() == 1 && explicit[0].0 == 1 {
                                Some(targets.otherwise().as_u32())
                            } else {
                                None
                            }
                        });
                    if let Some(ready_bb) = ready_bb {
                        cur_bb = ready_bb;
                        continue;
                    }
                    break;
                }
                if is_option_discr {
                    // Option::None is discriminant 0, Option::Some is discriminant 1.
                    let none_bb = targets
                        .iter()
                        .find(|(v, _)| *v == 0)
                        .map(|(_, b)| b.as_u32())
                        .or_else(|| {
                            let explicit: Vec<_> = targets.iter().collect();
                            if explicit.len() == 1 && explicit[0].0 == 1 {
                                Some(targets.otherwise().as_u32())
                            } else {
                                None
                            }
                        });
                    if let Some(eof_bb) = none_bb {
                        updates.push((recv_idx, eof_bb, cur_usize, eof_bb));
                    }
                    break;
                }
                if is_result_discr {
                    // Result::Ok is discriminant 0, Result::Err is discriminant 1.
                    let err_bb = targets
                        .iter()
                        .find(|(v, _)| *v == 1)
                        .map(|(_, b)| b.as_u32())
                        .or_else(|| {
                            let explicit: Vec<_> = targets.iter().collect();
                            if explicit.len() == 1 && explicit[0].0 == 0 {
                                Some(targets.otherwise().as_u32())
                            } else {
                                None
                            }
                        });
                    if let Some(eof_bb) = err_bb {
                        updates.push((recv_idx, eof_bb, cur_usize, eof_bb));
                    }
                    break;
                }
            }

            match blocks.get(cur_usize).map(|b| &b.term) {
                Some(CirTerminator::Goto { target }) => {
                    cur_bb = *target;
                }
                Some(CirTerminator::Drop { target: Some(t), .. })
                | Some(CirTerminator::Fallthrough { target: Some(t), .. })
                | Some(CirTerminator::Call { target: Some(t), .. }) => {
                    cur_bb = *t;
                }
                _ => break,
            }
        }
    }

    for (recv_idx, eof_bb, sw_idx, strip_bb) in updates {
        if let CirTerminator::ChannelRecv { eof_target, .. } = &mut blocks[recv_idx].term {
            *eof_target = Some(eof_bb);
        }
        if let Some(sw_blk) = blocks.get_mut(sw_idx)
            && let CirTerminator::Switch {
                targets,
                predicate_guard,
                ..
            } = &mut sw_blk.term
            && targets.len() >= 2
            && targets.iter().any(|&t| t != strip_bb)
        {
            if let Some((_, guards)) = predicate_guard {
                let mut new_targets = Vec::with_capacity(targets.len());
                let mut new_guards = Vec::with_capacity(guards.len());
                for (idx, &t) in targets.iter().enumerate() {
                    if t != strip_bb {
                        new_targets.push(t);
                        if let Some(g) = guards.get(idx).copied() {
                            new_guards.push(g);
                        }
                    }
                }
                *targets = new_targets;
                *guards = new_guards;
            } else {
                targets.retain(|&t| t != strip_bb);
            }
        }
    }
}

fn collect_predicate_decls<'tcx>(
    _tcx: TyCtxt<'tcx>,
    _body: &'tcx Body<'tcx>,
    blocks: &[CirBlock],
    pred_meta: &FxHashMap<u32, (u8, bool)>,
) -> Vec<pn_backend::ir::CirPredicateDecl> {
    let mut ids: Vec<u32> = Vec::new();
    for blk in blocks {
        for op in &blk.ops {
            if let CirStmtOp::PredicateAssign { pred_id, .. } = op
                && !ids.contains(pred_id)
            {
                ids.push(*pred_id);
            }
        }
        if let CirTerminator::Switch {
            predicate_guard: Some((pred_id, _)),
            ..
        } = &blk.term
            && !ids.contains(pred_id)
        {
            ids.push(*pred_id);
        }
    }
    ids.sort_unstable();
    ids.into_iter()
        .map(|id| {
            let &(num_variants, lazy) = pred_meta.get(&id).unwrap_or(&(2, false));
            pn_backend::ir::CirPredicateDecl {
                id,
                num_variants,
                initial_variant: None,
                lazy,
            }
        })
        .collect()
}

/// Filters out MIR `cleanup`, `unwind`, and `panic` basic blocks (along with
/// pure non-concurrent predecessor blocks whose only paths lead into them)
/// strictly during MIR-to-CIR lowering, without mutating the underlying MIR
/// shared with PTA.
///
/// Surviving blocks retain their original MIR `CirBlock::id` so PTA `site_bb`
/// keys stay 100% aligned, and every CFG edge targeting a pruned block is
/// stripped cleanly (in lockstep with `Switch::predicate_guard`).
fn prune_unwind_panic_and_cleanup_blocks(blocks: &mut Vec<CirBlock>) {
    let mut pruned: FxHashSet<u32> = FxHashSet::default();
    for b in blocks.iter() {
        if b.is_cleanup || matches!(b.term, CirTerminator::Unwind { .. } | CirTerminator::Panic { .. }) {
            pruned.insert(b.id);
        }
    }
    if pruned.is_empty() {
        return;
    }

    // Backward fixed point: any non-entry block that does not touch concurrency
    // resources and whose non-empty CFG successors all lie in `pruned` (e.g.,
    // panic argument formatting blocks leading directly into `core::panicking::panic`)
    // is also error-only and pruned cleanly.
    loop {
        let mut changed = false;
        for b in blocks.iter() {
            if b.id == 0 || pruned.contains(&b.id) || cir_block_touches_resources(b) {
                continue;
            }
            let targets = cir_term_cfg_targets(&b.term);
            if !targets.is_empty() && targets.iter().all(|t| pruned.contains(t)) {
                pruned.insert(b.id);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    // Never prune entry block `bb0` (`CIR003`): if `bb0` itself is error-only,
    // convert it into a clean no-op return.
    if pruned.remove(&0)
        && let Some(entry) = blocks.iter_mut().find(|b| b.id == 0)
    {
        entry.is_cleanup = false;
        entry.ops.clear();
        entry.term = CirTerminator::Return {
            is_poll_pending: false,
            suspend_resume_bb: None,
            anchor: entry.anchor,
        };
    }

    blocks.retain(|b| !pruned.contains(&b.id));

    let ret_bb_id = blocks
        .iter()
        .map(|b| b.id)
        .max()
        .unwrap_or(0)
        .saturating_add(1);
    let mut needs_ret_bb = false;

    let strip_opt = |opt: &mut Option<u32>| {
        if opt.is_some_and(|t| pruned.contains(&t)) {
            *opt = None;
        }
    };
    let mut redirect_to_ret = |opt: &mut Option<u32>| {
        if opt.is_some_and(|t| pruned.contains(&t)) {
            *opt = Some(ret_bb_id);
            needs_ret_bb = true;
        }
    };

    for b in blocks.iter_mut() {
        let anchor = b.anchor;
        match &mut b.term {
            CirTerminator::Goto { target } => {
                if pruned.contains(target) {
                    b.term = CirTerminator::Return {
                        is_poll_pending: false,
                        suspend_resume_bb: None,
                        anchor,
                    };
                }
            }
            CirTerminator::Switch {
                targets,
                predicate_guard,
                ..
            } => {
                if targets.iter().any(|t| pruned.contains(t)) {
                    if let Some((_, guards)) = predicate_guard {
                        let mut new_targets = Vec::with_capacity(targets.len());
                        let mut new_guards = Vec::with_capacity(guards.len());
                        for (idx, &t) in targets.iter().enumerate() {
                            if !pruned.contains(&t) {
                                new_targets.push(t);
                                if let Some(g) = guards.get(idx).copied() {
                                    new_guards.push(g);
                                }
                            }
                        }
                        *targets = new_targets;
                        *guards = new_guards;
                    } else {
                        targets.retain(|t| !pruned.contains(t));
                    }
                }
                if targets.is_empty() {
                    b.term = CirTerminator::Return {
                        is_poll_pending: false,
                        suspend_resume_bb: None,
                        anchor,
                    };
                }
            }
            CirTerminator::Return {
                suspend_resume_bb, ..
            } => strip_opt(suspend_resume_bb),
            CirTerminator::LockAcquire { target, unwind, .. }
            | CirTerminator::Call { target, unwind, .. }
            | CirTerminator::DropGlueCall { target, unwind, .. } => {
                redirect_to_ret(target);
                *unwind = None;
            }
            CirTerminator::ChannelRecv {
                target, eof_target, ..
            } => {
                redirect_to_ret(target);
                strip_opt(eof_target);
            }
            CirTerminator::LockRelease { target, .. }
            | CirTerminator::SemaphoreAcquire { target, .. }
            | CirTerminator::SemaphoreRelease { target, .. }
            | CirTerminator::CondvarWait { target, .. }
            | CirTerminator::CondvarNotify { target, .. }
            | CirTerminator::TokioNotifyWait { target, .. }
            | CirTerminator::TokioNotifySignal { target, .. }
            | CirTerminator::ChannelSend { target, .. }
            | CirTerminator::ChannelClose { target, .. }
            | CirTerminator::ChannelClone { target, .. }
            | CirTerminator::BarrierWait { target, .. }
            | CirTerminator::OnceCall { target, .. }
            | CirTerminator::AtomicAccess { target, .. }
            | CirTerminator::Spawn { target, .. }
            | CirTerminator::Join { target, .. }
            | CirTerminator::RayonJoin { target, .. }
            | CirTerminator::AsyncCombinator { target, .. }
            | CirTerminator::AsyncTimerWait { target, .. }
            | CirTerminator::AsyncTimeout { target, .. }
            | CirTerminator::CancelUnsafeOp { target, .. }
            | CirTerminator::BlockingSyscall { target, .. }
            | CirTerminator::Drop { target, .. }
            | CirTerminator::Fallthrough { target, .. } => {
                redirect_to_ret(target);
            }
            CirTerminator::Unwind { .. } | CirTerminator::Panic { .. } => {
                b.term = CirTerminator::Return {
                    is_poll_pending: false,
                    suspend_resume_bb: None,
                    anchor,
                };
            }
            CirTerminator::CoroutineDrop { .. } | CirTerminator::Terminal { .. } => {}
        }
    }

    if needs_ret_bb {
        blocks.push(CirBlock {
            id: ret_bb_id,
            is_cleanup: false,
            ops: Vec::new(),
            term: CirTerminator::Return {
                is_poll_pending: false,
                suspend_resume_bb: None,
                anchor: SourceAnchorId::NONE,
            },
            anchor: SourceAnchorId::NONE,
        });
    }
}

fn cir_term_cfg_targets(term: &CirTerminator) -> Vec<u32> {
    match term {
        CirTerminator::Goto { target } => vec![*target],
        CirTerminator::Switch { targets, .. } => targets.clone(),
        CirTerminator::Unwind { cleanup_target, .. } => cleanup_target.into_iter().copied().collect(),
        CirTerminator::Panic { unwind, .. } => unwind.into_iter().copied().collect(),
        CirTerminator::LockAcquire { target, unwind, .. }
        | CirTerminator::Call { target, unwind, .. }
        | CirTerminator::DropGlueCall { target, unwind, .. } => {
            target.into_iter().chain(unwind.iter()).copied().collect()
        }
        CirTerminator::ChannelRecv {
            target, eof_target, ..
        } => target.into_iter().chain(eof_target.iter()).copied().collect(),
        CirTerminator::LockRelease { target, .. }
        | CirTerminator::SemaphoreAcquire { target, .. }
        | CirTerminator::SemaphoreRelease { target, .. }
        | CirTerminator::CondvarWait { target, .. }
        | CirTerminator::CondvarNotify { target, .. }
        | CirTerminator::TokioNotifyWait { target, .. }
        | CirTerminator::TokioNotifySignal { target, .. }
        | CirTerminator::ChannelSend { target, .. }
        | CirTerminator::ChannelClose { target, .. }
        | CirTerminator::ChannelClone { target, .. }
        | CirTerminator::BarrierWait { target, .. }
        | CirTerminator::OnceCall { target, .. }
        | CirTerminator::AtomicAccess { target, .. }
        | CirTerminator::Spawn { target, .. }
        | CirTerminator::Join { target, .. }
        | CirTerminator::RayonJoin { target, .. }
        | CirTerminator::AsyncCombinator { target, .. }
        | CirTerminator::AsyncTimerWait { target, .. }
        | CirTerminator::AsyncTimeout { target, .. }
        | CirTerminator::CancelUnsafeOp { target, .. }
        | CirTerminator::BlockingSyscall { target, .. }
        | CirTerminator::Drop { target, .. }
        | CirTerminator::Fallthrough { target, .. } => target.into_iter().copied().collect(),
        CirTerminator::Return { .. }
        | CirTerminator::CoroutineDrop { .. }
        | CirTerminator::Terminal { .. } => Vec::new(),
    }
}

fn cir_block_touches_resources(block: &CirBlock) -> bool {
    if block
        .ops
        .iter()
        .any(|op| matches!(op, CirStmtOp::SharedMemAccess { .. }))
    {
        return true;
    }
    match &block.term {
        CirTerminator::LockAcquire { .. }
        | CirTerminator::LockRelease { .. }
        | CirTerminator::SemaphoreAcquire { .. }
        | CirTerminator::SemaphoreRelease { .. }
        | CirTerminator::CondvarWait { .. }
        | CirTerminator::CondvarNotify { .. }
        | CirTerminator::TokioNotifyWait { .. }
        | CirTerminator::TokioNotifySignal { .. }
        | CirTerminator::ChannelSend { .. }
        | CirTerminator::ChannelRecv { .. }
        | CirTerminator::ChannelClose { .. }
        | CirTerminator::ChannelClone { .. }
        | CirTerminator::BarrierWait { .. }
        | CirTerminator::OnceCall { .. }
        | CirTerminator::AtomicAccess { .. }
        | CirTerminator::Spawn { .. }
        | CirTerminator::Join { .. }
        | CirTerminator::RayonJoin { .. }
        | CirTerminator::AsyncCombinator { .. }
        | CirTerminator::AsyncTimerWait { .. }
        | CirTerminator::AsyncTimeout { .. }
        | CirTerminator::CancelUnsafeOp { .. }
        | CirTerminator::BlockingSyscall { .. }
        | CirTerminator::CoroutineDrop { .. }
        | CirTerminator::DropGlueCall { .. } => true,
        CirTerminator::Return {
            is_poll_pending: true,
            ..
        } => true,
        CirTerminator::Call { callee_funcs, .. } => !callee_funcs.is_empty(),
        CirTerminator::Goto { .. }
        | CirTerminator::Switch { .. }
        | CirTerminator::Return {
            is_poll_pending: false,
            ..
        }
        | CirTerminator::Unwind { .. }
        | CirTerminator::Panic { .. }
        | CirTerminator::Drop { .. }
        | CirTerminator::Fallthrough { .. }
        | CirTerminator::Terminal { .. } => false,
    }
}

fn strip_cfg_back_edge(block: &mut CirBlock, head_bb: u32) {
    let fallback_anchor = block.anchor;
    match &mut block.term {
        CirTerminator::Goto { target } if *target == head_bb => {
            block.term = CirTerminator::Terminal {
                label: "cycle_cut".to_string(),
                anchor: fallback_anchor,
            };
        }
        CirTerminator::Switch {
            targets,
            predicate_guard,
            ..
        } => {
            if let Some((_, guards)) = predicate_guard {
                let mut new_targets = Vec::with_capacity(targets.len());
                let mut new_guards = Vec::with_capacity(guards.len());
                for (idx, &t) in targets.iter().enumerate() {
                    if t != head_bb {
                        new_targets.push(t);
                        if let Some(g) = guards.get(idx).copied() {
                            new_guards.push(g);
                        }
                    }
                }
                *targets = new_targets;
                *guards = new_guards;
                if !guards.iter().any(Option::is_some) {
                    *predicate_guard = None;
                }
            } else {
                targets.retain(|&t| t != head_bb);
            }
            if targets.is_empty() {
                block.term = CirTerminator::Terminal {
                    label: "cycle_cut".to_string(),
                    anchor: fallback_anchor,
                };
            }
        }
        CirTerminator::Unwind { cleanup_target, .. } => {
            if *cleanup_target == Some(head_bb) {
                *cleanup_target = None;
            }
        }
        CirTerminator::Panic { unwind, .. } => {
            if *unwind == Some(head_bb) {
                *unwind = None;
            }
        }
        CirTerminator::LockAcquire { target, unwind, .. }
        | CirTerminator::Call { target, unwind, .. }
        | CirTerminator::DropGlueCall { target, unwind, .. } => {
            if *target == Some(head_bb) {
                *target = None;
            }
            if *unwind == Some(head_bb) {
                *unwind = None;
            }
        }
        CirTerminator::ChannelRecv {
            target, eof_target, ..
        } => {
            if *target == Some(head_bb) {
                *target = None;
            }
            if *eof_target == Some(head_bb) {
                *eof_target = None;
            }
        }
        CirTerminator::LockRelease { target, .. }
        | CirTerminator::SemaphoreAcquire { target, .. }
        | CirTerminator::SemaphoreRelease { target, .. }
        | CirTerminator::CondvarWait { target, .. }
        | CirTerminator::CondvarNotify { target, .. }
        | CirTerminator::TokioNotifyWait { target, .. }
        | CirTerminator::TokioNotifySignal { target, .. }
        | CirTerminator::ChannelSend { target, .. }
        | CirTerminator::ChannelClose { target, .. }
        | CirTerminator::ChannelClone { target, .. }
        | CirTerminator::BarrierWait { target, .. }
        | CirTerminator::OnceCall { target, .. }
        | CirTerminator::AtomicAccess { target, .. }
        | CirTerminator::Spawn { target, .. }
        | CirTerminator::Join { target, .. }
        | CirTerminator::RayonJoin { target, .. }
        | CirTerminator::AsyncCombinator { target, .. }
        | CirTerminator::AsyncTimerWait { target, .. }
        | CirTerminator::AsyncTimeout { target, .. }
        | CirTerminator::CancelUnsafeOp { target, .. }
        | CirTerminator::BlockingSyscall { target, .. }
        | CirTerminator::Drop { target, .. }
        | CirTerminator::Fallthrough { target, .. } => {
            if *target == Some(head_bb) {
                *target = None;
            }
        }
        CirTerminator::Goto { .. }
        | CirTerminator::Return { .. }
        | CirTerminator::CoroutineDrop { .. }
        | CirTerminator::Terminal { .. } => {}
    }
}

/// Apply `CycleRetentionPolicy` on extracted CIR blocks using DFS back-edge
/// detection and natural-loop reverse BFS.
pub fn apply_cfg_cycle_policy(blocks: &mut [CirBlock], policy: CycleRetentionPolicy) {
    if blocks.is_empty() || matches!(policy, CycleRetentionPolicy::KeepAll) {
        return;
    }

    let id_to_idx: FxHashMap<u32, usize> = blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.id, i))
        .collect();
    let mut succs: Vec<Vec<usize>> = vec![Vec::new(); blocks.len()];
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); blocks.len()];
    for (u_idx, blk) in blocks.iter().enumerate() {
        for tgt in cir_term_cfg_targets(&blk.term) {
            if let Some(&v_idx) = id_to_idx.get(&tgt) {
                succs[u_idx].push(v_idx);
                preds[v_idx].push(u_idx);
            }
        }
    }

    let mut color = vec![0u8; blocks.len()];
    let mut back_edges: Vec<(usize, usize)> = Vec::new();
    let entry_idx = id_to_idx.get(&0).copied().unwrap_or(0);
    let mut dfs_stack: Vec<(usize, usize)> = vec![(entry_idx, 0)];
    color[entry_idx] = 1;

    while let Some((u_idx, edge_pos)) = dfs_stack.last_mut() {
        let u = *u_idx;
        if *edge_pos < succs[u].len() {
            let v = succs[u][*edge_pos];
            *edge_pos += 1;
            if color[v] == 1 {
                back_edges.push((u, v));
            } else if color[v] == 0 {
                color[v] = 1;
                dfs_stack.push((v, 0));
            }
        } else {
            color[u] = 2;
            dfs_stack.pop();
        }
    }

    for (tail_idx, head_idx) in back_edges {
        if matches!(policy, CycleRetentionPolicy::ResourceTouching) {
            let mut loop_nodes: FxHashSet<usize> = FxHashSet::default();
            loop_nodes.insert(head_idx);
            loop_nodes.insert(tail_idx);
            let mut queue = VecDeque::new();
            if tail_idx != head_idx {
                queue.push_back(tail_idx);
            }
            while let Some(cur) = queue.pop_front() {
                for &pred_idx in &preds[cur] {
                    if color[pred_idx] != 0 && loop_nodes.insert(pred_idx) {
                        queue.push_back(pred_idx);
                    }
                }
            }
            if loop_nodes
                .iter()
                .any(|&idx| cir_block_touches_resources(&blocks[idx]))
            {
                continue;
            }
        }
        let head_bb = blocks[head_idx].id;
        strip_cfg_back_edge(&mut blocks[tail_idx], head_bb);
    }
}

#[allow(clippy::too_many_arguments)]
fn lower_mir_terminator<'tcx>(
    tcx: TyCtxt<'tcx>,
    callgraph: &CallGraph<'tcx>,
    func_id_by_def: &FxHashMap<DefId, u32>,
    instance_id: InstanceId,
    func_id: u32,
    instance: &Instance<'tcx>,
    body: &'tcx Body<'tcx>,
    bb_idx: BasicBlock,
    term: &rustc_middle::mir::Terminator<'tcx>,
    is_coroutine: bool,
    coro_layout: Option<&CoroutineLayoutResolver<'tcx>>,
    detected_channel_bounds: DetectedChannelBounds,
    key_api_regex: &KeyApiRegex,
    expansion_policy: &CrateExpansionPolicy,
    blocking: &BlockingCollector<'_, '_, 'tcx>,
    local_ref_source: &FxHashMap<Local, Local>,
    local_copy_source: &FxHashMap<Local, (Local, Option<u32>)>,
    ssa_eligible_locals: &FxHashSet<Local>,
    const_usize_locals: &FxHashMap<Local, u32>,
    select_out_discr_locals: &FxHashSet<Local>,
    future_origins: &FxHashMap<PlaceSlot, FutureState>,
    tuple_branch_durations: &FxHashMap<PlaceSlot, Vec<Option<u64>>>,
    tuple_branch_barriers: &FxHashMap<PlaceSlot, Vec<Option<(AliasKey, u16)>>>,
    closure_tuple_upvar: &FxHashMap<Local, PlaceSlot>,
    joinhandle_vec_locals: &FxHashSet<Local>,
    vec_alias_source: &mut FxHashMap<Local, Local>,
    iter_vec_source: &mut FxHashMap<Local, Local>,
    option_vec_source: &mut FxHashMap<Local, Local>,
    handle_vec_source: &mut FxHashMap<Local, Local>,
    pushed_handle_to_vec: &FxHashMap<Local, u32>,
    poll_dest_to_guards: &FxHashMap<Local, Vec<(Local, Option<u32>)>>,
    guard_canonical_slot: &FxHashMap<(Local, Option<u32>), (Local, Option<u32>)>,
    channel_pair_by_local: &FxHashMap<Local, Spur>,
    barrier_init_parties: &FxHashMap<Local, u16>,
    condvar_wait_slots: &FxHashSet<(Local, Option<u32>)>,
    tokio_guards: &mut FxHashMap<(Local, Option<u32>), (LockKind, AliasKey)>,
    sem_permits: &mut FxHashMap<(Local, Option<u32>), (u16, AliasKey)>,
    union_drop_releases: &[CirDropRelease],
    local_var_names: &FxHashMap<Local, Spur>,
    db: &mut DiagnosticDb,
    ops: &mut Vec<CirStmtOp>,
    shared_mem_registry: &crate::frontend::shared_mem::SharedMemRecognizerRegistry<'tcx>,
    interior_mut_shared_locals: &mut FxHashSet<Local>,
    all_alias_keys: &mut Vec<AliasKey>,
    shared_mem_alias_keys: &mut FxHashSet<AliasKey>,
    any_concurrent: &mut bool,
) -> CirTerminator {
    let def_id = instance.def_id();
    let anchor = intern_span(tcx, db, def_id, term.source_info.span, None);
    match &term.kind {
        TerminatorKind::Goto { target, .. } => CirTerminator::Goto {
            target: target.as_u32(),
        },
        TerminatorKind::SwitchInt { discr, targets } => {
            let is_select_switch = discr.place().is_some_and(|p| {
                select_out_discr_locals.contains(&p.local)
                    || local_copy_source
                        .get(&p.local)
                        .is_some_and(|(src, _)| select_out_discr_locals.contains(src))
                    || format!("{:?}", p.ty(body, tcx).ty).contains("__tokio_select_util")
            });
            let valid_targets: Vec<u32> = targets
                .all_targets()
                .iter()
                .copied()
                .filter(|&b| {
                    !matches!(body.basic_blocks[b].terminator.kind, TerminatorKind::Unreachable)
                        && (!is_select_switch
                            || !is_select_disabled_panic_block(tcx, body, b, key_api_regex))
                })
                .map(|b| b.as_u32())
                .collect();
            let final_targets = if valid_targets.is_empty() {
                targets.all_targets().iter().map(|b| b.as_u32()).collect()
            } else {
                valid_targets
            };
            CirTerminator::Switch {
                targets: final_targets,
                is_coroutine_entry_dispatch: bb_idx.index() == 0 && is_coroutine,
                predicate_guard: None,
            }
        }
        TerminatorKind::Return => {
            if is_coroutine && block_sets_poll_pending(tcx, body, bb_idx) {
                let cont = find_suspend_continuation(body, bb_idx).map(|b| b.as_u32());
                CirTerminator::Return {
                    is_poll_pending: true,
                    suspend_resume_bb: cont,
                    anchor,
                }
            } else {
                CirTerminator::Return {
                    is_poll_pending: false,
                    suspend_resume_bb: None,
                    anchor,
                }
            }
        }
        TerminatorKind::Assert { target, .. } => CirTerminator::Fallthrough {
            target: Some(target.as_u32()),
            label: "assert".to_string(),
        },
        TerminatorKind::FalseEdge { real_target, .. } => CirTerminator::Fallthrough {
            target: Some(real_target.as_u32()),
            label: "false_edge".to_string(),
        },
        TerminatorKind::FalseUnwind { real_target, .. } => CirTerminator::Fallthrough {
            target: Some(real_target.as_u32()),
            label: "false_unwind".to_string(),
        },
        TerminatorKind::Yield { resume, .. } => CirTerminator::Fallthrough {
            target: Some(resume.as_u32()),
            label: "yield".to_string(),
        },
        TerminatorKind::InlineAsm { targets, .. } => {
            if let Some(t) = targets.first() {
                CirTerminator::Fallthrough {
                    target: Some(t.as_u32()),
                    label: "inline_asm".to_string(),
                }
            } else {
                CirTerminator::Terminal {
                    label: "inline_asm_noreturn".into(),
                    anchor,
                }
            }
        }
        TerminatorKind::Unreachable => CirTerminator::Terminal {
            label: "unreachable".into(),
            anchor,
        },
        TerminatorKind::UnwindResume => CirTerminator::Unwind {
            cleanup_target: None,
            anchor,
        },
        TerminatorKind::UnwindTerminate(_) => CirTerminator::Panic {
            unwind: None,
            anchor,
        },
        TerminatorKind::CoroutineDrop => CirTerminator::CoroutineDrop {
            releases: union_drop_releases.to_vec(),
            anchor,
        },
        TerminatorKind::TailCall { .. } => CirTerminator::Terminal {
            label: "tail_call".into(),
            anchor,
        },
        TerminatorKind::Drop {
            place,
            target,
            ..
        } => {
            let unwind_bb: Option<u32> = None;
            let field = canonical_place_field(coro_layout, body, place);
            let drop_ty = match coro_layout.and_then(|cl| cl.resolve_place(body, place)) {
                Some(CoroutinePlaceSlot::SavedLocal { ty, .. }) => ty,
                _ => crate::util::safe_instantiate_mir_ty(tcx, *instance, TypingEnv::post_analysis_no_rigid_aliases(tcx, def_id), place.ty(body, tcx).ty),
            };
            let gid = LockGuardId::with_field(instance_id, place.local, field);
            if (field.is_none() || LockGuardTy::from_local_ty(drop_ty, tcx).is_some())
                && let Some(info) = blocking.lockguards.get(&gid)
            {
                *any_concurrent = true;
                return CirTerminator::LockRelease {
                    guard_key: AliasKey::with_field(func_id, place.local.as_u32(), field),
                    kind: map_sync_lock_kind(&info.lockguard_ty),
                    target: Some(target.as_u32()),
                    is_cleanup: body.basic_blocks[bb_idx].is_cleanup,
                    anchor,
                };
            }
            if is_tokio_guard_ty(tcx, drop_ty, key_api_regex) {
                let (cl, cf) = guard_canonical_slot
                    .get(&(place.local, field))
                    .copied()
                    .unwrap_or((place.local, field));
                if let Some((kind, _)) = tokio_guards
                    .get(&(cl, cf))
                    .or_else(|| tokio_guards.get(&(place.local, field)))
                    .copied()
                {
                    *any_concurrent = true;
                    return CirTerminator::LockRelease {
                        guard_key: AliasKey::with_field(func_id, cl.as_u32(), cf),
                        kind,
                        target: Some(target.as_u32()),
                        is_cleanup: body.basic_blocks[bb_idx].is_cleanup,
                        anchor,
                    };
                }
            }
            if is_tokio_semaphore_permit_ty(tcx, drop_ty, key_api_regex) {
                let (cl, cf) = guard_canonical_slot
                    .get(&(place.local, field))
                    .copied()
                    .unwrap_or((place.local, field));
                if let Some((permits, _)) = sem_permits
                    .get(&(cl, cf))
                    .or_else(|| sem_permits.get(&(place.local, field)))
                    .copied()
                {
                    *any_concurrent = true;
                    return CirTerminator::SemaphoreRelease {
                        permit_key: AliasKey::with_field(func_id, cl.as_u32(), cf),
                        permits,
                        target: Some(target.as_u32()),
                        is_cleanup: body.basic_blocks[bb_idx].is_cleanup,
                        anchor,
                    };
                }
            }
            if !body.basic_blocks[bb_idx].is_cleanup
                && let Some(PrimitiveLocalTag::ChannelEndpoint {
                    endpoint,
                    pair_key,
                    ..
                }) = classify_channel_local(
                    tcx,
                    db,
                    drop_ty,
                    detected_channel_bounds,
                    key_api_regex,
                )
            {
                *any_concurrent = true;
                return CirTerminator::ChannelClose {
                    chan_key: AliasKey::with_field(func_id, place.local.as_u32(), field),
                    pair_key: Some(pair_key),
                    is_receiver: matches!(endpoint, ChannelEndpoint::Receiver),
                    target: Some(target.as_u32()),
                    anchor,
                };
            }
            if !body.basic_blocks[bb_idx].is_cleanup
                && !matches!(place.ty(body, tcx).ty.kind(), TyKind::Ref(..))
                && let Some(&pair_key) = channel_pair_by_local.get(&place.local)
            {
                let ty_s = format!("{:?}", place.ty(body, tcx).ty);
                if ty_s.contains("Sender") || ty_s.contains("Receiver") {
                    *any_concurrent = true;
                    return CirTerminator::ChannelClose {
                        chan_key: AliasKey::new(func_id, place.local.as_u32()),
                        pair_key: Some(pair_key),
                        is_receiver: !ty_s.contains("Sender") && ty_s.contains("Receiver"),
                        target: Some(target.as_u32()),
                        anchor,
                    };
                }
            }
            let drop_typing_env = TypingEnv::post_analysis_no_rigid_aliases(tcx, def_id);
            let mut callee_funcs: Vec<u32> = Vec::new();
            for (dtor_did, dtor_substs) in collect_custom_drop_defs_matching(
                tcx,
                drop_typing_env,
                drop_ty,
                0,
                &|did| func_id_by_def.contains_key(&did),
            ) {
                if let Some(inst) =
                    crate::util::safe_resolve_instance(tcx, drop_typing_env, dtor_did, dtor_substs)
                    && let Some(&fid) = func_id_by_def.get(&inst.def_id())
                    && !callee_funcs.contains(&fid)
                {
                    callee_funcs.push(fid);
                }
            }
            if !callee_funcs.is_empty() {
                *any_concurrent = true;
                return CirTerminator::DropGlueCall {
                    callee_funcs,
                    local: place.local.as_u32(),
                    is_cleanup: body.basic_blocks[bb_idx].is_cleanup,
                    target: Some(target.as_u32()),
                    unwind: unwind_bb,
                    anchor,
                };
            }
            CirTerminator::Drop {
                local: place.local.as_u32(),
                target: Some(target.as_u32()),
                anchor,
            }
        }
        TerminatorKind::Call {
            func,
            args,
            destination,
            target,
            ..
        } => {
            let target_bb = target.map(|b| b.as_u32());
            let unwind_bb: Option<u32> = None;
            let call_typing_env = TypingEnv::post_analysis_no_rigid_aliases(tcx, def_id);
            let callee_ty = crate::util::safe_instantiate_mir_ty(tcx, *instance, call_typing_env, func.ty(body, tcx));
            let (callee_def_id, resolved_callee_def_id, callee_substs) = match callee_ty.kind() {
                TyKind::FnPtr(..) => {
                    let callee_funcs: Vec<u32> = callgraph
                        .get_indirect_callees(def_id, bb_idx)
                        .iter()
                        .filter_map(|cd| func_id_by_def.get(cd).copied())
                        .collect();
                    if !callee_funcs.is_empty() {
                        *any_concurrent = true;
                    }
                    return CirTerminator::Call {
                        callee_funcs,
                        callee_name: db.intern("<fn_ptr>"),
                        target: target_bb,
                        unwind: unwind_bb,
                        anchor,
                    };
                }
                TyKind::FnDef(id, substs) => {
                    let substs = substs.skip_binder();
                    let resolved =
                        crate::util::safe_resolve_instance(tcx, call_typing_env, *id, substs)
                            .map(|inst| inst.def_id());
                    (*id, resolved, Some(substs))
                }
                TyKind::Closure(id, _) => (*id, Some(*id), None),
                _ => {
                    return CirTerminator::Call {
                        callee_funcs: Vec::new(),
                        callee_name: db.intern("<unknown_call>"),
                        target: target_bb,
                        unwind: unwind_bb,
                        anchor,
                    };
                }
            };

            let callee_fmt = format_name(callee_def_id);
            let callee_def_path = tcx.def_path_str(callee_def_id);
            let callee_sym = db.intern(&callee_def_path);

            if !body.basic_blocks[bb_idx].is_cleanup {
                for ev in shared_mem_registry.recognize_call(
                    tcx,
                    *instance,
                    call_typing_env,
                    body,
                    callee_def_id,
                    &callee_def_path,
                    callee_substs,
                    args,
                    destination,
                    const_usize_locals,
                    expansion_policy,
                ) {
                    emit_shared_mem_event(
                        body,
                        func_id,
                        bb_idx.as_u32(),
                        ssa_eligible_locals,
                        ev,
                        anchor,
                        db,
                        interior_mut_shared_locals,
                        all_alias_keys,
                        shared_mem_alias_keys,
                        any_concurrent,
                        ops,
                    );
                }
            }

            // Track JoinHandle Vec container flows.
            track_vec_joinhandles(
                &callee_fmt,
                args,
                destination.local,
                local_ref_source,
                joinhandle_vec_locals,
                vec_alias_source,
                iter_vec_source,
                option_vec_source,
                handle_vec_source,
            );

            if key_api_regex.is_panic_call(&callee_fmt)
                || key_api_regex.is_panic_call(&callee_def_path)
            {
                return CirTerminator::Panic {
                    unwind: unwind_bb,
                    anchor,
                };
            }

            let is_analyzable_user_fn = resolved_callee_def_id
                .is_some_and(|d| func_id_by_def.contains_key(&d))
                || func_id_by_def.contains_key(&callee_def_id);
            let callee_method = callee_def_path.rsplit("::").next().unwrap_or("");
            let is_cleanup_bb = body.basic_blocks[bb_idx].is_cleanup;

            // 1. Sync lock acquisition (including unwrap/expect/into_inner forwarding).
            // Never hijack analyzable user/workspace helper functions returning a guard
            // (`func_id_by_def`) unless the call is a recognized std/parking_lot/spin
            // lock or `Result`/`Option`/`Try`/`PoisonError` unwrap primitive.
            let dest_field = canonical_place_field(coro_layout, body, destination);
            let dest_gid = LockGuardId::with_field(instance_id, destination.local, dest_field);
            let arg_is_guard = args.iter().any(|a| {
                a.node
                    .place()
                    .map(|p| {
                        let f = canonical_place_field(coro_layout, body, &p);
                        let fk = flow_key_place_ref(coro_layout, body, p.as_ref());
                        condvar_wait_slots.contains(&fk)
                            || blocking
                                .lockguards
                                .contains_key(&LockGuardId::with_field(instance_id, p.local, f))
                    })
                    .unwrap_or(false)
            });
            let is_recognized_lock_or_unwrap = is_builtin_sync_lock_acquire(callee_def_id, tcx)
                || resolved_callee_def_id
                    .is_some_and(|d| is_builtin_sync_lock_acquire(d, tcx))
                || is_guard_wrapper_forward(callee_def_id, tcx)
                || resolved_callee_def_id.is_some_and(|d| is_guard_wrapper_forward(d, tcx))
                || has_pn_attribute(tcx, callee_def_id, "pn_lock_acquire");
            if !arg_is_guard && (!is_analyzable_user_fn || is_recognized_lock_or_unwrap) {
                if let Some(info) = blocking.lockguards.get(&dest_gid) {
                    *any_concurrent = true;
                    let guard_key =
                        AliasKey::with_field(func_id, destination.local.as_u32(), dest_field);
                    let recv_key = blocking
                        .lock_objects
                        .get(&dest_gid)
                        .map(|a| to_alias_key(*a))
                        .unwrap_or(guard_key);
                    all_alias_keys.push(recv_key);
                    return CirTerminator::LockAcquire {
                        kind: map_sync_lock_kind(&info.lockguard_ty),
                        guard_key,
                        receiver_key: recv_key,
                        target: target_bb,
                        unwind: unwind_bb,
                        anchor,
                    };
                }
            }

            // 2. Explicit `std::mem::drop(guard)` / `Drop::drop` (never hijack user functions
            // in `func_id_by_def` or functions merely starting with `drop_`).
            if !is_analyzable_user_fn && is_canonical_drop_call(&callee_def_path) {
                if let Some(arg0) = args.first().and_then(|a| a.node.place()) {
                    let f = canonical_place_field(coro_layout, body, &arg0);
                    let arg_ty = match coro_layout.and_then(|cl| cl.resolve_place(body, &arg0)) {
                        Some(CoroutinePlaceSlot::SavedLocal { ty, .. }) => ty,
                        _ => crate::util::safe_instantiate_mir_ty(tcx, *instance, call_typing_env, arg0.ty(body, tcx).ty),
                    };
                    let gid = LockGuardId::with_field(instance_id, arg0.local, f);
                    if (f.is_none() || LockGuardTy::from_local_ty(arg_ty, tcx).is_some())
                        && let Some(info) = blocking.lockguards.get(&gid)
                    {
                        return CirTerminator::LockRelease {
                            guard_key: AliasKey::with_field(func_id, arg0.local.as_u32(), f),
                            kind: map_sync_lock_kind(&info.lockguard_ty),
                            target: target_bb,
                            is_cleanup: is_cleanup_bb,
                            anchor,
                        };
                    }
                    if is_tokio_guard_ty(tcx, arg_ty, key_api_regex) {
                        let (cl, cf) = guard_canonical_slot
                            .get(&(arg0.local, f))
                            .copied()
                            .unwrap_or((arg0.local, f));
                        if let Some((kind, _)) = tokio_guards
                            .get(&(cl, cf))
                            .or_else(|| tokio_guards.get(&(arg0.local, f)))
                            .copied()
                        {
                            return CirTerminator::LockRelease {
                                guard_key: AliasKey::with_field(func_id, cl.as_u32(), cf),
                                kind,
                                target: target_bb,
                                is_cleanup: is_cleanup_bb,
                                anchor,
                            };
                        }
                    }
                    if is_tokio_semaphore_permit_ty(tcx, arg_ty, key_api_regex) {
                        let (cl, cf) = guard_canonical_slot
                            .get(&(arg0.local, f))
                            .copied()
                            .unwrap_or((arg0.local, f));
                        if let Some((permits, _)) = sem_permits
                            .get(&(cl, cf))
                            .or_else(|| sem_permits.get(&(arg0.local, f)))
                            .copied()
                        {
                            return CirTerminator::SemaphoreRelease {
                                permit_key: AliasKey::with_field(func_id, cl.as_u32(), cf),
                                permits,
                                target: target_bb,
                                is_cleanup: is_cleanup_bb,
                                anchor,
                            };
                        }
                    }
                    if let Some(PrimitiveLocalTag::ChannelEndpoint {
                        endpoint,
                        pair_key,
                        ..
                    }) = classify_channel_local(
                        tcx,
                        db,
                        arg_ty,
                        detected_channel_bounds,
                        key_api_regex,
                    ) {
                        *any_concurrent = true;
                        return CirTerminator::ChannelClose {
                            chan_key: AliasKey::with_field(func_id, arg0.local.as_u32(), f),
                            pair_key: Some(pair_key),
                            is_receiver: matches!(endpoint, ChannelEndpoint::Receiver),
                            target: target_bb,
                            anchor,
                        };
                    }
                    if callee_def_path == "core::mem::drop" || callee_def_path == "std::mem::drop" {
                        let drop_typing_env = TypingEnv::post_analysis_no_rigid_aliases(tcx, def_id);
                        let mut callee_funcs: Vec<u32> = Vec::new();
                        for (dtor_did, dtor_substs) in collect_custom_drop_defs_matching(
                            tcx,
                            drop_typing_env,
                            arg_ty,
                            0,
                            &|did| func_id_by_def.contains_key(&did),
                        ) {
                            if let Some(inst) = crate::util::safe_resolve_instance(
                                tcx,
                                drop_typing_env,
                                dtor_did,
                                dtor_substs,
                            ) && let Some(&fid) = func_id_by_def.get(&inst.def_id())
                                && !callee_funcs.contains(&fid)
                            {
                                callee_funcs.push(fid);
                            }
                        }
                        if !callee_funcs.is_empty() {
                            *any_concurrent = true;
                            return CirTerminator::DropGlueCall {
                                callee_funcs,
                                local: arg0.local.as_u32(),
                                is_cleanup: is_cleanup_bb,
                                target: target_bb,
                                unwind: unwind_bb,
                                anchor,
                            };
                        }
                    }
                }
            }

            // 2b. Channel Receiver::close (`PN041` closed-channel detection)
            if !is_analyzable_user_fn
                && callee_method == "close"
                && is_channel_primitive_path(&callee_def_path)
            {
                if let Some(arg0) = args.first().and_then(|a| a.node.place()) {
                    let raw_arg_ty = match coro_layout.and_then(|cl| cl.resolve_place(body, &arg0)) {
                        Some(CoroutinePlaceSlot::SavedLocal { ty, .. }) => ty,
                        _ => crate::util::safe_instantiate_mir_ty(tcx, *instance, call_typing_env, arg0.ty(body, tcx).ty),
                    };
                    if let Some(PrimitiveLocalTag::ChannelEndpoint {
                        endpoint: ChannelEndpoint::Receiver,
                        pair_key,
                        ..
                    }) = classify_channel_local(
                        tcx,
                        db,
                        peel_refs(raw_arg_ty),
                        detected_channel_bounds,
                        key_api_regex,
                    ) {
                        let ck = place_alias_key(
                            tcx,
                            body,
                            *instance,
                            call_typing_env,
                            func_id,
                            &arg0,
                            bb_idx.as_u32(),
                            ssa_eligible_locals,
                            const_usize_locals,
                            expansion_policy,
                        );
                        all_alias_keys.push(ck);
                        *any_concurrent = true;
                        return CirTerminator::ChannelClose {
                            chan_key: ck,
                            pair_key: Some(pair_key),
                            is_receiver: true,
                            target: target_bb,
                            anchor,
                        };
                    }
                }
            }

            // 2c. Channel Sender::clone (`D-003` live sender tracking)
            if !is_analyzable_user_fn
                && callee_method == "clone"
                && is_std_or_primitive_clone_path(&callee_def_path)
            {
                if let Some(arg0) = args.first().and_then(|a| a.node.place()) {
                    let raw_arg_ty = match coro_layout.and_then(|cl| cl.resolve_place(body, &arg0)) {
                        Some(CoroutinePlaceSlot::SavedLocal { ty, .. }) => ty,
                        _ => crate::util::safe_instantiate_mir_ty(tcx, *instance, call_typing_env, arg0.ty(body, tcx).ty),
                    };
                    if let Some(PrimitiveLocalTag::ChannelEndpoint {
                        endpoint: ChannelEndpoint::Sender,
                        pair_key,
                        ..
                    }) = classify_channel_local(
                        tcx,
                        db,
                        peel_refs(raw_arg_ty),
                        detected_channel_bounds,
                        key_api_regex,
                    ) {
                        let ck = place_alias_key(
                            tcx,
                            body,
                            *instance,
                            call_typing_env,
                            func_id,
                            &arg0,
                            bb_idx.as_u32(),
                            ssa_eligible_locals,
                            const_usize_locals,
                            expansion_policy,
                        );
                        all_alias_keys.push(ck);
                        *any_concurrent = true;
                        return CirTerminator::ChannelClone {
                            chan_key: ck,
                            pair_key: Some(pair_key),
                            target: target_bb,
                            anchor,
                        };
                    }
                }
            }

            // 3. Tokio 2-hop Future::poll completion & direct Future primitives (`oneshot::Receiver`)
            if callee_def_path.contains("::poll") || callee_fmt.contains("::poll") {
                if let Some(fut_place) = args.first().and_then(|a| a.node.place()) {
                    let slot = canonical_place_slot(coro_layout, body, &fut_place);
                    let fo_opt = future_origins
                        .get(&slot)
                        .or_else(|| future_origins.get(&(fut_place.local, None, None)))
                        .cloned();
                    if let Some(fo) = fo_opt {
                        *any_concurrent = true;
                        match fo.kind {
                            FutureAcquireKind::TokioMutexLock
                            | FutureAcquireKind::TokioRwLockRead
                            | FutureAcquireKind::TokioRwLockWrite => {
                                let lk = match fo.kind {
                                    FutureAcquireKind::TokioMutexLock => LockKind::TokioMutex,
                                    FutureAcquireKind::TokioRwLockRead => LockKind::TokioRwLockRead,
                                    _ => LockKind::TokioRwLockWrite,
                                };
                                let raw_slot = poll_dest_to_guards
                                    .get(&destination.local)
                                    .and_then(|v| v.first().copied())
                                    .unwrap_or((destination.local, dest_field));
                                let (g_local, g_field) = guard_canonical_slot
                                    .get(&raw_slot)
                                    .copied()
                                    .unwrap_or(raw_slot);
                                let gk = AliasKey::with_field(func_id, g_local.as_u32(), g_field);
                                all_alias_keys.push(fo.receiver);
                                tokio_guards.insert((g_local, g_field), (lk, fo.receiver));
                                return CirTerminator::LockAcquire {
                                    kind: lk,
                                    guard_key: gk,
                                    receiver_key: fo.receiver,
                                    target: target_bb,
                                    unwind: unwind_bb,
                                    anchor,
                                };
                            }
                            FutureAcquireKind::TokioSemaphoreAcquire { permits } => {
                                let raw_slot = poll_dest_to_guards
                                    .get(&destination.local)
                                    .and_then(|v| v.first().copied())
                                    .unwrap_or((destination.local, dest_field));
                                let (p_local, p_field) = guard_canonical_slot
                                    .get(&raw_slot)
                                    .copied()
                                    .unwrap_or(raw_slot);
                                let pk = AliasKey::with_field(func_id, p_local.as_u32(), p_field);
                                all_alias_keys.push(fo.receiver);
                                sem_permits.insert((p_local, p_field), (permits, fo.receiver));
                                return CirTerminator::SemaphoreAcquire {
                                    sem_key: fo.receiver,
                                    permit_key: pk,
                                    permits,
                                    target: target_bb,
                                    anchor,
                                };
                            }
                            FutureAcquireKind::TokioNotified => {
                                return CirTerminator::TokioNotifyWait {
                                    notify_key: fo.receiver,
                                    target: target_bb,
                                    anchor,
                                };
                            }
                            FutureAcquireKind::TokioBarrierWait => {
                                return CirTerminator::BarrierWait {
                                    barrier_key: fo.receiver,
                                    parties: fo.barrier_parties.unwrap_or(2),
                                    target: target_bb,
                                    anchor,
                                };
                            }
                            FutureAcquireKind::TokioMpscSend => {
                                return CirTerminator::ChannelSend {
                                    chan_key: fo.receiver,
                                    pair_key: fo.pair_key,
                                    target: target_bb,
                                    anchor,
                                };
                            }
                            FutureAcquireKind::TokioMpscRecv => {
                                return CirTerminator::ChannelRecv {
                                    chan_key: fo.receiver,
                                    pair_key: fo.pair_key,
                                    target: target_bb,
                                    eof_target: None,
                                    anchor,
                                };
                            }
                            FutureAcquireKind::TokioSleep => {
                                return CirTerminator::AsyncTimerWait {
                                    duration_ns: fo.duration_ns,
                                    is_periodic: false,
                                    target: target_bb,
                                    anchor,
                                };
                            }
                            FutureAcquireKind::TokioIntervalTick => {
                                return CirTerminator::AsyncTimerWait {
                                    duration_ns: fo.duration_ns,
                                    is_periodic: true,
                                    target: target_bb,
                                    anchor,
                                };
                            }
                            FutureAcquireKind::Timeout => {
                                return CirTerminator::AsyncTimeout {
                                    inner_func: fo.inner_func,
                                    duration_ns: fo.duration_ns,
                                    target: target_bb,
                                    anchor,
                                };
                            }
                            FutureAcquireKind::CancelUnsafeIo => {
                                return CirTerminator::CancelUnsafeOp {
                                    label: callee_sym,
                                    target: target_bb,
                                    anchor,
                                };
                            }
                        }
                    } else {
                        // Awaiting a non-2-hop Future:
                        // 1. Direct `tokio::sync::oneshot::Receiver::await` implements `Future`
                        //    directly (no constructor call in `future_origins`) -> lower to `ChannelRecv`.
                        // 2. User `async fn` / `async {}` coroutine -> execute when polled.
                        let raw_fut_ty = crate::util::safe_instantiate_mir_ty(
                            tcx,
                            *instance,
                            call_typing_env,
                            fut_place.ty(body, tcx).ty,
                        );
                        let inner_fut_ty = unwrap_combinator_future_ty(tcx, raw_fut_ty);
                        if let Some(PrimitiveLocalTag::ChannelEndpoint {
                            channel_kind: ChannelKind::TokioOneshot,
                            endpoint: ChannelEndpoint::Receiver,
                            pair_key,
                        }) = classify_channel_local(
                            tcx,
                            db,
                            peel_refs(inner_fut_ty),
                            detected_channel_bounds,
                            key_api_regex,
                        ) {
                            let ck = place_alias_key(
                                tcx,
                                body,
                                *instance,
                                call_typing_env,
                                func_id,
                                &fut_place,
                                bb_idx.as_u32(),
                                ssa_eligible_locals,
                                const_usize_locals,
                                expansion_policy,
                            );
                            all_alias_keys.push(ck);
                            *any_concurrent = true;
                            return CirTerminator::ChannelRecv {
                                chan_key: ck,
                                pair_key: Some(pair_key),
                                target: target_bb,
                                eof_target: None,
                                anchor,
                            };
                        }
                        let coro_fid = match *inner_fut_ty.kind() {
                            TyKind::Coroutine(cid, _) => func_id_by_def.get(&cid).copied(),
                            TyKind::CoroutineClosure(cid, _) => func_id_by_def
                                .get(&tcx.coroutine_for_closure(cid))
                                .copied(),
                            _ => None,
                        };
                        if let Some(fid) = coro_fid {
                            *any_concurrent = true;
                            return CirTerminator::Call {
                                callee_funcs: vec![fid],
                                callee_name: callee_sym,
                                target: target_bb,
                                unwind: unwind_bb,
                                anchor,
                            };
                        }
                    }
                }
            }

            // 4. Tokio Notify direct signal calls
            if key_api_regex.is_tokio_notify_one(&callee_def_path) {
                if let Some(arg0) = args.first().and_then(|a| a.node.place()) {
                    let nk = place_alias_key(
                        tcx,
                        body,
                        *instance,
                        call_typing_env,
                        func_id,
                        &arg0,
                        bb_idx.as_u32(),
                        ssa_eligible_locals,
                        const_usize_locals,
                        expansion_policy,
                    );
                    all_alias_keys.push(nk);
                    *any_concurrent = true;
                    return CirTerminator::TokioNotifySignal {
                        notify_key: nk,
                        notify_all: false,
                        target: target_bb,
                        anchor,
                    };
                }
            } else if key_api_regex.is_tokio_notify_waiters(&callee_def_path) {
                if let Some(arg0) = args.first().and_then(|a| a.node.place()) {
                    let nk = place_alias_key(
                        tcx,
                        body,
                        *instance,
                        call_typing_env,
                        func_id,
                        &arg0,
                        bb_idx.as_u32(),
                        ssa_eligible_locals,
                        const_usize_locals,
                        expansion_policy,
                    );
                    all_alias_keys.push(nk);
                    *any_concurrent = true;
                    return CirTerminator::TokioNotifySignal {
                        notify_key: nk,
                        notify_all: true,
                        target: target_bb,
                        anchor,
                    };
                }
            }

            // 5. Condvar notify / wait
            if has_pn_attribute(tcx, callee_def_id, "pn_condvar_notify")
                || key_api_regex.condvar_notify.is_match(&callee_fmt)
            {
                if let Some(arg0) = args.first().and_then(|a| a.node.place()) {
                    let ck = place_alias_key(
                        tcx,
                        body,
                        *instance,
                        call_typing_env,
                        func_id,
                        &arg0,
                        bb_idx.as_u32(),
                        ssa_eligible_locals,
                        const_usize_locals,
                        expansion_policy,
                    );
                    all_alias_keys.push(ck);
                    *any_concurrent = true;
                    return CirTerminator::CondvarNotify {
                        condvar_key: ck,
                        notify_all: callee_fmt.contains("notify_all"),
                        target: target_bb,
                        anchor,
                    };
                }
            } else if has_pn_attribute(tcx, callee_def_id, "pn_condvar_wait")
                || key_api_regex.condvar_wait.is_match(&callee_fmt)
            {
                if let (Some(cv), Some(gd)) = (
                    args.first().and_then(|a| a.node.place()),
                    args.get(1).and_then(|a| a.node.place()),
                ) {
                    let ck = place_alias_key(
                        tcx,
                        body,
                        *instance,
                        call_typing_env,
                        func_id,
                        &cv,
                        bb_idx.as_u32(),
                        ssa_eligible_locals,
                        const_usize_locals,
                        expansion_policy,
                    );
                    // `std::sync::Condvar::wait` takes `guard` by value, whereas
                    // `parking_lot::Condvar::wait` takes `&mut guard` (a MIR ref temp).
                    // Peel copy/ref chains to recover the registered LockGuard local.
                    let mut guard_local = gd.local;
                    let mut guard_field = canonical_place_field(coro_layout, body, &gd);
                    for _ in 0..8 {
                        if blocking.lockguards.contains_key(&LockGuardId::with_field(
                            instance_id,
                            guard_local,
                            guard_field,
                        )) {
                            break;
                        }
                        if let Some(&(src, f)) = local_copy_source.get(&guard_local) {
                            guard_local = src;
                            guard_field = guard_field.or(f);
                        } else if let Some(&src) = local_ref_source.get(&guard_local) {
                            guard_local = src;
                        } else {
                            break;
                        }
                    }
                    let gk = AliasKey::with_field(func_id, guard_local.as_u32(), guard_field);
                    all_alias_keys.push(ck);
                    *any_concurrent = true;
                    return CirTerminator::CondvarWait {
                        condvar_key: ck,
                        guard_key: gk,
                        target: target_bb,
                        anchor,
                    };
                }
            }

            // 6. Barrier / Once (sync Barrier::wait blocks immediately; async tokio::sync::Barrier::wait
            // is lowered at Future::poll or inside tokio::select!)
            if key_api_regex.is_sync_barrier_wait(&callee_def_path) {
                if let Some(arg0) = args.first().and_then(|a| a.node.place()) {
                    let bk = place_alias_key(
                        tcx,
                        body,
                        *instance,
                        call_typing_env,
                        func_id,
                        &arg0,
                        bb_idx.as_u32(),
                        ssa_eligible_locals,
                        const_usize_locals,
                        expansion_policy,
                    );
                    all_alias_keys.push(bk);
                    let mut cur = arg0.local;
                    let mut parties = barrier_init_parties.get(&cur).copied();
                    for _ in 0..8 {
                        if parties.is_some() {
                            break;
                        }
                        if let Some(&src) = local_ref_source.get(&cur) {
                            cur = src;
                        } else if let Some(&(src, _)) = local_copy_source.get(&cur) {
                            cur = src;
                        } else {
                            break;
                        }
                        parties = barrier_init_parties.get(&cur).copied();
                    }
                    *any_concurrent = true;
                    return CirTerminator::BarrierWait {
                        barrier_key: bk,
                        parties: parties.unwrap_or(2),
                        target: target_bb,
                        anchor,
                    };
                }
            }
            if key_api_regex.is_once_call(&callee_def_path) {
                if let Some(arg0) = args.first().and_then(|a| a.node.place()) {
                    let ok = place_alias_key(
                        tcx,
                        body,
                        *instance,
                        call_typing_env,
                        func_id,
                        &arg0,
                        bb_idx.as_u32(),
                        ssa_eligible_locals,
                        const_usize_locals,
                        expansion_policy,
                    );
                    all_alias_keys.push(ok);
                    let init_func = args
                        .get(1)
                        .and_then(|arg1| {
                            let arg_ty = crate::util::safe_instantiate_mir_ty(
                                tcx,
                                *instance,
                                call_typing_env,
                                arg1.node.ty(body, tcx),
                            );
                            match *arg_ty.kind() {
                                TyKind::Closure(cid, _) => func_id_by_def.get(&cid).copied(),
                                TyKind::FnDef(fid, substs) => {
                                    crate::util::safe_resolve_instance(
                                        tcx,
                                        call_typing_env,
                                        fid,
                                        substs.skip_binder(),
                                    )
                                    .and_then(|inst| func_id_by_def.get(&inst.def_id()).copied())
                                    .or_else(|| func_id_by_def.get(&fid).copied())
                                }
                                _ => None,
                            }
                        })
                        .or_else(|| {
                            callgraph
                                .get_indirect_callees(def_id, bb_idx)
                                .iter()
                                .find_map(|cd| func_id_by_def.get(cd).copied())
                        });
                    *any_concurrent = true;
                    return CirTerminator::OnceCall {
                        once_key: ok,
                        init_func,
                        target: target_bb,
                        anchor,
                    };
                }
            }

            // 7. Channels (sync send/recv + tokio `UnboundedSender::send` / `try_send` /
            //    `blocking_send` / `blocking_recv` / `oneshot::Sender::send`).
            //    Skip async Tokio `mpsc::Sender::send` / `Receiver::recv` future constructors
            //    here because Step 3 (`Future::poll`) emits them once when awaited.
            let is_async_mpsc_future_ctor = matches!(
                key_api_regex.classify_tokio_future_create(&callee_def_path),
                Some((
                    FutureAcquireKind::TokioMpscSend | FutureAcquireKind::TokioMpscRecv,
                    _
                ))
            );
            if !is_async_mpsc_future_ctor
                && (has_pn_attribute(tcx, callee_def_id, "pn_channel_send")
                    || key_api_regex.channel_send.is_match(&callee_fmt)
                    || key_api_regex.channel_send.is_match(&callee_def_path)
                    || key_api_regex.is_tokio_oneshot_send(&callee_def_path))
            {
                if let Some(arg0) = args.first().and_then(|a| a.node.place()) {
                    let ck = place_alias_key(
                        tcx,
                        body,
                        *instance,
                        call_typing_env,
                        func_id,
                        &arg0,
                        bb_idx.as_u32(),
                        ssa_eligible_locals,
                        const_usize_locals,
                        expansion_policy,
                    );
                    let pair_key = resolve_channel_pair_key(
                        tcx,
                        db,
                        *instance,
                        call_typing_env,
                        body,
                        coro_layout,
                        &arg0,
                        channel_pair_by_local,
                        detected_channel_bounds,
                        key_api_regex,
                    );
                    all_alias_keys.push(ck);
                    *any_concurrent = true;
                    return CirTerminator::ChannelSend {
                        chan_key: ck,
                        pair_key,
                        target: target_bb,
                        anchor,
                    };
                }
            }
            if !is_async_mpsc_future_ctor
                && (has_pn_attribute(tcx, callee_def_id, "pn_channel_recv")
                    || key_api_regex.channel_recv.is_match(&callee_fmt)
                    || key_api_regex.channel_recv.is_match(&callee_def_path))
            {
                if let Some(arg0) = args.first().and_then(|a| a.node.place()) {
                    let ck = place_alias_key(
                        tcx,
                        body,
                        *instance,
                        call_typing_env,
                        func_id,
                        &arg0,
                        bb_idx.as_u32(),
                        ssa_eligible_locals,
                        const_usize_locals,
                        expansion_policy,
                    );
                    let pair_key = resolve_channel_pair_key(
                        tcx,
                        db,
                        *instance,
                        call_typing_env,
                        body,
                        coro_layout,
                        &arg0,
                        channel_pair_by_local,
                        detected_channel_bounds,
                        key_api_regex,
                    );
                    all_alias_keys.push(ck);
                    *any_concurrent = true;
                    return CirTerminator::ChannelRecv {
                        chan_key: ck,
                        pair_key,
                        target: target_bb,
                        eof_target: None,
                        anchor,
                    };
                }
            }

            // 8. Tokio select! / join! combinators (Tier 2 with circuit-breaker)
            let is_poll_fn = callee_def_path.contains("tokio::macros::support::poll_fn")
                || callee_def_path.contains("core::future::poll_fn")
                || callee_def_path.contains("std::future::poll_fn")
                || callee_def_path.ends_with("::poll_fn");
            let dest_ty_dbg = if is_poll_fn {
                format!("{:?}", destination.ty(body, tcx).ty)
            } else {
                String::new()
            };
            let is_select_macro = is_poll_fn
                && term
                    .source_info
                    .span
                    .ctxt()
                    .outer_expn_data()
                    .macro_def_id
                    .is_some_and(|mid| {
                        let mp = tcx.def_path_str(mid);
                        mp.ends_with("::select") || mp.contains("select!")
                    });
            let is_select = is_poll_fn
                && (dest_ty_dbg.contains("__tokio_select_util")
                    || callee_def_path.contains("select")
                    || is_select_macro);
            let extracted = if is_poll_fn {
                args.first().and_then(|a| {
                    let tuple_local = a
                        .node
                        .place()
                        .and_then(|p| closure_tuple_upvar.get(&p.local));
                    let branch_durs = tuple_local
                        .and_then(|tl| tuple_branch_durations.get(tl))
                        .map(Vec::as_slice);
                    let branch_barriers = tuple_local
                        .and_then(|tl| tuple_branch_barriers.get(tl))
                        .map(Vec::as_slice);
                    extract_select_branches_from_poll_fn(
                        tcx,
                        instance,
                        body,
                        &a.node,
                        func_id_by_def,
                        is_select,
                        branch_durs,
                        branch_barriers,
                    )
                })
            } else {
                None
            };
            let has_coro_branches = extracted.as_ref().is_some_and(|bs| {
                bs.iter().any(|b| {
                    matches!(
                        b,
                        CirSelectBranch::Coroutine(_) | CirSelectBranch::BarrierWait { .. }
                    )
                })
            });
            if callee_def_path.contains("futures_util::future::join::join")
                || callee_def_path.contains("tokio::macros::support::poll_fn")
                || (is_poll_fn && (is_select || has_coro_branches))
            {
                let (branches, branch_funcs): (Vec<CirSelectBranch>, Vec<u32>) =
                    if let Some(bs) = extracted
                        && !bs.is_empty()
                        && (is_select
                            || bs.iter().any(|b| {
                                matches!(
                                    b,
                                    CirSelectBranch::Coroutine(_)
                                        | CirSelectBranch::BarrierWait { .. }
                                )
                            }))
                    {
                        let fids: Vec<u32> = bs
                            .iter()
                            .filter_map(|b| match b {
                                CirSelectBranch::Coroutine(fid) => Some(*fid),
                                _ => None,
                            })
                            .collect();
                        (bs, fids)
                    } else {
                        let fids: Vec<u32> = args
                            .iter()
                            .filter_map(|a| {
                                resolve_operand_func_id(
                                    tcx,
                                    *instance,
                                    call_typing_env,
                                    body,
                                    &a.node,
                                    func_id_by_def,
                                )
                            })
                            .collect();
                        let bs = fids
                            .iter()
                            .copied()
                            .map(CirSelectBranch::Coroutine)
                            .collect();
                        (bs, fids)
                    };
                let degraded = branches.is_empty();
                if degraded {
                    db.push_warning(ApproximationWarning::DegradedSelectMacro {
                        func_name: tcx.def_path_str(def_id),
                        reason: "complex combinator closure layout; conservatively approximated".into(),
                    });
                }
                return CirTerminator::AsyncCombinator {
                    is_select,
                    branch_funcs,
                    branches,
                    degraded,
                    target: target_bb,
                    anchor,
                };
            }

            // 9. Thread / Async spawn & join
            let awaited_ty = args
                .first()
                .and_then(|a| a.node.place())
                .map(|p| {
                    let inst_ty = crate::util::safe_instantiate_mir_ty(
                        tcx,
                        *instance,
                        call_typing_env,
                        p.ty(body, tcx).ty,
                    );
                    format!("{inst_ty:?}")
                })
                .unwrap_or_default();
            if let Some(tc_kind) =
                classify_thread_control(tcx, callee_def_id, &callee_fmt, key_api_regex)
                    .or_else(|| classify_async_join_by_ty(&callee_fmt, &awaited_ty))
            {
                *any_concurrent = true;
                match tc_kind {
                    ThreadControlKind::Spawn
                    | ThreadControlKind::ScopeSpawn
                    | ThreadControlKind::AsyncSpawn => {
                        let arg_idx = if tc_kind == ThreadControlKind::ScopeSpawn { 1 } else { 0 };
                        let callee_func = args
                            .get(arg_idx)
                            .and_then(|a| {
                                resolve_operand_func_id(
                                    tcx,
                                    *instance,
                                    call_typing_env,
                                    body,
                                    &a.node,
                                    func_id_by_def,
                                )
                            })
                            .or_else(|| {
                                args.iter().find_map(|a| {
                                    resolve_operand_func_id(
                                        tcx,
                                        *instance,
                                        call_typing_env,
                                        body,
                                        &a.node,
                                        func_id_by_def,
                                    )
                                })
                            });
                        let handle_key = AliasKey::new(func_id, destination.local.as_u32());
                        all_alias_keys.push(handle_key);
                        let spawn_kind = match tc_kind {
                            ThreadControlKind::ScopeSpawn => SpawnKind::ScopedThread,
                            ThreadControlKind::AsyncSpawn => SpawnKind::TokioTask,
                            _ => SpawnKind::OsThread,
                        };
                        let vec_root_local = pushed_handle_to_vec.get(&destination.local).copied();
                        return CirTerminator::Spawn {
                            kind: spawn_kind,
                            callee_func,
                            handle_local: Some(handle_key),
                            vec_root_local,
                            target: target_bb,
                            anchor,
                        };
                    }
                    ThreadControlKind::Join
                    | ThreadControlKind::ScopeJoin
                    | ThreadControlKind::AsyncJoin => {
                        let join_arg_local = args.first().and_then(|a| a.node.place()).map(|p| p.local);
                        let vec_root = join_arg_local
                            .and_then(|l| {
                                handle_vec_source
                                    .get(&l)
                                    .or_else(|| option_vec_source.get(&l))
                                    .copied()
                            })
                            .map(|l| l.as_u32());
                        let resolved_handle_local = join_arg_local.map(|mut cur| {
                            for _ in 0..8 {
                                if let Some(&(src, _)) = local_copy_source.get(&cur) {
                                    cur = src;
                                } else {
                                    break;
                                }
                            }
                            cur
                        });
                        let handle_key =
                            resolved_handle_local.map(|l| AliasKey::new(func_id, l.as_u32()));
                        let matching_callees = if let Some(hk) = handle_key {
                            all_alias_keys.push(hk);
                            let mut domain_matched = Vec::new();
                            let mut fallback = Vec::new();
                            if let Some(spawns) = callgraph.get_spawn_calls(def_id) {
                                for (_, callees) in spawns {
                                    for c_def in callees {
                                        if let Some(&fid) = func_id_by_def.get(c_def) {
                                            fallback.push(fid);
                                            let is_coro = tcx.is_coroutine(*c_def);
                                            let matches_domain = match tc_kind {
                                                ThreadControlKind::AsyncJoin => is_coro,
                                                ThreadControlKind::Join => !is_coro,
                                                ThreadControlKind::ScopeJoin => !is_coro,
                                                _ => true,
                                            };
                                            if matches_domain {
                                                domain_matched.push(fid);
                                            }
                                        }
                                    }
                                }
                            }
                            if domain_matched.is_empty() {
                                fallback
                            } else {
                                domain_matched
                            }
                        } else {
                            Vec::new()
                        };
                        return CirTerminator::Join {
                            kind: if tc_kind == ThreadControlKind::AsyncJoin {
                                SpawnKind::TokioTask
                            } else {
                                SpawnKind::OsThread
                            },
                            handle_key,
                            matching_callees,
                            ordered_fallback: true,
                            vec_root_local: vec_root,
                            target: target_bb,
                            anchor,
                        };
                    }
                    ThreadControlKind::RayonJoin => {
                        let callees = args
                            .iter()
                            .filter_map(|a| {
                                resolve_operand_func_id(
                                    tcx,
                                    *instance,
                                    call_typing_env,
                                    body,
                                    &a.node,
                                    func_id_by_def,
                                )
                            })
                            .collect();
                        return CirTerminator::RayonJoin {
                            callees,
                            target: target_bb,
                            anchor,
                        };
                    }
                }
            }

            // 10. Atomics
            if let Some(api) = atomic_api_from_name(&callee_fmt) {
                if let Some(arg0) = args.first().and_then(|a| a.node.place()) {
                    let arg0_ty = peel_refs(crate::util::safe_instantiate_mir_ty(
                        tcx,
                        *instance,
                        call_typing_env,
                        arg0.ty(body, tcx).ty,
                    ));
                    if key_api_regex.is_atomic_type(&callee_def_path)
                        || key_api_regex.is_atomic_type(&callee_fmt)
                        || is_atomic_ty(tcx, arg0_ty, key_api_regex)
                    {
                        let ak = place_alias_key(
                            tcx,
                            body,
                            *instance,
                            call_typing_env,
                            func_id,
                            &arg0,
                            bb_idx.as_u32(),
                            ssa_eligible_locals,
                            const_usize_locals,
                            expansion_policy,
                        );
                        all_alias_keys.push(ak);
                        *any_concurrent = true;
                        let ord_idx = match api {
                            AtomicApi::Read => 1,
                            AtomicApi::Write => 2,
                            AtomicApi::ReadWrite => {
                                if callee_fmt.contains("compare_exchange") && args.len() >= 5 {
                                    3
                                } else if callee_fmt.contains("fetch_update") && args.len() >= 4 {
                                    // `fetch_update(&self, set_order, fetch_order, f)` puts
                                    // `set_order` at `args[1]` (not the closure at `args[3]`).
                                    1
                                } else {
                                    args.len().saturating_sub(1)
                                }
                            }
                        };
                        let ord = extract_atomic_ordering(tcx, body, args.get(ord_idx));
                        let op = match api {
                            AtomicApi::Read => AtomicOpKind::Load,
                            AtomicApi::Write => AtomicOpKind::Store,
                            AtomicApi::ReadWrite => {
                                if callee_fmt.contains("compare_exchange") {
                                    AtomicOpKind::CmpXchg
                                } else {
                                    AtomicOpKind::Rmw
                                }
                            }
                        };
                        return CirTerminator::AtomicAccess {
                            atomic_key: ak,
                            op,
                            ord,
                            target: target_bb,
                            anchor,
                        };
                    }
                }
            }

            // 10b. Synchronous blocking stdlib/I/O operations (`D-002` `PN043`)
            if key_api_regex.blocking_syscall.is_match(&callee_def_path)
                || key_api_regex.blocking_syscall.is_match(&callee_fmt)
            {
                *any_concurrent = true;
                return CirTerminator::BlockingSyscall {
                    api_name: callee_sym,
                    target: target_bb,
                    anchor,
                };
            }

            // 11. Runtime::block_on(future) -> execute the entry async coroutine directly
            if callee_def_path.contains("Runtime::block_on") || callee_def_path.ends_with("::block_on") {
                let mut callee_funcs = Vec::new();
                for a in args {
                    if let Some(fid) = resolve_operand_func_id(
                        tcx,
                        *instance,
                        call_typing_env,
                        body,
                        &a.node,
                        func_id_by_def,
                    ) {
                        callee_funcs.push(fid);
                        *any_concurrent = true;
                        break;
                    }
                }
                if !callee_funcs.is_empty() {
                    return CirTerminator::Call {
                        callee_funcs,
                        callee_name: callee_sym,
                        target: target_bb,
                        unwind: unwind_bb,
                        anchor,
                    };
                }
            }

            // 11. Normal call (or synchronous closure-taking helper call)
            let is_future_wrapper_call = callee_def_path.contains("IntoFuture::into_future")
                || callee_def_path.contains("maybe_done")
                || callee_def_path.contains("::Pin")
                || callee_def_path.contains("::pin")
                || callee_def_path.contains("tokio::time::timeout");
            let mut callee_funcs = Vec::new();
            let pta_indirect = if !is_future_wrapper_call {
                callgraph.get_indirect_callees(def_id, bb_idx)
            } else {
                &[]
            };
            if !pta_indirect.is_empty() {
                for cd in pta_indirect {
                    if let Some(&fid) = func_id_by_def.get(cd) {
                        callee_funcs.push(fid);
                    }
                }
                if !callee_funcs.is_empty() {
                    *any_concurrent = true;
                }
            }
            if callee_funcs.is_empty() {
                if let Some(&fid) = resolved_callee_def_id
                    .and_then(|d| func_id_by_def.get(&d))
                    .or_else(|| func_id_by_def.get(&callee_def_id))
                {
                    callee_funcs.push(fid);
                } else if !is_future_wrapper_call {
                    for a in args.iter() {
                        if let Some(fid) = resolve_sync_callable_func_id(
                            tcx,
                            *instance,
                            call_typing_env,
                            body,
                            &a.node,
                            func_id_by_def,
                        ) {
                            callee_funcs.push(fid);
                            break;
                        }
                    }
                }
            }
            let _ = local_var_names;
            CirTerminator::Call {
                callee_funcs,
                callee_name: callee_sym,
                target: target_bb,
                unwind: unwind_bb,
                anchor,
            }
        }
    }
}

fn to_alias_key(a: AliasId) -> AliasKey {
    a.to_alias_key()
}

fn place_field<'tcx>(place: &Place<'tcx>) -> Option<u32> {
    place.projection.iter().rev().find_map(|e| match e {
        ProjectionElem::Field(f, _) => Some(f.as_u32()),
        _ => None,
    })
}

#[allow(clippy::too_many_arguments)]
fn place_alias_key<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    instance: Instance<'tcx>,
    typing_env: TypingEnv<'tcx>,
    func_id: u32,
    place: &Place<'tcx>,
    bb_id: u32,
    ssa_eligible_locals: &FxHashSet<Local>,
    const_usize_locals: &FxHashMap<Local, u32>,
    expansion_policy: &CrateExpansionPolicy,
) -> AliasKey {
    let proj = place_to_alias_path(
        tcx,
        body,
        instance,
        typing_env,
        place,
        const_usize_locals,
        expansion_policy,
    );
    let mut key = AliasKey::with_proj(func_id, place.local.as_u32(), proj);
    if ssa_eligible_locals.contains(&place.local) {
        key = key.with_site(bb_id);
    }
    key
}

/// Returns `true` only for canonical drop functions (`std::mem::drop`,
/// `core::mem::drop`, `drop_in_place`, `Drop::drop`, or std/tokio/sync
/// primitive `::drop` methods), never user helpers like `drop_guard`.
fn is_canonical_drop_call(callee_def_path: &str) -> bool {
    if matches!(
        callee_def_path,
        "core::mem::drop"
            | "std::mem::drop"
            | "core::ptr::drop_in_place"
            | "std::ptr::drop_in_place"
            | "core::ops::drop::Drop::drop"
            | "std::ops::Drop::drop"
    ) {
        return true;
    }
    let method = callee_def_path.rsplit("::").next().unwrap_or("");
    method == "drop"
        && (callee_def_path.starts_with("std::")
            || callee_def_path.starts_with("core::")
            || callee_def_path.starts_with("alloc::")
            || callee_def_path.starts_with("tokio::")
            || callee_def_path.starts_with("parking_lot::")
            || callee_def_path.starts_with("lock_api::")
            || callee_def_path.starts_with("spin::")
            || callee_def_path.starts_with("crossbeam"))
}

/// Returns `true` when `callee_def_path` belongs to a known channel library
/// (`std::sync::mpsc`, `tokio::sync`, `crossbeam`, etc.) so user functions
/// named `close(&mut rx)` are never hijacked as `ChannelClose`.
fn is_channel_primitive_path(callee_def_path: &str) -> bool {
    callee_def_path.starts_with("tokio::sync::")
        || callee_def_path.starts_with("std::sync::mpsc::")
        || callee_def_path.starts_with("crossbeam_channel::")
        || callee_def_path.starts_with("crossbeam::channel::")
}

/// Returns `true` when `callee_def_path` is a canonical `Clone::clone` or
/// standard/channel-library inherent `::clone` method, never a user function
/// named `clone` or `clone_sender`.
fn is_std_or_primitive_clone_path(callee_def_path: &str) -> bool {
    matches!(
        callee_def_path,
        "core::clone::Clone::clone" | "std::clone::Clone::clone"
    ) || callee_def_path.starts_with("std::")
        || callee_def_path.starts_with("core::")
        || callee_def_path.starts_with("alloc::")
        || callee_def_path.starts_with("tokio::")
        || callee_def_path.starts_with("crossbeam")
}

/// Resolve the channel `pair_key` for a channel endpoint place, using the
/// precomputed `channel_pair_by_local` map for bare locals and falling back to
/// `classify_channel_local` on the place's instantiated type for projections
/// (e.g. `self.tx` or coroutine-saved channel slots).
#[allow(clippy::too_many_arguments)]
fn resolve_channel_pair_key<'tcx>(
    tcx: TyCtxt<'tcx>,
    db: &mut DiagnosticDb,
    instance: Instance<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &Body<'tcx>,
    coro_layout: Option<&CoroutineLayoutResolver<'tcx>>,
    place: &Place<'tcx>,
    channel_pair_by_local: &FxHashMap<Local, Spur>,
    detected_channel_bounds: DetectedChannelBounds,
    key_api_regex: &KeyApiRegex,
) -> Option<Spur> {
    if place.projection.is_empty()
        && let Some(&pk) = channel_pair_by_local.get(&place.local)
    {
        return Some(pk);
    }
    let raw_arg_ty = match coro_layout.and_then(|cl| cl.resolve_place(body, place)) {
        Some(CoroutinePlaceSlot::SavedLocal { ty, .. }) => ty,
        _ => crate::util::safe_instantiate_mir_ty(
            tcx,
            instance,
            typing_env,
            place.ty(body, tcx).ty,
        ),
    };
    if let Some(PrimitiveLocalTag::ChannelEndpoint { pair_key, .. }) = classify_channel_local(
        tcx,
        db,
        peel_refs(raw_arg_ty),
        detected_channel_bounds,
        key_api_regex,
    ) {
        Some(pair_key)
    } else {
        None
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_shared_mem_event<'tcx>(
    body: &Body<'tcx>,
    func_id: u32,
    bb_id: u32,
    ssa_eligible_locals: &FxHashSet<Local>,
    ev: crate::frontend::shared_mem::SharedMemEvent,
    anchor: SourceAnchorId,
    db: &mut DiagnosticDb,
    interior_mut_shared_locals: &mut FxHashSet<Local>,
    all_alias_keys: &mut Vec<AliasKey>,
    shared_mem_alias_keys: &mut FxHashSet<AliasKey>,
    any_concurrent: &mut bool,
    ops: &mut Vec<CirStmtOp>,
) {
    let ty_name = match ev.ty_name {
        Some(t) => db.intern(&t),
        None => db.intern(&format!("{:?}", body.local_decls[ev.local].ty)),
    };
    if ev.track_as_shared_local {
        interior_mut_shared_locals.insert(ev.local);
        *any_concurrent = true;
    }
    let mut ak = AliasKey::with_proj(func_id, ev.local.as_u32(), ev.proj);
    if ssa_eligible_locals.contains(&ev.local) {
        ak = ak.with_site(bb_id);
    }
    all_alias_keys.push(ak);
    shared_mem_alias_keys.insert(ak);
    ops.push(CirStmtOp::SharedMemAccess {
        alias: ak,
        is_write: ev.is_write,
        ty_name,
        bb: bb_id,
        anchor,
    });
}

fn map_sync_lock_kind(ty: &LockGuardTy<'_>) -> LockKind {
    match ty {
        LockGuardTy::StdMutex(_) => LockKind::StdMutex,
        LockGuardTy::ParkingLotMutex(_) => LockKind::ParkingLotMutex,
        LockGuardTy::SpinMutex(_) => LockKind::SpinMutex,
        LockGuardTy::StdRwLockRead(_) => LockKind::StdRwLockRead,
        LockGuardTy::StdRwLockWrite(_) => LockKind::StdRwLockWrite,
        LockGuardTy::ParkingLotRead(_) => LockKind::ParkingLotRwLockRead,
        LockGuardTy::ParkingLotWrite(_) => LockKind::ParkingLotRwLockWrite,
        LockGuardTy::SpinRead(_) => LockKind::SpinRwLockRead,
        LockGuardTy::SpinWrite(_) => LockKind::SpinRwLockWrite,
    }
}

fn extract_into_future_forward<'tcx>(
    coro_layout: Option<&CoroutineLayoutResolver<'tcx>>,
    body: &Body<'tcx>,
    callee_path: &str,
    args: &[rustc_span::Spanned<Operand<'tcx>>],
    origins: &FxHashMap<PlaceSlot, FutureState>,
) -> Option<FutureState> {
    if callee_path.contains("IntoFuture::into_future")
        || callee_path.contains("Pin")
            && (callee_path.ends_with("::new_unchecked") || callee_path.ends_with("::as_mut"))
        || callee_path.contains("DerefMut::deref_mut")
    {
        if let Some(p) = args.first().and_then(|a| a.node.place()) {
            return origins
                .get(&canonical_place_slot(coro_layout, body, &p))
                .or_else(|| origins.get(&(p.local, None, None)))
                .cloned();
        }
    }
    None
}

fn is_tokio_guard_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: ty::Ty<'tcx>,
    key_api_regex: &KeyApiRegex,
) -> bool {
    if let TyKind::Adt(adt, _) = ty.kind() {
        return key_api_regex.is_tokio_guard_type(&tcx.def_path_str(adt.did()));
    }
    false
}

fn is_tokio_semaphore_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: ty::Ty<'tcx>,
    key_api_regex: &KeyApiRegex,
) -> bool {
    if let TyKind::Adt(adt, _) = ty.kind() {
        return key_api_regex.is_tokio_semaphore_type(&tcx.def_path_str(adt.did()));
    }
    false
}

fn is_tokio_semaphore_permit_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: ty::Ty<'tcx>,
    key_api_regex: &KeyApiRegex,
) -> bool {
    if let TyKind::Adt(adt, _) = ty.kind() {
        return key_api_regex.is_tokio_semaphore_permit_type(&tcx.def_path_str(adt.did()));
    }
    false
}

fn peel_refs<'tcx>(mut ty: ty::Ty<'tcx>) -> ty::Ty<'tcx> {
    while let TyKind::Ref(_, inner, _) = ty.kind() {
        ty = *inner;
    }
    ty
}

fn classify_channel_local<'tcx>(
    tcx: TyCtxt<'tcx>,
    db: &mut DiagnosticDb,
    ty: ty::Ty<'tcx>,
    detected_bounds: DetectedChannelBounds,
    key_api_regex: &KeyApiRegex,
) -> Option<PrimitiveLocalTag> {
    let TyKind::Adt(adt, substs) = ty.kind() else {
        return None;
    };
    let path = tcx.def_path_str(adt.did());
    let (family, endpoint) = key_api_regex.classify_channel_endpoint(&path)?;
    let elem_ty = substs
        .types()
        .next()
        .map(|t| format!("{t:?}"))
        .unwrap_or_default();

    let (pair_prefix, channel_kind) = match (family, endpoint) {
        (ChannelEndpointFamily::StdMpsc, ChannelEndpoint::Sender) => {
            ("std_mpsc", ChannelKind::StdMpsc)
        }
        (ChannelEndpointFamily::StdSyncChannel, _) => (
            "std_mpsc",
            ChannelKind::StdSyncChannel {
                bound: detected_bounds.std_sync.unwrap_or(1),
            },
        ),
        (ChannelEndpointFamily::StdMpsc, ChannelEndpoint::Receiver) => {
            let ck = match detected_bounds.std_sync {
                Some(b) if !detected_bounds.has_std_unbounded => {
                    ChannelKind::StdSyncChannel { bound: b }
                }
                _ => ChannelKind::StdMpsc,
            };
            ("std_mpsc", ck)
        }
        (ChannelEndpointFamily::TokioMpscUnbounded, _) => (
            "tokio_mpsc_unbounded",
            ChannelKind::TokioMpsc { bound: None },
        ),
        (ChannelEndpointFamily::TokioMpscBounded, _) => (
            "tokio_mpsc",
            ChannelKind::TokioMpsc {
                bound: Some(detected_bounds.tokio_mpsc.unwrap_or(4)),
            },
        ),
        (ChannelEndpointFamily::TokioOneshot, _) => ("tokio_oneshot", ChannelKind::TokioOneshot),
    };
    let pair_key = db.intern(&format!("{pair_prefix}:{elem_ty}"));
    Some(PrimitiveLocalTag::ChannelEndpoint {
        channel_kind,
        endpoint,
        pair_key,
    })
}

fn is_tokio_notify_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: ty::Ty<'tcx>,
    key_api_regex: &KeyApiRegex,
) -> bool {
    if let TyKind::Adt(adt, _) = peel_refs(ty).kind() {
        return key_api_regex.is_tokio_notify_type(&tcx.def_path_str(adt.did()));
    }
    false
}

fn is_barrier_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: ty::Ty<'tcx>,
    key_api_regex: &KeyApiRegex,
) -> bool {
    if let TyKind::Adt(adt, _) = ty.kind() {
        return key_api_regex.is_barrier_type(&tcx.def_path_str(adt.did()));
    }
    false
}

fn is_once_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: ty::Ty<'tcx>,
    key_api_regex: &KeyApiRegex,
) -> bool {
    if let TyKind::Adt(adt, _) = ty.kind() {
        return key_api_regex.is_once_type(&tcx.def_path_str(adt.did()));
    }
    false
}

fn is_atomic_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: ty::Ty<'tcx>,
    key_api_regex: &KeyApiRegex,
) -> bool {
    if let TyKind::Adt(adt, _) = ty.kind() {
        return key_api_regex.is_atomic_type(&tcx.def_path_str(adt.did()));
    }
    false
}

fn resolve_sync_callable_func_id<'tcx>(
    tcx: TyCtxt<'tcx>,
    instance: Instance<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &Body<'tcx>,
    op: &Operand<'tcx>,
    func_id_by_def: &FxHashMap<DefId, u32>,
) -> Option<u32> {
    let raw_ty = match op {
        Operand::Move(place) | Operand::Copy(place) => place.ty(body, tcx).ty,
        Operand::Constant(c) => {
            if let Const::Unevaluated(u, _) = c.const_
                && let Some(&fid) = func_id_by_def.get(&u.def)
            {
                return Some(fid);
            }
            c.ty()
        }
        _ => return None,
    };
    let inst_ty = crate::util::safe_instantiate_mir_ty(tcx, instance, typing_env, raw_ty);
    let def_id = match *inst_ty.kind() {
        TyKind::Closure(d, _) => Some(d),
        TyKind::FnDef(d, substs) => crate::util::safe_resolve_instance(
            tcx,
            typing_env,
            d,
            substs.skip_binder(),
        )
        .map(|i| i.def_id())
        .or(Some(d)),
        _ => None,
    }?;
    func_id_by_def.get(&def_id).copied()
}

fn resolve_operand_func_id<'tcx>(
    tcx: TyCtxt<'tcx>,
    instance: Instance<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &Body<'tcx>,
    op: &Operand<'tcx>,
    func_id_by_def: &FxHashMap<DefId, u32>,
) -> Option<u32> {
    let raw_ty = match op {
        Operand::Move(place) | Operand::Copy(place) => place.ty(body, tcx).ty,
        Operand::Constant(c) => {
            if let Const::Unevaluated(u, _) = c.const_
                && let Some(&fid) = func_id_by_def.get(&u.def)
            {
                return Some(fid);
            }
            c.ty()
        }
        _ => return None,
    };
    let inst_ty = crate::util::safe_instantiate_mir_ty(tcx, instance, typing_env, raw_ty);
    let def_id = match *inst_ty.kind() {
        TyKind::Closure(d, _) | TyKind::Coroutine(d, _) => Some(d),
        TyKind::CoroutineClosure(d, _) => Some(tcx.coroutine_for_closure(d)),
        TyKind::FnDef(d, substs) => crate::util::safe_resolve_instance(
            tcx,
            typing_env,
            d,
            substs.skip_binder(),
        )
        .map(|i| i.def_id())
        .or(Some(d)),
        _ => None,
    }?;
    func_id_by_def.get(&def_id).copied()
}

#[allow(clippy::too_many_arguments)]
fn track_vec_joinhandles<'tcx>(
    callee_name: &str,
    args: &[rustc_span::Spanned<Operand<'tcx>>],
    dest: Local,
    local_ref_source: &FxHashMap<Local, Local>,
    joinhandle_vec_locals: &FxHashSet<Local>,
    vec_alias_source: &mut FxHashMap<Local, Local>,
    iter_vec_source: &mut FxHashMap<Local, Local>,
    option_vec_source: &mut FxHashMap<Local, Local>,
    handle_vec_source: &mut FxHashMap<Local, Local>,
) {
    if callee_name.contains("::push") {
        if let Some(vec_ref) = args.first().and_then(|a| a.node.place()).map(|p| p.local) {
            let vec_local = local_ref_source.get(&vec_ref).copied().unwrap_or(vec_ref);
            let root = vec_alias_source.get(&vec_local).copied().unwrap_or(vec_local);
            if joinhandle_vec_locals.contains(&root) {
                vec_alias_source.insert(vec_local, root);
            }
        }
    } else if callee_name.contains("into_iter") {
        if let Some(src) = args.first().and_then(|a| a.node.place()).map(|p| p.local) {
            let root = vec_alias_source.get(&src).copied().unwrap_or(src);
            if joinhandle_vec_locals.contains(&root) {
                iter_vec_source.insert(dest, root);
            }
        }
    } else if callee_name.contains("::next") {
        if let Some(iref) = args.first().and_then(|a| a.node.place()).map(|p| p.local) {
            let ilocal = local_ref_source.get(&iref).copied().unwrap_or(iref);
            if let Some(&vroot) = iter_vec_source.get(&ilocal) {
                option_vec_source.insert(dest, vroot);
            }
        }
    } else if callee_name.contains("::unwrap") {
        if let Some(opt_l) = args.first().and_then(|a| a.node.place()).map(|p| p.local) {
            if let Some(&vroot) = option_vec_source.get(&opt_l) {
                handle_vec_source.insert(dest, vroot);
            }
        }
    }
}

fn atomic_ord_from_variant_name(name: &str) -> Option<AtomicOrd> {
    match name {
        "Relaxed" => Some(AtomicOrd::Relaxed),
        "Release" => Some(AtomicOrd::Release),
        "Acquire" => Some(AtomicOrd::Acquire),
        "AcqRel" => Some(AtomicOrd::AcqRel),
        "SeqCst" => Some(AtomicOrd::SeqCst),
        _ => None,
    }
}

/// Map a `core::sync::atomic::Ordering` discriminant integer (`0..=4`) to [`AtomicOrd`].
fn atomic_ord_from_discriminant(bits: u128) -> AtomicOrd {
    match bits {
        0 => AtomicOrd::Relaxed,
        1 => AtomicOrd::Release,
        2 => AtomicOrd::Acquire,
        3 => AtomicOrd::AcqRel,
        _ => AtomicOrd::SeqCst,
    }
}

fn decode_ordering_const<'tcx>(
    tcx: TyCtxt<'tcx>,
    c: &rustc_middle::mir::ConstOperand<'tcx>,
) -> Option<AtomicOrd> {
    // `core::sync::atomic::Ordering` is a 1-byte enum, so decode via
    // `try_to_scalar_int()` + `to_bits(s.size())` (never `to_u32()`, which
    // fails on 1-byte scalars). Match via ADT discriminants first for full
    // layout independence, falling back to canonical discriminant numbering.
    let s = c.const_.try_to_scalar_int()?;
    let bits = s.to_bits(s.size());
    if let Some(adt_def) = c.ty().ty_adt_def()
        && adt_def.is_enum()
    {
        for (vidx, discr) in adt_def.discriminants(tcx) {
            if discr.val == bits
                && let Some(ord) = atomic_ord_from_variant_name(adt_def.variant(vidx).name.as_str())
            {
                return Some(ord);
            }
        }
    }
    Some(atomic_ord_from_discriminant(bits))
}

fn extract_atomic_ordering<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    arg: Option<&rustc_span::Spanned<Operand<'tcx>>>,
) -> AtomicOrd {
    let Some(arg) = arg else {
        return AtomicOrd::SeqCst;
    };
    match &arg.node {
        Operand::Constant(c) => decode_ordering_const(tcx, c).unwrap_or(AtomicOrd::SeqCst),
        Operand::Move(p) | Operand::Copy(p) => {
            for bb in body.basic_blocks.iter() {
                for stmt in &bb.statements {
                    if let StatementKind::Assign(assign) = &stmt.kind {
                        let (lhs, rhs) = &**assign;
                        if lhs.local == p.local && lhs.projection.is_empty() {
                            match rhs {
                                Rvalue::Use(Operand::Constant(c), _) => {
                                    if let Some(ord) = decode_ordering_const(tcx, c) {
                                        return ord;
                                    }
                                }
                                Rvalue::Aggregate(kind, _) => {
                                    if let AggregateKind::Adt(adt_did, vidx, _, _, _) = &**kind {
                                        let adt_def = tcx.adt_def(*adt_did);
                                        if let Some(ord) = atomic_ord_from_variant_name(
                                            adt_def.variant(*vidx).name.as_str(),
                                        ) {
                                            return ord;
                                        }
                                    }
                                }
                                _ => {}
                            }
                            let s = format!("{rhs:?}");
                            if s.ends_with("Relaxed") {
                                return AtomicOrd::Relaxed;
                            } else if s.ends_with("Release") {
                                return AtomicOrd::Release;
                            } else if s.ends_with("Acquire") {
                                return AtomicOrd::Acquire;
                            } else if s.ends_with("AcqRel") {
                                return AtomicOrd::AcqRel;
                            }
                        }
                    }
                }
            }
            AtomicOrd::SeqCst
        }
        _ => AtomicOrd::SeqCst,
    }
}

fn block_sets_poll_pending<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>, bb_idx: BasicBlock) -> bool {
    let Some(adt_def) = body.return_ty().ty_adt_def() else {
        return false;
    };
    if !adt_def.is_enum() {
        return false;
    }
    let mut pending = None;
    let mut has_ready = false;
    for (idx, variant) in adt_def.variants().iter_enumerated() {
        match variant.name.as_str() {
            "Pending" => pending = Some(idx),
            "Ready" => has_ready = true,
            _ => {}
        }
    }
    let Some(pending_idx) = has_ready.then_some(pending).flatten() else {
        return false;
    };

    let mut sets_pending = false;
    for stmt in &body.basic_blocks[bb_idx].statements {
        match &stmt.kind {
            StatementKind::SetDiscriminant {
                place,
                variant_index,
            } if place.local == RETURN_PLACE && place.projection.is_empty() => {
                sets_pending = *variant_index == pending_idx;
            }
            StatementKind::Assign(assign)
                if assign.0.local == RETURN_PLACE && assign.0.projection.is_empty() =>
            {
                let rvalue = &assign.1;
                let v = match rvalue {
                    Rvalue::Use(Operand::Constant(c), _) => match c.const_ {
                        Const::Unevaluated(u, _) => adt_def
                            .variants()
                            .iter_enumerated()
                            .find(|(_, var)| var.def_id == u.def)
                            .map(|(i, _)| i),
                        eval => eval.try_to_scalar_int().and_then(|s| {
                            let bits = s.to_bits(s.size());
                            adt_def
                                .discriminants(tcx)
                                .find_map(|(i, d)| (d.val == bits).then_some(i))
                        }),
                    },
                    Rvalue::Aggregate(kind, _) => match &**kind {
                        AggregateKind::Adt(_, idx, _, _, _) => Some(*idx),
                        _ => None,
                    },
                    _ => None,
                };
                if let Some(variant) = v {
                    sets_pending = variant == pending_idx;
                }
            }
            _ => {}
        }
    }
    sets_pending
}

fn find_suspend_continuation(body: &Body<'_>, suspend_bb: BasicBlock) -> Option<BasicBlock> {
    for bb in body.basic_blocks.iter() {
        if let TerminatorKind::SwitchInt { targets, .. } = &bb.terminator.kind {
            if targets.all_targets().contains(&suspend_bb) {
                for &t in targets.all_targets() {
                    if t != suspend_bb && !body.basic_blocks[t].is_cleanup {
                        return Some(t);
                    }
                }
            }
        }
    }
    None
}

fn build_coroutine_drop_variants<'tcx>(
    coro_layout: Option<&CoroutineLayoutResolver<'tcx>>,
    func_id: u32,
    blocking: &BlockingCollector<'_, '_, 'tcx>,
    tokio_guards: &FxHashMap<(Local, Option<u32>), (LockKind, AliasKey)>,
    sem_permits: &FxHashMap<(Local, Option<u32>), (u16, AliasKey)>,
    guard_canonical_slot: &FxHashMap<(Local, Option<u32>), (Local, Option<u32>)>,
) -> Vec<CirCoroutineDropVariant> {
    let Some(cl) = coro_layout else {
        return Vec::new();
    };
    let mut by_field: FxHashMap<u32, Vec<CirDropRelease>> = FxHashMap::default();

    for (gid, info) in &blocking.lockguards {
        if let Some(f) = gid.field {
            let rel = CirDropRelease::Lock {
                guard_key: AliasKey::with_field(func_id, gid.local.as_u32(), Some(f)),
                kind: map_sync_lock_kind(&info.lockguard_ty),
            };
            let list = by_field.entry(f).or_default();
            if !list.contains(&rel) {
                list.push(rel);
            }
        }
    }
    for (&(local, field), &(kind, _)) in tokio_guards {
        if let Some(f) = field {
            let (cl_local, cl_field) = guard_canonical_slot
                .get(&(local, Some(f)))
                .copied()
                .unwrap_or((local, Some(f)));
            let rel = CirDropRelease::Lock {
                guard_key: AliasKey::with_field(func_id, cl_local.as_u32(), cl_field),
                kind,
            };
            let list = by_field.entry(f).or_default();
            if !list.contains(&rel) {
                list.push(rel);
            }
        }
    }
    for (&(local, field), &(permits, _)) in sem_permits {
        if let Some(f) = field {
            let (cl_local, cl_field) = guard_canonical_slot
                .get(&(local, Some(f)))
                .copied()
                .unwrap_or((local, Some(f)));
            let rel = CirDropRelease::Semaphore {
                permit_key: AliasKey::with_field(func_id, cl_local.as_u32(), cl_field),
                permits,
            };
            let list = by_field.entry(f).or_default();
            if !list.contains(&rel) {
                list.push(rel);
            }
        }
    }

    let mut out = Vec::new();
    for (v_idx, saved_locals) in cl.collect_variant_drop_saved_locals() {
        let mut releases = Vec::new();
        for sl in saved_locals {
            let enc = encode_saved_local(sl);
            if let Some(list) = by_field.get(&enc) {
                for rel in list {
                    if !releases.contains(rel) {
                        releases.push(rel.clone());
                    }
                }
            }
        }
        if !releases.is_empty() {
            out.push(CirCoroutineDropVariant {
                variant_idx: v_idx.as_u32(),
                releases,
            });
        }
    }
    out
}

fn is_select_disabled_panic_block<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    start_bb: BasicBlock,
    key_api_regex: &KeyApiRegex,
) -> bool {
    let mut cur = start_bb;
    for _ in 0..8 {
        let bdata = &body.basic_blocks[cur];
        match &bdata.terminator.kind {
            TerminatorKind::Call { func, target, .. } => {
                if let Some((callee_def, _)) = func.const_fn_def() {
                    let path = tcx.def_path_str(callee_def);
                    if key_api_regex.is_panic_call(&path) {
                        return true;
                    }
                    if path.contains("core::fmt::") || path.contains("Arguments::") {
                        if let Some(next_bb) = target {
                            cur = *next_bb;
                            continue;
                        }
                    }
                }
                return false;
            }
            TerminatorKind::UnwindTerminate(_) => return true,
            TerminatorKind::Goto { target, .. }
            | TerminatorKind::Drop { target, .. }
            | TerminatorKind::Assert { target, .. }
            | TerminatorKind::FalseEdge {
                real_target: target,
                ..
            }
            | TerminatorKind::FalseUnwind {
                real_target: target,
                ..
            } => {
                cur = *target;
            }
            _ => return false,
        }
    }
    false
}

fn unwrap_combinator_future_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    mut ty: ty::Ty<'tcx>,
) -> ty::Ty<'tcx> {
    for _ in 0..5 {
        match *ty.kind() {
            TyKind::Ref(_, inner, _) | TyKind::RawPtr(inner, _) => {
                ty = inner;
            }
            TyKind::Adt(adt, args) => {
                let path = tcx.def_path_str(adt.did());
                if path.ends_with("::Pin") || path.contains("MaybeDone") || path.contains("Timeout") {
                    if let Some(inner) = args.types().next() {
                        ty = inner;
                        continue;
                    }
                }
                break;
            }
            _ => break,
        }
    }
    ty
}

fn extract_select_branches_from_poll_fn<'tcx>(
    tcx: TyCtxt<'tcx>,
    instance: &Instance<'tcx>,
    body: &Body<'tcx>,
    closure_op: &Operand<'tcx>,
    func_id_by_def: &FxHashMap<DefId, u32>,
    is_select: bool,
    branch_durs: Option<&[Option<u64>]>,
    branch_barriers: Option<&[Option<(AliasKey, u16)>]>,
) -> Option<Vec<CirSelectBranch>> {
    let closure_ty = crate::util::safe_instantiate_mir_ty(tcx, *instance, TypingEnv::post_analysis_no_rigid_aliases(tcx, instance.def_id()), closure_op.ty(body, tcx));
    let TyKind::Closure(_, c_substs) = closure_ty.kind() else {
        return None;
    };
    let mut best_tuple = None;
    for uty in c_substs.as_closure().upvar_tys() {
        let mut cur = crate::util::safe_instantiate_mir_ty(tcx, *instance, TypingEnv::post_analysis_no_rigid_aliases(tcx, instance.def_id()), uty);
        for _ in 0..4 {
            match *cur.kind() {
                TyKind::Ref(_, inner, _) | TyKind::RawPtr(inner, _) => cur = inner,
                TyKind::Adt(adt, args) if tcx.def_path_str(adt.did()).ends_with("::Pin") => {
                    if let Some(inner) = args.types().next() {
                        cur = inner;
                    } else {
                        break;
                    }
                }
                _ => break,
            }
        }
        if let TyKind::Tuple(elems) = cur.kind()
            && !elems.is_empty()
        {
            best_tuple = Some(elems);
            break;
        }
    }
    let elems = best_tuple?;
    let mut branches = Vec::with_capacity(elems.len());
    for (idx, elem) in elems.iter().enumerate() {
        let inner = unwrap_combinator_future_ty(tcx, elem);
        match *inner.kind() {
            TyKind::Coroutine(cid, _) => {
                if let Some(&fid) = func_id_by_def.get(&cid) {
                    branches.push(CirSelectBranch::Coroutine(fid));
                } else if let Some((barrier_key, parties)) =
                    branch_barriers.and_then(|bs| bs.get(idx).copied().flatten())
                {
                    branches.push(CirSelectBranch::BarrierWait {
                        barrier_key,
                        parties,
                    });
                } else if let Some(duration_ns) =
                    branch_durs.and_then(|d| d.get(idx).copied().flatten())
                {
                    branches.push(CirSelectBranch::Timer {
                        duration_ns: Some(duration_ns),
                    });
                } else {
                    let coro_path = tcx.def_path_str(cid);
                    if coro_path.contains("tokio::time::")
                        && (coro_path.contains("Interval")
                            || coro_path.contains("tick")
                            || coro_path.contains("sleep"))
                    {
                        branches.push(CirSelectBranch::Timer { duration_ns: None });
                    } else if is_select {
                        branches.push(CirSelectBranch::ExternalReady);
                    }
                }
            }
            TyKind::CoroutineClosure(cid, _) => {
                let coro_def = tcx.coroutine_for_closure(cid);
                if let Some(&fid) = func_id_by_def.get(&coro_def) {
                    branches.push(CirSelectBranch::Coroutine(fid));
                } else if is_select {
                    branches.push(CirSelectBranch::ExternalReady);
                }
            }
            TyKind::Adt(adt, _)
                if {
                    let p = tcx.def_path_str(adt.did());
                    p.contains("tokio::time::sleep::Sleep") || p == "tokio::time::Sleep"
                } =>
            {
                let duration_ns = branch_durs.and_then(|d| d.get(idx).copied().flatten());
                branches.push(CirSelectBranch::Timer { duration_ns });
            }
            _ => {
                if is_select {
                    branches.push(CirSelectBranch::ExternalReady);
                }
            }
        }
    }
    Some(branches)
}

fn extract_u64_from_const<'tcx>(c: &rustc_middle::mir::ConstOperand<'tcx>) -> Option<u64> {
    c.const_
        .try_to_scalar_int()
        .map(|s| s.to_bits(s.size()) as u64)
}

fn extract_u64_operand<'tcx>(
    op: &Operand<'tcx>,
    local_u64_const: &FxHashMap<Local, u64>,
) -> Option<u64> {
    match op {
        Operand::Constant(c) => extract_u64_from_const(c),
        Operand::Move(p) | Operand::Copy(p) => local_u64_const.get(&p.local).copied(),
        _ => None,
    }
}

fn extract_duration_from_const<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    c: &rustc_middle::mir::ConstOperand<'tcx>,
) -> Option<u64> {
    if !format!("{:?}", c.ty()).contains("Duration") {
        return None;
    }
    let val = match c.const_ {
        Const::Val(cv, _) => Some(cv),
        Const::Unevaluated(u, _) => {
            if u.args.has_non_region_param() {
                None
            } else {
                tcx.const_eval_resolve(typing_env, u, rustc_span::DUMMY_SP)
                    .ok()
            }
        }
        _ => None,
    }?;
    match val {
        ConstValue::Indirect { alloc_id, offset } => {
            if let GlobalAlloc::Memory(alloc) = tcx.global_alloc(alloc_id) {
                let start = offset.bytes_usize();
                if alloc.inner().size().bytes_usize() >= start + 12 {
                    let bytes = alloc
                        .inner()
                        .inspect_with_uninit_and_ptr_outside_interpreter(start..start + 12);
                    let secs = u64::from_le_bytes(bytes[0..8].try_into().ok()?);
                    let nanos = u32::from_le_bytes(bytes[8..12].try_into().ok()?) as u64;
                    if nanos < 1_000_000_000 {
                        return Some(secs.saturating_mul(1_000_000_000).saturating_add(nanos));
                    }
                }
            }
            None
        }
        _ => None,
    }
}

fn extract_duration_operand<'tcx>(
    op: &Operand<'tcx>,
    local_duration_ns: &FxHashMap<Local, u64>,
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
) -> Option<u64> {
    match op {
        Operand::Constant(c) => extract_duration_from_const(tcx, typing_env, c),
        Operand::Move(p) | Operand::Copy(p) => local_duration_ns.get(&p.local).copied(),
        _ => None,
    }
}

fn extract_duration_call_ns<'tcx>(
    callee_path: &str,
    args: &[rustc_span::Spanned<Operand<'tcx>>],
    local_u64_const: &FxHashMap<Local, u64>,
    local_duration_ns: &FxHashMap<Local, u64>,
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
) -> Option<u64> {
    let _ = (local_duration_ns, tcx, typing_env);
    if !(callee_path.contains("time::Duration") || callee_path.contains("time::<impl")) {
        return None;
    }
    let val = args
        .first()
        .and_then(|a| extract_u64_operand(&a.node, local_u64_const))?;
    if callee_path.ends_with("::from_secs") {
        Some(val.saturating_mul(1_000_000_000))
    } else if callee_path.ends_with("::from_millis") {
        Some(val.saturating_mul(1_000_000))
    } else if callee_path.ends_with("::from_micros") {
        Some(val.saturating_mul(1_000))
    } else if callee_path.ends_with("::from_nanos") {
        Some(val)
    } else if callee_path.ends_with("::new") {
        let nanos = args
            .get(1)
            .and_then(|a| extract_u64_operand(&a.node, local_u64_const))
            .unwrap_or(0)
            .min(999_999_999);
        Some(val.saturating_mul(1_000_000_000).saturating_add(nanos))
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn strip_cfg_back_edge_filters_predicate_guard_in_lockstep_with_targets() {
        let mut blk = CirBlock {
            id: 2,
            is_cleanup: false,
            ops: Vec::new(),
            term: CirTerminator::Switch {
                targets: vec![1, 3, 4],
                is_coroutine_entry_dispatch: false,
                predicate_guard: Some((0, vec![Some(0), Some(1), None])),
            },
            anchor: SourceAnchorId::NONE,
        };
        strip_cfg_back_edge(&mut blk, 1);
        match &blk.term {
            CirTerminator::Switch {
                targets,
                predicate_guard,
                ..
            } => {
                assert_eq!(targets, &vec![3, 4]);
                assert_eq!(predicate_guard, &Some((0, vec![Some(1), None])));
            }
            other => panic!("expected Switch, got {other:?}"),
        }

        // Removing the only guarded arm clears `predicate_guard` to `None`.
        strip_cfg_back_edge(&mut blk, 3);
        match &blk.term {
            CirTerminator::Switch {
                targets,
                predicate_guard,
                ..
            } => {
                assert_eq!(targets, &vec![4]);
                assert_eq!(predicate_guard, &None);
            }
            other => panic!("expected Switch, got {other:?}"),
        }

        // Removing the final target turns the block into `Terminal("cycle_cut")`.
        strip_cfg_back_edge(&mut blk, 4);
        assert!(matches!(blk.term, CirTerminator::Terminal { .. }));
    }

    #[test]
    fn atomic_ord_discriminant_decodes_all_one_byte_variants() {
        assert_eq!(atomic_ord_from_discriminant(0), AtomicOrd::Relaxed);
        assert_eq!(atomic_ord_from_discriminant(1), AtomicOrd::Release);
        assert_eq!(atomic_ord_from_discriminant(2), AtomicOrd::Acquire);
        assert_eq!(atomic_ord_from_discriminant(3), AtomicOrd::AcqRel);
        assert_eq!(atomic_ord_from_discriminant(4), AtomicOrd::SeqCst);
    }

    #[test]
    fn canonical_drop_close_clone_helpers_reject_user_helper_names() {
        assert!(is_canonical_drop_call("core::mem::drop"));
        assert!(is_canonical_drop_call("std::mem::drop"));
        assert!(is_canonical_drop_call("core::ops::drop::Drop::drop"));
        assert!(!is_canonical_drop_call("my_crate::drop_guard"));
        assert!(!is_canonical_drop_call("my_crate::drop"));

        assert!(is_channel_primitive_path("tokio::sync::mpsc::bounded::Receiver::close"));
        assert!(!is_channel_primitive_path("my_crate::close_channel"));
        assert!(!is_channel_primitive_path("my_crate::close"));

        assert!(is_std_or_primitive_clone_path("core::clone::Clone::clone"));
        assert!(is_std_or_primitive_clone_path("tokio::sync::mpsc::bounded::Sender::clone"));
        assert!(!is_std_or_primitive_clone_path("my_crate::clone_sender"));
        assert!(!is_std_or_primitive_clone_path("my_crate::clone"));
    }

    #[test]
    fn materialize_assign_lock_acquires_splits_non_goto_blocks_and_replaces_goto_in_place() {
        let db = DiagnosticDb::new();
        let ty_sym = db.intern("*mut u32");
        let pre_op = CirStmtOp::SharedMemAccess {
            alias: AliasKey::new(0, 10),
            is_write: false,
            ty_name: ty_sym,
            bb: 0,
            anchor: SourceAnchorId::NONE,
        };
        let post_op = CirStmtOp::SharedMemAccess {
            alias: AliasKey::new(0, 11),
            is_write: true,
            ty_name: ty_sym,
            bb: 0,
            anchor: SourceAnchorId::NONE,
        };
        let mut blocks = vec![
            // bb0: has a pre-acquire op, a post-acquire op, and a non-Goto terminator (Drop) -> must split!
            CirBlock {
                id: 0,
                is_cleanup: false,
                ops: vec![pre_op, post_op],
                term: CirTerminator::LockRelease {
                    guard_key: AliasKey::new(0, 2),
                    kind: LockKind::StdMutex,
                    target: Some(1),
                    is_cleanup: false,
                    anchor: SourceAnchorId::NONE,
                },
                anchor: SourceAnchorId::NONE,
            },
            // bb1: pure Goto block with no post-acquire ops -> replaced in place!
            CirBlock {
                id: 1,
                is_cleanup: false,
                ops: Vec::new(),
                term: CirTerminator::Goto { target: 2 },
                anchor: SourceAnchorId::NONE,
            },
            CirBlock {
                id: 2,
                is_cleanup: false,
                ops: Vec::new(),
                term: CirTerminator::Return {
                    is_poll_pending: false,
                    suspend_resume_bb: None,
                    anchor: SourceAnchorId::NONE,
                },
                anchor: SourceAnchorId::NONE,
            },
        ];

        let pending = vec![
            PendingAssignLockAcquire {
                bb_id: 0,
                shared_ops_before: 1,
                kind: LockKind::StdMutex,
                guard_key: AliasKey::new(0, 2),
                receiver_key: AliasKey::new(0, 1),
                anchor: SourceAnchorId::NONE,
            },
            PendingAssignLockAcquire {
                bb_id: 1,
                shared_ops_before: 0,
                kind: LockKind::StdMutex,
                guard_key: AliasKey::new(0, 4),
                receiver_key: AliasKey::new(0, 3),
                anchor: SourceAnchorId::NONE,
            },
        ];
        materialize_assign_lock_acquires(&mut blocks, pending, &FxHashMap::default());

        assert_eq!(blocks.len(), 4, "bb0 splits into bb0 + synth bb3; bb1 replaced in place");
        assert_eq!(blocks[0].ops.len(), 1, "pre-acquire op stays in bb0");
        assert!(matches!(
            blocks[0].term,
            CirTerminator::LockAcquire { target: Some(3), .. }
        ));
        assert_eq!(blocks[3].id, 3);
        assert_eq!(blocks[3].ops.len(), 1, "post-acquire op moves into synth bb3 inside lock");
        assert!(matches!(
            blocks[3].term,
            CirTerminator::LockRelease { target: Some(1), .. }
        ));
        assert!(matches!(
            blocks[1].term,
            CirTerminator::LockAcquire { target: Some(2), .. }
        ));
    }
}
