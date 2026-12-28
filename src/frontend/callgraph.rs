//! Whole-program monomorphized call graph construction and indirect/virtual
//! callee fixed-point expansion.
//!
//! # Responsibilities
//! - Performs BFS over monomorphized `Instance<'tcx>` bodies gated by
//!   [`CrateExpansionPolicy`], recording direct calls, nested closure/coroutine
//!   defs, thread/task spawn & join control edges ([`ThreadControlKind`]), and
//!   policy-allowed custom `Drop` destructors (both implicit `TerminatorKind::Drop`
//!   and explicit `core::mem::drop`/`std::mem::drop` calls).
//! - Integrates with whole-program PTA to discover indirect `FnPtr` / `Fn*` and
//!   virtual trait-object callees across bounded expansion rounds.
//!
//! # Key Invariants
//! - `analyzed_instances` persists across `analyze()` invocations (including PTA
//!   refinement rounds) and edge [`CallSiteLocation`] lists are deduplicated,
//!   ensuring each monomorphized body is visited at most once without duplicate edges.
//! - Generic wrapper bodies instantiate operand/place types via
//!   `safe_instantiate_mir_ty` before resolving spawned closures, futures, or
//!   awaited `JoinHandle`s.
//! - [`classify_thread_control`] matches against raw `def_path_str`,
//!   generic-stripped `def_path_str`, and `format_name(def_id)` so generic paths
//!   such as `std::thread::JoinHandle::<T>::join` classify consistently everywhere.

use petgraph::Direction::Incoming;
use petgraph::algo;
use petgraph::dot::{Config, Dot};
use petgraph::graph::NodeIndex;
use petgraph::visit::Bfs;
use petgraph::{Directed, Graph};

use std::collections::{VecDeque, hash_map::RandomState};
use std::fs;
use std::path::Path;

use crate::frontend::api_regex::KeyApiRegex;
use crate::frontend::crate_scope::CrateExpansionPolicy;
use crate::memory::pointsto::AliasId;
use rustc_data_structures::fx::{FxHashMap, FxHashSet};
use rustc_hir::def_id::DefId;
use rustc_middle::mir::visit::Visitor;
use rustc_middle::mir::{
    BasicBlock, Body, Local, LocalDecl, LocalKind, Location, Operand, Place, Terminator,
    TerminatorKind,
};
use rustc_middle::ty::{self, GenericArgs, Instance, TyCtxt, TyKind, TypeVisitableExt, TypingEnv};
use rustc_span::Spanned;

pub type InstanceId = NodeIndex;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ThreadControlKind {
    Spawn,
    Join,
    ScopeSpawn,
    ScopeJoin,
    RayonJoin,
    AsyncSpawn,
    AsyncJoin,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum CallSiteLocation {
    Direct(Location),
    ClosureDef(Local),
    ThreadControl {
        kind: ThreadControlKind,
        location: Location,
        destination: Option<AliasId>,
    },
}

impl CallSiteLocation {
    pub fn location(&self) -> Option<Location> {
        match self {
            Self::Direct(loc) => Some(*loc),
            Self::ThreadControl { location, .. } => Some(*location),
            _ => None,
        }
    }

    pub fn spawn_destination(&self) -> Option<AliasId> {
        match self {
            Self::ThreadControl {
                destination: Some(destination),
                kind:
                    ThreadControlKind::Spawn
                    | ThreadControlKind::ScopeSpawn
                    | ThreadControlKind::AsyncSpawn,
                ..
            } => Some(*destination),
            _ => None,
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum CallGraphNode<'tcx> {
    WithBody(Instance<'tcx>),
    WithoutBody(Instance<'tcx>),
}

impl<'tcx> CallGraphNode<'tcx> {
    pub fn instance(&self) -> &Instance<'tcx> {
        match self {
            CallGraphNode::WithBody(instance) | CallGraphNode::WithoutBody(instance) => instance,
        }
    }

    pub fn match_instance(&self, other: &Instance<'tcx>) -> bool {
        matches!(
            self,
            CallGraphNode::WithBody(instance) | CallGraphNode::WithoutBody(instance)
                if instance == other
        )
    }
}

pub struct CallGraph<'tcx> {
    pub graph: Graph<CallGraphNode<'tcx>, Vec<CallSiteLocation>, Directed>,

    pub spawn_calls: FxHashMap<DefId, FxHashMap<AliasId, FxHashSet<DefId>>>,
    pub indirect_call_targets: FxHashMap<(DefId, BasicBlock), Vec<DefId>>,
    instance_index: FxHashMap<Instance<'tcx>, InstanceId>,
    /// Monomorphized instances whose MIR bodies have already been visited by
    /// `analyze()`, persisted across PTA indirect/virtual expansion rounds so
    /// bodies are never re-analyzed and edges never accumulate duplicate sites.
    analyzed_instances: FxHashSet<Instance<'tcx>>,
}

impl<'tcx> CallGraph<'tcx> {
    pub fn new() -> Self {
        Self {
            graph: Graph::new(),
            spawn_calls: FxHashMap::default(),
            indirect_call_targets: FxHashMap::default(),
            instance_index: FxHashMap::default(),
            analyzed_instances: FxHashSet::default(),
        }
    }

    pub fn get_indirect_callees(&self, caller: DefId, bb: BasicBlock) -> &[DefId] {
        self.indirect_call_targets
            .get(&(caller, bb))
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    pub fn collect_indirect_callees_via_pta(
        &self,
        tcx: TyCtxt<'tcx>,
        alias_engine: &crate::memory::alias_engine::AliasEngine<'tcx>,
    ) -> Vec<(InstanceId, DefId, BasicBlock, Location, Vec<Instance<'tcx>>)> {
        let mut results = Vec::new();
        for idx in self.graph.node_indices() {
            let CallGraphNode::WithBody(caller) = self.graph[idx] else {
                continue;
            };
            if !alias_engine.has_pta_func(caller) {
                continue;
            }
            let body = tcx.instance_mir(caller.def);
            if body.source.promoted.is_some() {
                continue;
            }
            let typing_env = TypingEnv::post_analysis_no_rigid_aliases(tcx, caller.def_id());
            for (bb_idx, bb_data) in body.basic_blocks.iter_enumerated() {
                let TerminatorKind::Call { func, args, .. } = &bb_data.terminator.kind else {
                    continue;
                };
                let func_ty = crate::util::safe_instantiate_mir_ty(
                    tcx,
                    caller,
                    typing_env,
                    func.ty(body, tcx),
                );
                let mut targets: Vec<Instance<'tcx>> = Vec::new();
                match *func_ty.kind() {
                    TyKind::FnPtr(..) => {
                        if let Some(qlocal) = func.place().map(|p| p.local) {
                            targets = alias_engine.resolve_indirect_callees(caller, qlocal);
                        }
                    }
                    TyKind::FnDef(did, _substs) => {
                        let path = tcx.def_path_str(did);
                        if path.contains("Fn::call")
                            || path.contains("FnMut::call_mut")
                            || path.contains("FnOnce::call_once")
                        {
                            if let Some(qlocal) =
                                args.first().and_then(|a| a.node.place()).map(|p| p.local)
                            {
                                targets = alias_engine.resolve_indirect_callees(caller, qlocal);
                            }
                        }
                        // Query PTA virtual dispatch targets unconditionally for every FnDef
                        // site (O(1) map lookup), covering both direct `InstanceKind::Virtual`
                        // trait-object calls and wrapper virtual calls like
                        // `<Pin<Box<dyn Future>> as Future>::poll`.
                        for vt in alias_engine.resolve_virtual_callees(caller, bb_idx.as_u32()) {
                            if !targets.contains(&vt) {
                                targets.push(vt);
                            }
                        }
                    }
                    _ => {}
                }
                if targets.is_empty() {
                    continue;
                }
                let loc = Location {
                    block: bb_idx,
                    statement_index: bb_data.statements.len(),
                };
                results.push((idx, caller.def_id(), bb_idx, loc, targets));
            }
        }
        results
    }

    pub fn resolve_indirect_callees_via_pta(
        &mut self,
        tcx: TyCtxt<'tcx>,
        discovered: Vec<(InstanceId, DefId, BasicBlock, Location, Vec<Instance<'tcx>>)>,
        key_api_regex: &KeyApiRegex,
        expansion_policy: &CrateExpansionPolicy,
    ) -> bool {
        let mut new_instances: Vec<Instance<'tcx>> = Vec::new();
        for (caller_idx, caller_def, bb_idx, loc, targets) in discovered {
            {
                let entry = self
                    .indirect_call_targets
                    .entry((caller_def, bb_idx))
                    .or_default();
                for target_inst in &targets {
                    let tdef = target_inst.def_id();
                    if !entry.contains(&tdef) {
                        entry.push(tdef);
                    }
                }
            }
            for target_inst in targets {
                let tdef = target_inst.def_id();
                let expand = matches!(target_inst.def, ty::InstanceKind::Item(_))
                    && !target_inst.args.has_non_region_param()
                    && expansion_policy.should_expand_def(tcx, tdef, key_api_regex);
                let already_analyzed = self.analyzed_instances.contains(&target_inst);
                let target_idx = self.insert_instance(if expand {
                    CallGraphNode::WithBody(target_inst)
                } else {
                    CallGraphNode::WithoutBody(target_inst)
                });
                if expand && !already_analyzed {
                    new_instances.push(target_inst);
                }
                if let Some(edge_idx) = self.graph.find_edge(caller_idx, target_idx) {
                    let sites = self.graph.edge_weight_mut(edge_idx).unwrap();
                    if !sites.iter().any(|s| s.location() == Some(loc)) {
                        sites.push(CallSiteLocation::Direct(loc));
                    }
                } else {
                    self.graph
                        .add_edge(caller_idx, target_idx, vec![CallSiteLocation::Direct(loc)]);
                }
            }
        }
        if new_instances.is_empty() {
            return false;
        }
        self.analyze(new_instances, tcx, key_api_regex, expansion_policy);
        true
    }

    pub fn format_spawn_calls(&self, tcx: TyCtxt<'tcx>) -> String {
        let mut output = String::from("Spawn calls in functions:\n");

        for (caller_id, spawn_set) in &self.spawn_calls {
            let caller_name = tcx.def_path_str(*caller_id);
            output.push_str(&format!("\nIn function {caller_name}:\n"));

            for (destination, callees) in spawn_set {
                output.push_str(&format!("  - Stored in _{}:\n", destination.local.index()));
                for callee in callees {
                    let closure_name = tcx.def_path_str(*callee);
                    output.push_str(&format!("      * {closure_name}\n"));
                }
            }
        }
        output
    }

    pub fn instance_to_index(&self, instance: &Instance<'tcx>) -> Option<InstanceId> {
        self.instance_index.get(instance).copied()
    }

    pub fn index_to_instance(&self, idx: InstanceId) -> Option<&CallGraphNode<'tcx>> {
        self.graph.node_weight(idx)
    }

    pub fn get_spawn_calls(&self, def_id: DefId) -> Option<&FxHashMap<AliasId, FxHashSet<DefId>>> {
        self.spawn_calls.get(&def_id)
    }

    /// BFS along call edges from the entry function; collects reachable `InstanceId`s.
    /// Used for entry-directed translation (main-reachable only).
    pub fn reachable_from_entry(
        &self,
        tcx: TyCtxt<'tcx>,
        entry_def_id: DefId,
    ) -> FxHashSet<InstanceId> {
        let entry_instance = Instance::mono(tcx, entry_def_id);
        let Some(&entry_idx) = self.instance_index.get(&entry_instance) else {
            return FxHashSet::default();
        };
        self.reachable_from_roots(std::iter::once(entry_idx))
    }

    /// BFS from multiple roots; union of reachable `InstanceId`s.
    /// Pulls in functions that touch locks/atomics/condvars and their callees.
    pub fn reachable_from_roots<I>(&self, roots: I) -> FxHashSet<InstanceId>
    where
        I: IntoIterator<Item = InstanceId>,
    {
        let mut reachable = FxHashSet::default();
        for root in roots {
            let mut bfs = Bfs::new(&self.graph, root);
            while let Some(node) = bfs.next(&self.graph) {
                reachable.insert(node);
            }
        }
        reachable
    }

    pub fn analyze(
        &mut self,
        instances: Vec<Instance<'tcx>>,
        tcx: TyCtxt<'tcx>,
        key_api_regex: &KeyApiRegex,
        expansion_policy: &CrateExpansionPolicy,
    ) {
        let mut pending = instances
            .into_iter()
            .filter_map(|inst| {
                let idx = self.insert_instance(CallGraphNode::WithBody(inst));
                self.analyzed_instances.insert(inst).then_some((idx, inst))
            })
            .collect::<VecDeque<_>>();

        while let Some((caller_idx, caller)) = pending.pop_front() {
            let body = tcx.instance_mir(caller.def);

            if body.source.promoted.is_some() {
                continue;
            }
            let mut collector = CallSiteCollector::new(
                caller,
                caller_idx,
                body,
                tcx,
                key_api_regex,
                expansion_policy,
            );
            collector.visit_body(body);
            for (callee, location) in collector.finish() {
                let expand_callee = matches!(callee.def, ty::InstanceKind::Item(_))
                    && !callee.args.has_non_region_param()
                    && expansion_policy.should_expand_def(tcx, callee.def_id(), key_api_regex);
                let callee_idx = self.insert_instance(if expand_callee {
                    CallGraphNode::WithBody(callee)
                } else {
                    CallGraphNode::WithoutBody(callee)
                });

                if expand_callee && self.analyzed_instances.insert(callee) {
                    pending.push_back((callee_idx, callee));
                }

                if let CallSiteLocation::ThreadControl {
                    kind: ThreadControlKind::Spawn
                    | ThreadControlKind::ScopeSpawn
                    | ThreadControlKind::AsyncSpawn,
                    destination: Some(alias_id),
                    ..
                } = location
                {
                    self.spawn_calls
                        .entry(caller.def_id())
                        .or_default()
                        .entry(alias_id)
                        .or_default()
                        .insert(callee.def_id());
                }
                if let Some(edge_idx) = self.graph.find_edge(caller_idx, callee_idx) {
                    let sites = self.graph.edge_weight_mut(edge_idx).unwrap();
                    if !sites.contains(&location) {
                        sites.push(location);
                    }
                } else {
                    self.graph.add_edge(caller_idx, callee_idx, vec![location]);
                }
            }
        }
    }

    pub fn callsites(
        &self,
        source: InstanceId,
        target: InstanceId,
    ) -> Option<Vec<CallSiteLocation>> {
        let edge = self.graph.find_edge(source, target)?;
        self.graph.edge_weight(edge).cloned()
    }

    pub fn callers(&self, target: InstanceId) -> Vec<InstanceId> {
        self.graph.neighbors_directed(target, Incoming).collect()
    }

    pub fn all_simple_paths(&self, source: InstanceId, target: InstanceId) -> Vec<Vec<InstanceId>> {
        algo::all_simple_paths::<Vec<_>, _, RandomState>(&self.graph, source, target, 0, None)
            .collect::<Vec<_>>()
    }

    #[allow(dead_code)]
    pub fn dot(&self) -> String {
        format!(
            "{:?}",
            Dot::with_config(&self.graph, &[Config::EdgeNoLabel])
        )
    }

    pub fn write_dot<P: AsRef<Path>>(&self, path: P) -> std::io::Result<()> {
        let dot = self.dot();
        if let Some(parent) = path.as_ref().parent() {
            fs::create_dir_all(parent)?;
        }
        fs::write(path, dot)
    }

    fn insert_instance(&mut self, node: CallGraphNode<'tcx>) -> InstanceId {
        let instance = *node.instance();
        if let Some(idx) = self.instance_index.get(&instance) {
            if let CallGraphNode::WithBody(_) = &node {
                if let Some(weight) = self.graph.node_weight_mut(*idx) {
                    if matches!(weight, CallGraphNode::WithoutBody(_)) {
                        *weight = node;
                    }
                }
            }
            return *idx;
        }

        let idx = self.graph.add_node(node);
        self.instance_index.insert(instance, idx);
        idx
    }
}

struct CallSiteCollector<'a, 'tcx> {
    caller: Instance<'tcx>,
    caller_idx: InstanceId,
    body: &'a Body<'tcx>,
    tcx: TyCtxt<'tcx>,
    callsites: Vec<(Instance<'tcx>, CallSiteLocation)>,
    typing_env: TypingEnv<'tcx>,
    key_api_regex: &'a KeyApiRegex,
    expansion_policy: &'a CrateExpansionPolicy,
}

impl<'a, 'tcx> CallSiteCollector<'a, 'tcx> {
    fn new(
        caller: Instance<'tcx>,
        caller_idx: InstanceId,
        body: &'a Body<'tcx>,
        tcx: TyCtxt<'tcx>,
        key_api_regex: &'a KeyApiRegex,
        expansion_policy: &'a CrateExpansionPolicy,
    ) -> Self {
        let typing_env = TypingEnv::post_analysis_no_rigid_aliases(tcx, caller.def_id());
        Self {
            caller,
            caller_idx,
            body,
            tcx,
            callsites: Vec::new(),
            typing_env,
            key_api_regex,
            expansion_policy,
        }
    }

    fn finish(self) -> impl IntoIterator<Item = (Instance<'tcx>, CallSiteLocation)> {
        self.callsites.into_iter()
    }

    fn resolve_instance(&self, def_id: DefId, substs: GenericArgs<'tcx>) -> Option<Instance<'tcx>> {
        crate::util::safe_resolve_instance(self.tcx, self.typing_env, def_id, substs)
    }

    fn operand_closure_instance(
        &self,
        operand: &Operand<'tcx>,
        substs: GenericArgs<'tcx>,
    ) -> Option<Instance<'tcx>> {
        let raw_ty = match operand {
            Operand::Move(place) | Operand::Copy(place) => place.ty(self.body, self.tcx).ty,
            Operand::Constant(constant) => constant.ty(),
            Operand::RuntimeChecks(_) => return None,
        };
        // Instantiate generic parameters in polymorphic spawn/join wrapper bodies
        // (e.g. `fn spawn_task<F: FnOnce()>(f: F)`) before matching closure/coroutine kinds.
        let closure_ty = crate::util::safe_instantiate_mir_ty(
            self.tcx,
            self.caller,
            self.typing_env,
            raw_ty,
        );

        match *closure_ty.kind() {
            ty::Closure(def_id, c_substs) => self.resolve_instance(def_id, c_substs),
            ty::Coroutine(def_id, c_substs) => self.resolve_instance(def_id, c_substs),
            ty::CoroutineClosure(def_id, cc_substs) => {
                let coro_def = self.tcx.coroutine_for_closure(def_id);
                self.resolve_instance(coro_def, cc_substs)
            }
            ty::FnDef(def_id, fn_substs) => self.resolve_instance(def_id, fn_substs.skip_binder()),
            _ => {
                let _ = substs;
                None
            }
        }
    }

    fn handle_spawn_call(
        &mut self,
        args: &[Spanned<Operand<'tcx>>],
        destination: Place<'tcx>,
        location: Location,
        substs: GenericArgs<'tcx>,
        kind: ThreadControlKind,
    ) -> bool {
        let alias_id = AliasId::from_place(self.caller_idx, destination.as_ref());
        for operand in args.iter().take(2) {
            if let Some(callee) = self.operand_closure_instance(&operand.node, substs) {
                self.callsites.push((
                    callee,
                    CallSiteLocation::ThreadControl {
                        kind,
                        location,
                        destination: Some(alias_id),
                    },
                ));
                return true;
            }
        }
        false
    }

    fn handle_rayon_join(
        &mut self,
        args: &[Spanned<Operand<'tcx>>],
        substs: GenericArgs<'tcx>,
        location: Location,
    ) -> bool {
        let mut recorded = false;
        for operand in args {
            if let Some(callee) = self.operand_closure_instance(&operand.node, substs) {
                self.callsites.push((
                    callee,
                    CallSiteLocation::ThreadControl {
                        kind: ThreadControlKind::RayonJoin,
                        location,
                        destination: None,
                    },
                ));
                recorded = true;
            }
        }
        recorded
    }
    fn collect_nested_callables(
        &mut self,
        local: Local,
        ty: ty::Ty<'tcx>,
        depth: usize,
    ) {
        if depth > 4 {
            return;
        }
        match *ty.kind() {
            TyKind::Closure(def_id, substs) | TyKind::Coroutine(def_id, substs) => {
                if let Some(callee_instance) = self.resolve_instance(def_id, substs) {
                    self.callsites
                        .push((callee_instance, CallSiteLocation::ClosureDef(local)));
                }
            }
            TyKind::CoroutineClosure(def_id, substs) => {
                let coro_def = self.tcx.coroutine_for_closure(def_id);
                if let Some(callee_instance) = self.resolve_instance(coro_def, substs) {
                    self.callsites
                        .push((callee_instance, CallSiteLocation::ClosureDef(local)));
                }
            }
            TyKind::Ref(_, inner, _) | TyKind::RawPtr(inner, _) => {
                self.collect_nested_callables(local, inner, depth + 1);
            }
            TyKind::Tuple(elems) => {
                for elem in elems {
                    self.collect_nested_callables(local, elem, depth + 1);
                }
            }
            TyKind::Adt(adt, args) => {
                let path = self.tcx.def_path_str(adt.did());
                if path.ends_with("::Pin")
                    || path.contains("MaybeDone")
                    || path.contains("PollFn")
                    || path.contains("Timeout")
                    || path.contains("__tokio_select_util")
                {
                    for arg_ty in args.types() {
                        self.collect_nested_callables(local, arg_ty, depth + 1);
                    }
                }
            }
            _ => {}
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum DropProjStep {
    Field(u32),
    Index,
}

const MAX_CUSTOM_DROP_DEPTH: usize = 8;

pub fn collect_local_custom_drop_defs<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    ty: ty::Ty<'tcx>,
    depth: usize,
) -> Vec<(DefId, GenericArgs<'tcx>)> {
    collect_custom_drop_defs_matching(tcx, typing_env, ty, depth, &|did| did.is_local())
}

pub fn collect_custom_drop_defs_matching<'tcx, F>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    ty: ty::Ty<'tcx>,
    depth: usize,
    allow_dtor: &F,
) -> Vec<(DefId, GenericArgs<'tcx>)>
where
    F: Fn(DefId) -> bool,
{
    collect_custom_drop_defs_with_paths(tcx, typing_env, ty, depth, allow_dtor)
        .into_iter()
        .map(|(did, args, _)| (did, args))
        .collect()
}

pub fn collect_custom_drop_defs_with_paths<'tcx, F>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    ty: ty::Ty<'tcx>,
    depth: usize,
    allow_dtor: &F,
) -> Vec<(DefId, GenericArgs<'tcx>, Vec<DropProjStep>)>
where
    F: Fn(DefId) -> bool,
{
    fn walk<'tcx, F>(
        tcx: TyCtxt<'tcx>,
        typing_env: TypingEnv<'tcx>,
        ty: ty::Ty<'tcx>,
        depth: usize,
        allow_dtor: &F,
        cur_path: &mut Vec<DropProjStep>,
        active_tys: &mut FxHashSet<ty::Ty<'tcx>>,
        out: &mut Vec<(DefId, GenericArgs<'tcx>, Vec<DropProjStep>)>,
    ) where
        F: Fn(DefId) -> bool,
    {
        if depth > MAX_CUSTOM_DROP_DEPTH
            || !ty.needs_drop(tcx, typing_env)
            || !active_tys.insert(ty)
        {
            return;
        }
        match *ty.kind() {
            TyKind::Adt(adt, args) => {
                if let Some(dtor) = adt.destructor(tcx)
                    && allow_dtor(dtor.did)
                {
                    out.push((dtor.did, args, cur_path.clone()));
                }
                for variant in adt.variants() {
                    for (idx, field) in variant.fields.iter().enumerate() {
                        let fty =
                            crate::util::safe_normalize_ty(tcx, typing_env, field.ty(tcx, args));
                        cur_path.push(DropProjStep::Field(idx as u32));
                        walk(tcx, typing_env, fty, depth + 1, allow_dtor, cur_path, active_tys, out);
                        cur_path.pop();
                    }
                }
            }
            TyKind::Tuple(elems) => {
                for (idx, elem) in elems.iter().enumerate() {
                    cur_path.push(DropProjStep::Field(idx as u32));
                    walk(
                        tcx,
                        typing_env,
                        elem,
                        depth + 1,
                        allow_dtor,
                        cur_path,
                        active_tys,
                        out,
                    );
                    cur_path.pop();
                }
            }
            TyKind::Array(elem, _) => {
                cur_path.push(DropProjStep::Index);
                walk(
                    tcx,
                    typing_env,
                    elem,
                    depth + 1,
                    allow_dtor,
                    cur_path,
                    active_tys,
                    out,
                );
                cur_path.pop();
            }
            _ => {}
        }
        active_tys.remove(&ty);
    }

    let mut out = Vec::new();
    let mut cur_path = Vec::new();
    let mut active_tys = FxHashSet::default();
    walk(
        tcx,
        typing_env,
        ty,
        depth,
        allow_dtor,
        &mut cur_path,
        &mut active_tys,
        &mut out,
    );
    out
}

impl<'a, 'tcx> Visitor<'tcx> for CallSiteCollector<'a, 'tcx> {
    fn visit_terminator(&mut self, terminator: &Terminator<'tcx>, location: Location) {
        if let TerminatorKind::Call {
            ref func,
            ref args,
            destination,
            ..
        } = terminator.kind
        {
            let func_ty = crate::util::safe_instantiate_mir_ty(
                self.tcx,
                self.caller,
                self.typing_env,
                func.ty(self.body, self.tcx),
            );

            if let ty::FnDef(def_id, substs) = *func_ty.kind() {
                let substs = substs.skip_binder();
                let fn_path = self.tcx.def_path_str(def_id);
                let fn_fmt = crate::util::format_name(def_id);
                let awaited_ty = args
                    .first()
                    .and_then(|arg| arg.node.place())
                    .map(|place| {
                        let inst_ty = crate::util::safe_instantiate_mir_ty(
                            self.tcx,
                            self.caller,
                            self.typing_env,
                            place.ty(self.body, self.tcx).ty,
                        );
                        format!("{inst_ty:?}")
                    })
                    .unwrap_or_default();
                let control_kind = classify_thread_control(
                    self.tcx,
                    def_id,
                    &fn_fmt,
                    self.key_api_regex,
                )
                .or_else(|| classify_async_join_by_ty(&fn_path, &awaited_ty));
                if let Some(control_kind) = control_kind {
                    match control_kind {
                        ThreadControlKind::Spawn
                        | ThreadControlKind::ScopeSpawn
                        | ThreadControlKind::AsyncSpawn => {
                            if self.handle_spawn_call(
                                args.as_ref(),
                                destination,
                                location,
                                substs,
                                control_kind,
                            ) {
                                return;
                            }
                        }
                        ThreadControlKind::RayonJoin => {
                            if self.handle_rayon_join(args.as_ref(), substs, location) {
                                return;
                            }
                        }
                        ThreadControlKind::Join
                        | ThreadControlKind::ScopeJoin
                        | ThreadControlKind::AsyncJoin => {
                            if let Some(callee) = self.resolve_instance(def_id, substs) {
                                let alias_id =
                                    AliasId::from_place(self.caller_idx, destination.as_ref());
                                self.callsites.push((
                                    callee,
                                    CallSiteLocation::ThreadControl {
                                        kind: control_kind,
                                        location,
                                        destination: Some(alias_id),
                                    },
                                ));
                            }
                            return;
                        }
                    }
                }

                // Explicit `std::mem::drop(x)` / `core::mem::drop(x)` lowers to a
                // `Call` rather than `TerminatorKind::Drop`, so discover any policy-allowed
                // custom `Drop::drop` impls reachable through its argument type here too.
                if (fn_path == "core::mem::drop" || fn_path == "std::mem::drop")
                    && let Some(arg0) = args.first()
                {
                    let drop_ty = crate::util::safe_instantiate_mir_ty(
                        self.tcx,
                        self.caller,
                        self.typing_env,
                        arg0.node.ty(self.body, self.tcx),
                    );
                    for (dtor_did, dtor_substs) in collect_custom_drop_defs_matching(
                        self.tcx,
                        self.typing_env,
                        drop_ty,
                        0,
                        &|did| {
                            self.expansion_policy
                                .should_expand_def(self.tcx, did, self.key_api_regex)
                        },
                    ) {
                        if let Some(callee) = self.resolve_instance(dtor_did, dtor_substs) {
                            self.callsites
                                .push((callee, CallSiteLocation::Direct(location)));
                        }
                    }
                }

                // `Once::call_once` / `OnceLock::get_or_init` invoke their initializer
                // closure/fn (`args[1]`). Zero-capturing closures lower to `Operand::Constant`
                // with no `LocalDecl`, so record the direct call edge here to keep
                // initializer bodies and their callees entry-reachable.
                let stripped_path = strip_generic_args(&fn_path);
                if (self.key_api_regex.is_once_call(&fn_path)
                    || self.key_api_regex.is_once_call(&stripped_path))
                    && let Some(arg1) = args.get(1)
                    && let Some(init_callee) = self.operand_closure_instance(&arg1.node, substs)
                {
                    self.callsites
                        .push((init_callee, CallSiteLocation::Direct(location)));
                }

                if let Some(callee) = self.resolve_instance(def_id, substs) {
                    self.callsites
                        .push((callee, CallSiteLocation::Direct(location)));
                }
            }
        } else if let TerminatorKind::Drop { place, .. } = terminator.kind {
            let drop_ty = crate::util::safe_instantiate_mir_ty(
                self.tcx,
                self.caller,
                self.typing_env,
                place.ty(self.body, self.tcx).ty,
            );
            for (dtor_did, dtor_substs) in collect_custom_drop_defs_matching(
                self.tcx,
                self.typing_env,
                drop_ty,
                0,
                &|did| self.expansion_policy.should_expand_def(self.tcx, did, self.key_api_regex),
            ) {
                if let Some(callee) = self.resolve_instance(dtor_did, dtor_substs) {
                    self.callsites
                        .push((callee, CallSiteLocation::Direct(location)));
                }
            }
        }
        self.super_terminator(terminator, location);
    }

    fn visit_local_decl(&mut self, local: Local, local_decl: &LocalDecl<'tcx>) {
        let func_ty = crate::util::safe_instantiate_mir_ty(
            self.tcx,
            self.caller,
            self.typing_env,
            local_decl.ty,
        );
        match self.body.local_kind(local) {
            LocalKind::Arg | LocalKind::ReturnPointer => {}
            _ => self.collect_nested_callables(local, func_ty, 0),
        }
        self.super_local_decl(local, local_decl);
    }
}

use crate::util::has_pn_attribute;

/// Strip balanced `<...>` generic argument lists (and preceding `::` turbofish)
/// from a Rust path string so regexes matching `Type::method` work uniformly on
/// `tcx.def_path_str` outputs like `std::thread::JoinHandle::<T>::join`.
pub(crate) fn strip_generic_args(path: &str) -> String {
    let mut out = String::with_capacity(path.len());
    let mut depth = 0usize;
    for ch in path.chars() {
        match ch {
            '<' => {
                if depth == 0 && out.ends_with("::") {
                    out.truncate(out.len() - 2);
                }
                depth += 1;
            }
            '>' => {
                depth = depth.saturating_sub(1);
            }
            _ if depth == 0 => out.push(ch),
            _ => {}
        }
    }
    out
}

pub fn classify_thread_control(
    tcx: TyCtxt<'_>,
    def_id: DefId,
    fn_path: &str,
    key_api_regex: &KeyApiRegex,
) -> Option<ThreadControlKind> {
    // Check attributes first
    if has_pn_attribute(tcx, def_id, "pn_spawn") {
        return Some(ThreadControlKind::Spawn);
    }
    if has_pn_attribute(tcx, def_id, "pn_join") {
        return Some(ThreadControlKind::Join);
    }
    if has_pn_attribute(tcx, def_id, "pn_scope_spawn") {
        return Some(ThreadControlKind::ScopeSpawn);
    }
    if has_pn_attribute(tcx, def_id, "pn_scope_join") {
        return Some(ThreadControlKind::ScopeJoin);
    }
    if has_pn_attribute(tcx, def_id, "pn_rayon_join") {
        return Some(ThreadControlKind::RayonJoin);
    }

    // Match against the caller-supplied path, generic-stripped path, and
    // `format_name(def_id)` so callers passing either `tcx.def_path_str` or
    // `format_name` classify generic methods identically.
    let stripped = strip_generic_args(fn_path);
    let fmt_name = crate::util::format_name(def_id);
    let candidates = [fn_path, stripped.as_str(), fmt_name.as_str()];

    if candidates.iter().any(|c| {
        RAYON_JOIN_PATTERNS
            .iter()
            .any(|pattern| c.contains(pattern))
    }) {
        return Some(ThreadControlKind::RayonJoin);
    }

    if candidates
        .iter()
        .any(|c| key_api_regex.scope_spawn.is_match(c))
    {
        return Some(ThreadControlKind::ScopeSpawn);
    }

    if candidates
        .iter()
        .any(|c| key_api_regex.scope_join.is_match(c))
    {
        return Some(ThreadControlKind::ScopeJoin);
    }

    if candidates
        .iter()
        .any(|c| key_api_regex.async_spawn.is_match(c))
    {
        return Some(ThreadControlKind::AsyncSpawn);
    }

    if candidates
        .iter()
        .any(|c| key_api_regex.async_join.is_match(c))
    {
        return Some(ThreadControlKind::AsyncJoin);
    }

    if candidates
        .iter()
        .any(|c| key_api_regex.thread_spawn.is_match(c))
    {
        return Some(ThreadControlKind::Spawn);
    }

    if candidates
        .iter()
        .any(|c| key_api_regex.thread_join.is_match(c))
    {
        return Some(ThreadControlKind::Join);
    }

    None
}

/// Detect an async join (`.await` on a `JoinHandle`) by inspecting the awaited
/// future's type. The poll / `into_future` callee is usually a blanket `impl`
/// (`core::future::IntoFuture::into_future`, `Pin<&mut _>::poll`), so its
/// def-path never mentions `JoinHandle` and the regex classifier misses it.
/// Only the `Future::poll` call is the actual join: `.await` lowers to both an
/// `into_future` wrapper call and a `poll` call, and wiring *both* to the spawned
/// task's end consumes that token twice, blocking `main` at the second join.
pub fn classify_async_join_by_ty(fn_path: &str, awaited_ty: &str) -> Option<ThreadControlKind> {
    if fn_path.contains("::poll") && awaited_ty.contains("JoinHandle") {
        Some(ThreadControlKind::AsyncJoin)
    } else {
        None
    }
}

const RAYON_JOIN_PATTERNS: &[&str] = &["rayon_core::join", "rayon::join"];

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::PnConfig;

    #[test]
    fn strip_generic_args_enables_thread_control_regex_matching() {
        let regex = KeyApiRegex::new(&PnConfig::default());
        assert_eq!(
            strip_generic_args("std::thread::JoinHandle::<i32>::join"),
            "std::thread::JoinHandle::join"
        );
        assert!(regex.thread_join.is_match(&strip_generic_args(
            "std::thread::JoinHandle::<()>::join"
        )));
        assert!(regex.scope_spawn.is_match(&strip_generic_args(
            "std::thread::scoped::Scope::<'scope, 'env>::spawn"
        )));
        assert!(regex.async_join.is_match(&strip_generic_args(
            "tokio::task::JoinHandle::<Result<(), ()>>::poll"
        )));
    }

    #[test]
    fn classify_async_join_by_ty_only_matches_poll_on_joinhandle() {
        assert_eq!(
            classify_async_join_by_ty(
                "core::future::future::Future::poll",
                "core::pin::Pin<&mut tokio::task::join::JoinHandle<()>>"
            ),
            Some(ThreadControlKind::AsyncJoin)
        );
        assert_eq!(
            classify_async_join_by_ty(
                "core::future::into_future::IntoFuture::into_future",
                "tokio::task::join::JoinHandle<()>"
            ),
            None
        );
    }
}
