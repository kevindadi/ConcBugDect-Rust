use petgraph::Direction::Incoming;
use petgraph::algo;
use petgraph::dot::{Config, Dot};
use petgraph::visit::Bfs;
use petgraph::{Directed, Graph};

use std::collections::{VecDeque, hash_map::RandomState};
use std::fs;
use std::path::Path;

use crate::analysis::api_patterns::KeyApiRegex;
use crate::analysis::memory::pointsto::AliasId;
use rustc_data_structures::fx::{FxHashMap, FxHashSet};
use rustc_hir::def_id::DefId;
use rustc_middle::mir::visit::Visitor;
use rustc_middle::mir::{
    Body, Local, LocalDecl, LocalKind, Location, Operand, Place, Terminator, TerminatorKind,
};
use rustc_middle::ty::{self, GenericArgs, Instance, TyCtxt, TyKind, TypingEnv};
use rustc_span::Spanned;

pub use crate::analysis::memory::pointsto::InstanceId;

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

#[derive(Copy, Clone, Debug)]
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
    instance_index: FxHashMap<Instance<'tcx>, InstanceId>,
}

impl<'tcx> CallGraph<'tcx> {
    pub fn new() -> Self {
        Self {
            graph: Graph::new(),
            spawn_calls: FxHashMap::default(),
            instance_index: FxHashMap::default(),
        }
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

    /// Forward and reverse instance maps. Collectors that must not name
    /// [`CallGraph`] look ids up through these.
    pub fn instance_maps(
        &self,
    ) -> (
        FxHashMap<Instance<'tcx>, InstanceId>,
        FxHashMap<InstanceId, Instance<'tcx>>,
    ) {
        let forward = self.instance_index.clone();
        let mut back = FxHashMap::default();
        for (instance, id) in &forward {
            back.insert(*id, *instance);
        }
        (forward, back)
    }

    /// Instances in node-index order. Nodes are only added, so index `i` is
    /// `instances[i]`, the same order `node_indices` walks.
    pub fn instances_by_index(&self) -> Vec<Instance<'tcx>> {
        let mut instances = Vec::new();
        for idx in self.graph.node_indices() {
            debug_assert_eq!(idx.index(), instances.len());
            let node = self.index_to_instance(idx).expect("call-graph node");
            instances.push(*node.instance());
        }
        instances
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

    /// Reverse BFS along incoming call edges (`callee -> caller`) from `roots`;
    /// collects all `InstanceId`s that can reach at least one node in `roots`.
    pub fn reverse_reachable_from_roots<I>(&self, roots: I) -> FxHashSet<InstanceId>
    where
        I: IntoIterator<Item = InstanceId>,
    {
        let mut reachable = FxHashSet::default();
        let mut queue = VecDeque::new();
        for root in roots {
            if reachable.insert(root) {
                queue.push_back(root);
            }
        }
        while let Some(node) = queue.pop_front() {
            for caller in self.graph.neighbors_directed(node, Incoming) {
                if reachable.insert(caller) {
                    queue.push_back(caller);
                }
            }
        }
        reachable
    }

    pub fn analyze(
        &mut self,
        instances: Vec<Instance<'tcx>>,
        tcx: TyCtxt<'tcx>,
        key_api_regex: &KeyApiRegex,
        options: &crate::Options,
    ) {
        let mut scheduled = FxHashSet::default();
        let mut pending = instances
            .into_iter()
            .filter_map(|inst| {
                let idx = self.insert_instance(CallGraphNode::WithBody(inst));
                scheduled.insert(inst).then_some((idx, inst))
            })
            .collect::<VecDeque<_>>();

        while let Some((caller_idx, caller)) = pending.pop_front() {
            let body = tcx.instance_mir(caller.def);

            if body.source.promoted.is_some() {
                continue;
            }
            let mut collector =
                CallSiteCollector::new(caller, caller_idx, body, tcx, key_api_regex);
            collector.visit_body(body);
            for (callee, location) in collector.finish() {
                // A dependency crate listed by `--spn-cross-crate` is
                // expanded exactly like a local crate when its MIR is visible
                // to this compilation (inline/generic items or a dependency
                // built with MIR encoding). Without the option the historical
                // local-only boundary is unchanged.
                let callee_name = crate::util::format_name(callee.def_id());
                let cross_crate_expand =
                    !callee.def_id().is_local() && options.cross_crate_matches(&callee_name);
                let expand_callee = (callee.def_id().is_local() || cross_crate_expand)
                    && tcx.is_mir_available(callee.def_id());
                let callee_idx = self.insert_instance(if expand_callee {
                    CallGraphNode::WithBody(callee)
                } else {
                    CallGraphNode::WithoutBody(callee)
                });

                if expand_callee && scheduled.insert(callee) {
                    pending.push_back((callee_idx, callee));
                }

                if let CallSiteLocation::ThreadControl {
                    kind:
                        ThreadControlKind::Spawn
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
                    self.graph.edge_weight_mut(edge_idx).unwrap().push(location);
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
}

impl<'a, 'tcx> CallSiteCollector<'a, 'tcx> {
    fn new(
        caller: Instance<'tcx>,
        caller_idx: InstanceId,
        body: &'a Body<'tcx>,
        tcx: TyCtxt<'tcx>,
        key_api_regex: &'a KeyApiRegex,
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
        }
    }

    fn finish(self) -> impl IntoIterator<Item = (Instance<'tcx>, CallSiteLocation)> {
        self.callsites.into_iter()
    }

    fn resolve_instance(
        &self,
        def_id: DefId,
        substs: GenericArgs<'tcx>,
    ) -> Option<Instance<'tcx>> {
        Instance::try_resolve(self.tcx, self.typing_env, def_id, substs)
            .ok()
            .flatten()
    }

    fn operand_closure_instance(
        &self,
        operand: &Operand<'tcx>,
        substs: GenericArgs<'tcx>,
    ) -> Option<Instance<'tcx>> {
        let closure_ty = match operand {
            Operand::Move(place) | Operand::Copy(place) => place.ty(self.body, self.tcx).ty,
            Operand::Constant(constant) => constant.ty(),
            Operand::RuntimeChecks(_) => {
                todo!("Handle RuntimeChecks operand in call graph analysis");
            }
        };

        match *closure_ty.kind() {
            ty::Closure(def_id, _) | ty::FnDef(def_id, _) => self.resolve_instance(def_id, substs),
            _ => None,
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
            let func_ty = self.caller.instantiate_mir_and_normalize_erasing_regions(
                self.tcx,
                self.typing_env,
                ty::EarlyBinder::bind(self.tcx, func.ty(self.body, self.tcx)),
            );

            if let ty::FnDef(def_id, fn_args) = *func_ty.kind() {
                let substs = crate::util::fn_def_args(self.tcx, fn_args);
                let fn_path = self.tcx.def_path_str(def_id);
                let awaited_ty = args
                    .first()
                    .and_then(|arg| arg.node.place())
                    .map(|place| format!("{:?}", place.ty(self.body, self.tcx).ty))
                    .unwrap_or_default();
                let control_kind =
                    classify_thread_control(self.tcx, def_id, &fn_path, self.key_api_regex)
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

                if let Some(callee) = self.resolve_instance(def_id, substs) {
                    self.callsites
                        .push((callee, CallSiteLocation::Direct(location)));
                }
            }
        }
        self.super_terminator(terminator, location);
    }

    fn visit_local_decl(&mut self, local: Local, local_decl: &LocalDecl<'tcx>) {
        let func_ty = self.caller.instantiate_mir_and_normalize_erasing_regions(
            self.tcx,
            self.typing_env,
            ty::EarlyBinder::bind(self.tcx, local_decl.ty),
        );
        if let TyKind::Closure(def_id, substs) = *func_ty.kind() {
            match self.body.local_kind(local) {
                LocalKind::Arg | LocalKind::ReturnPointer => {}
                _ => {
                    if let Some(callee_instance) = self.resolve_instance(def_id, substs) {
                        self.callsites
                            .push((callee_instance, CallSiteLocation::ClosureDef(local)));
                    }
                }
            }
        }
        self.super_local_decl(local, local_decl);
    }
}

use crate::util::has_spn_attribute;

pub fn classify_thread_control(
    tcx: TyCtxt<'_>,
    def_id: DefId,
    fn_path: &str,
    key_api_regex: &KeyApiRegex,
) -> Option<ThreadControlKind> {
    // Check attributes first
    if has_spn_attribute(tcx, def_id, "pn_spawn") {
        return Some(ThreadControlKind::Spawn);
    }
    if has_spn_attribute(tcx, def_id, "pn_join") {
        return Some(ThreadControlKind::Join);
    }
    if has_spn_attribute(tcx, def_id, "pn_scope_spawn") {
        return Some(ThreadControlKind::ScopeSpawn);
    }
    if has_spn_attribute(tcx, def_id, "pn_scope_join") {
        return Some(ThreadControlKind::ScopeJoin);
    }
    if has_spn_attribute(tcx, def_id, "pn_rayon_join") {
        return Some(ThreadControlKind::RayonJoin);
    }

    if key_api_regex.sync.uses_table() {
        return thread_kind_from_registry(fn_path, key_api_regex);
    }
    None
}

fn thread_kind_from_registry(
    fn_path: &str,
    key_api_regex: &KeyApiRegex,
) -> Option<ThreadControlKind> {
    use crate::analysis::primitives::sync_registry::{SyncEffect, SyncResource};
    let op = key_api_regex.sync.lookup(fn_path)?;
    if op.resource != Some(SyncResource::Thread) {
        return None;
    }
    let scope = fn_path.contains("Scope::") || fn_path.contains("::scope::");
    let rayon = fn_path.contains("rayon");
    let async_task = fn_path.contains("tokio") || fn_path.contains("async_std");
    match op.effect {
        SyncEffect::Spawn if scope => Some(ThreadControlKind::ScopeSpawn),
        SyncEffect::Spawn if async_task => Some(ThreadControlKind::AsyncSpawn),
        SyncEffect::Spawn => Some(ThreadControlKind::Spawn),
        SyncEffect::Join if scope => Some(ThreadControlKind::ScopeJoin),
        SyncEffect::Join if rayon && !scope => Some(ThreadControlKind::RayonJoin),
        SyncEffect::Join if async_task => Some(ThreadControlKind::AsyncJoin),
        SyncEffect::Join => Some(ThreadControlKind::Join),
        _ => None,
    }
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
