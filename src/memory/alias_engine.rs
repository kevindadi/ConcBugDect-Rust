//! Facade over the whole-program, field-sensitive, k-CFA pointer analysis
//! ([`PtaAliasAnalysis`]).
//!
//! Exposes the compiler-side PTA contract consumed by the call-graph fixed
//! point (`extend_from_callgraph`, `finalize_virtual_fallbacks`,
//! `resolve_indirect_callees`, `resolve_virtual_callees`) and on-demand
//! synchronization-primitive export (`export_points_to_index` ->
//! `pn_backend::ir::PointsToIndex`).

extern crate rustc_middle;

use rustc_middle::ty::{Instance, TyCtxt};

use crate::config::PnConfig;
use crate::frontend::callgraph::CallGraph;
use crate::frontend::crate_scope::CrateExpansionPolicy;
use crate::memory::pta::PtaAliasAnalysis;

pub struct AliasEngine<'tcx> {
    /// Whole-program field-sensitive / k-CFA engine (already solved).
    pta: PtaAliasAnalysis<'tcx>,
}

impl<'tcx> AliasEngine<'tcx> {
    /// Construct the engine with the configured call-site sensitivity (`k`) and
    /// cross-crate expansion policy. The PTA is built (constraints solved)
    /// eagerly here so subsequent queries are cheap.
    pub fn new(
        tcx: TyCtxt<'tcx>,
        callgraph: &CallGraph<'tcx>,
        config: &PnConfig,
        expansion_policy: &CrateExpansionPolicy,
    ) -> Self {
        let mut pta = PtaAliasAnalysis::with_policy(
            tcx,
            config.pta_k,
            expansion_policy.clone(),
        );
        pta.build_from_callgraph(callgraph);
        Self { pta }
    }

    /// Incrementally build any newly discovered call-graph instances (e.g.
    /// after indirect-call resolution) without rebuilding existing constraints.
    pub fn extend_from_callgraph(&mut self, callgraph: &CallGraph<'tcx>) {
        self.pta.extend_from_callgraph(callgraph);
    }

    /// Apply conservative fallback to any virtual call sites still unresolved
    /// after CallGraph+PTA fixed-point expansion completes.
    pub fn finalize_virtual_fallbacks(&mut self) {
        self.pta.finalize_virtual_fallbacks();
    }

    /// Whether `instance` was translated into the PTA engine.
    pub fn has_pta_func(&self, instance: Instance<'tcx>) -> bool {
        self.pta.has_pta_func(instance)
    }

    pub fn resolve_indirect_callees(
        &self,
        caller: Instance<'tcx>,
        local: rustc_middle::mir::Local,
    ) -> Vec<Instance<'tcx>> {
        self.pta.resolve_indirect_callees(caller, local)
    }

    pub fn resolve_virtual_callees(
        &self,
        caller: Instance<'tcx>,
        bb: u32,
    ) -> Vec<Instance<'tcx>> {
        self.pta.resolve_virtual_callees(caller, bb)
    }

    /// Human-readable points-to dump from the engine.
    pub fn format_points_to_report(&self) -> String {
        self.pta.format_report()
    }

    /// Export solved points-to bitmaps on demand for the collected
    /// synchronization-primitive `AliasKey`s into compiler-independent
    /// [`pn_backend::ir::PointsToIndex`].
    ///
    /// `shared_mem_keys` marks the subset of `keys` originating from
    /// `CirStmtOp::SharedMemAccess` so whole-aggregate accesses soundly overlap
    /// descendant field/element accesses without affecting sync-container locks.
    pub fn export_points_to_index(
        &mut self,
        keys: &[pn_backend::ir::AliasKey],
        shared_mem_keys: &rustc_data_structures::fx::FxHashSet<pn_backend::ir::AliasKey>,
        instance_map: &rustc_data_structures::fx::FxHashMap<u32, Instance<'tcx>>,
    ) -> pn_backend::ir::PointsToIndex {
        self.pta
            .export_points_to_index(keys, shared_mem_keys, instance_map)
    }
}
