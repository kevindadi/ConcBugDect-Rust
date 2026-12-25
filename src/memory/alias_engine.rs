//! Alias-query facade for the Petri-net translation.
//!
//! Wraps the single whole-program, field-sensitive, k-CFA pointer-analysis
//! engine ([`PtaAliasAnalysis`]) behind the `AliasId`-based query surface
//! (`alias` / `alias_atomic` / `points_to`) returning
//! [`ApproximateAliasKind`]. Consumers are agnostic to the backing engine, and
//! new call models (async, macro-expanded code, …) are registered on the
//! engine's [`ModelRegistry`] without touching these call sites.

extern crate rustc_middle;

use rustc_middle::ty::{Instance, TyCtxt};

use crate::config::PnConfig;
use crate::frontend::callgraph::CallGraph;
use crate::frontend::crate_scope::CrateExpansionPolicy;
use crate::memory::pointsto::{AliasId, ApproximateAliasKind};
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

    pub fn alias(&mut self, aid1: AliasId, aid2: AliasId) -> ApproximateAliasKind {
        self.pta.alias(aid1, aid2)
    }

    pub fn alias_atomic(&mut self, aid1: AliasId, aid2: AliasId) -> ApproximateAliasKind {
        self.pta.alias_atomic(aid1, aid2)
    }

    pub fn points_to(&mut self, pointer: AliasId, pointee: AliasId) -> ApproximateAliasKind {
        self.pta.points_to(pointer, pointee)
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

    /// The PTA engine is built whole-program, so no lazy pre-fill is needed.
    /// Kept for API stability with the previous on-demand engine.
    pub fn ensure_pts_for_instances(&mut self, _instances: &[Instance<'tcx>]) {}

    /// Human-readable points-to dump from the engine.
    pub fn format_points_to_report(&self) -> String {
        self.pta.format_report()
    }

    pub fn export_points_to_index(
        &mut self,
        keys: &[pn_ir::AliasKey],
        instance_map: &rustc_data_structures::fx::FxHashMap<u32, Instance<'tcx>>,
    ) -> pn_ir::PointsToIndex {
        self.pta.export_points_to_index(keys, instance_map)
    }
}
