//! `rustc_driver::Callbacks` orchestration for the full ConcBugDect-Rust
//! verification pipeline.
//!
//! # Responsibilities
//! - Configures rustc (`OptLevel::No`, `DebugInfo::None`) and filters invocations
//!   to executable entry targets (`tcx.entry_fn(()).is_some() && !opts.test`),
//!   skipping Cargo build scripts (`/build/`) and library/test targets.
//! - Seeds [`CallGraph`] strictly from policy-allowed CGU `MonoItem::Fn` entries,
//!   handles `--stop-after mir` after target filtering and MIR DOT dumping, and
//!   runs bounded CallGraph + PTA fixed-point indirect/virtual callee expansion.
//! - Drives MIR -> CIR lowering, CEGAR lazy-predicate refinement, Petri-net
//!   reduction, POR state-space exploration, property checks, and multi-format
//!   report emission (using the active example crate name for `--examples`).

extern crate rustc_driver;
extern crate rustc_hir;

use std::fmt::{Debug, Formatter, Result};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use log::{debug, error, info, warn};
use pn_check::{
    CheckConfig, CheckMode, CheckReport, SpecFormula, SymbolicDeadlockVerdict, run_checks,
};
use pn_engine::{
    CsrStateGraph, ExploreConfig, PropertyPreservingReducer, SearchStrategy, StaticPor, VisibleSet,
    explore,
};
use pn_ir::{ApproximationWarning, CirProgram, CompiledNet, DiagnosticDb};
use pn_model::{LowerOptions, ModelRegistry, compile_cir_to_net};
use pn_report::{ReportEmitConfig, ReportFormat, emit_all_outputs};
use rustc_data_structures::fx::FxHashSet;
use rustc_driver::Compilation;
use rustc_hir::def_id::LOCAL_CRATE;
use rustc_interface::interface;
use rustc_middle::mono::MonoItem;
use rustc_middle::ty::{Instance, TyCtxt};
use serde::Serialize;

use crate::config::AliasUnknownPolicy;
use crate::frontend::{CallGraph, CrateExpansionPolicy, KeyApiRegex};
use crate::memory::alias_engine::AliasEngine;
use crate::options::{DetectorKind, Options, StopAfter};
use crate::util::mem_watcher::MemoryWatcher;

#[derive(Clone)]
pub struct PTACallbacks {
    pub options: Options,
    pub output_directory: PathBuf,
}

impl PTACallbacks {
    pub fn new(options: Options) -> Self {
        let diagnostics_output = options.analysis_output_dir();

        Self {
            options,
            output_directory: diagnostics_output,
        }
    }

    fn ensure_output_directory(&self) {
        std::fs::create_dir_all(&self.output_directory).unwrap_or_else(|e| {
            log::debug!("Warning: Failed to create output directory: {}", e);
        });
    }

    fn check_modes(&self) -> Vec<CheckMode> {
        let mut out = Vec::with_capacity(self.options.modes.len());
        for m in &self.options.modes {
            match m {
                DetectorKind::Deadlock => out.push(CheckMode::Deadlock),
                DetectorKind::DataRace => out.push(CheckMode::DataRace),
                DetectorKind::AtomicityViolation => out.push(CheckMode::Atomic),
                DetectorKind::Async => out.push(CheckMode::Async),
                DetectorKind::Starvation => out.push(CheckMode::Starvation),
                DetectorKind::Order => out.push(CheckMode::Order),
                DetectorKind::Soundness => out.push(CheckMode::Soundness),
                DetectorKind::Boundedness => out.push(CheckMode::Boundedness),
                DetectorKind::Check => out.push(CheckMode::Check),
                DetectorKind::All => out.push(CheckMode::All),
                DetectorKind::PointsTo => {}
            }
        }
        if out.is_empty() {
            out.push(CheckMode::Deadlock);
        }
        out
    }

    fn modes_label(&self) -> String {
        self.options
            .modes
            .iter()
            .map(|m| match m {
                DetectorKind::All => "All",
                DetectorKind::Deadlock => "Deadlock",
                DetectorKind::AtomicityViolation => "AtomicityViolation",
                DetectorKind::DataRace => "DataRace",
                DetectorKind::Async => "Async",
                DetectorKind::Starvation => "Starvation",
                DetectorKind::Order => "Order",
                DetectorKind::Soundness => "Soundness",
                DetectorKind::Boundedness => "Boundedness",
                DetectorKind::Check => "Check",
                DetectorKind::PointsTo => "PointsTo",
            })
            .collect::<Vec<_>>()
            .join(",")
    }

    fn report_formats(&self) -> Vec<ReportFormat> {
        let mut out = Vec::new();
        for f in &self.options.report_formats {
            match f.to_ascii_lowercase().as_str() {
                "text" => out.push(ReportFormat::Text),
                "html" => out.push(ReportFormat::Html),
                "sarif" => out.push(ReportFormat::Sarif),
                "json" => out.push(ReportFormat::Json),
                _ => {}
            }
        }
        if out.is_empty() {
            out = vec![ReportFormat::Text, ReportFormat::Html, ReportFormat::Sarif];
        }
        out
    }
}

impl Debug for PTACallbacks {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        "PTACallbacks".fmt(f)
    }
}

impl Default for PTACallbacks {
    fn default() -> Self {
        Self::new(Options::default())
    }
}

impl rustc_driver::Callbacks for PTACallbacks {
    fn config(&mut self, config: &mut rustc_interface::interface::Config) {
        config.opts.optimize = rustc_session::config::OptLevel::No;
        config.opts.debuginfo = rustc_session::config::DebugInfo::None;
    }

    fn after_analysis<'tcx>(
        &mut self,
        compiler: &rustc_interface::interface::Compiler,
        tcx: TyCtxt<'tcx>,
    ) -> rustc_driver::Compilation {
        compiler.sess.dcx().abort_if_errors();
        if self
            .output_directory
            .to_str()
            .expect("valid string")
            .contains("/build/")
        {
            return Compilation::Continue;
        }

        let analyzed = self.analyze_with_pta(compiler, tcx);

        if analyzed && self.options.stop_after != StopAfter::None {
            Compilation::Stop
        } else {
            Compilation::Continue
        }
    }
}

impl PTACallbacks {
    fn analyze_with_pta<'tcx>(&mut self, _compiler: &interface::Compiler, tcx: TyCtxt<'tcx>) -> bool {
        if tcx.sess.opts.unstable_opts.no_codegen || !tcx.sess.opts.output_types.should_codegen() {
            return false;
        }

        let current_crate_name = tcx.crate_name(LOCAL_CRATE).to_string();
        let is_test_crate = tcx.sess.opts.test;
        if is_test_crate {
            debug!(
                "skip Petri net analysis for test harness crate `{current_crate_name}` (`--test` is not supported; an executable entry function is required)"
            );
            return false;
        }

        let has_entry_fn = tcx.entry_fn(()).is_some();
        let pkg_name = std::env::var("CARGO_PKG_NAME").ok();

        if !has_entry_fn {
            if self.options.targets_current_crate(&current_crate_name) {
                warn!(
                    "Skipping crate `{current_crate_name}`: no entry function (`fn main`) found. ConcBugDetector requires an executable entry function and does not analyze library crates."
                );
            } else {
                debug!(
                    "skip Petri net analysis for library crate `{current_crate_name}` (no entry function)"
                );
            }
            return false;
        }

        if !self.options.targets_invocation(
            &current_crate_name,
            pkg_name.as_deref(),
            is_test_crate,
            has_entry_fn,
        ) {
            debug!(
                "skip Petri net construction for crate {} (target crate: {}, kind: {:?}, has_entry_fn={})",
                current_crate_name,
                self.options.crate_name,
                self.options.target_kind,
                has_entry_fn,
            );
            return false;
        }

        let report_crate_name = if self.options.targets_current_crate(&current_crate_name) {
            self.options.crate_name.clone()
        } else {
            current_crate_name.clone()
        };

        self.output_directory = self.options.analysis_output_dir_for(&current_crate_name);
        self.ensure_output_directory();

        // Start memory profiling only after confirming this invocation targets an
        // analyzed executable crate so skipped dependencies never spawn watcher threads.
        let mut mem_watcher = MemoryWatcher::new();
        mem_watcher.start();

        let manifest_dir = std::env::var_os("CARGO_MANIFEST_DIR")
            .map(PathBuf::from)
            .or_else(|| {
                self.options
                    .input_file
                    .as_ref()
                    .and_then(|p| p.parent().map(Path::to_path_buf))
            });
        let mut expansion_policy = CrateExpansionPolicy::from_options(
            &current_crate_name,
            &self.options,
            manifest_dir.as_deref(),
        );
        // When analyzing example binaries (`examples/*.rs`), automatically allow
        // expanding the package's own library crate (`CARGO_PKG_NAME`).
        if !matches!(self.options.target_kind, crate::options::TargetKindFilter::Default)
            && !expansion_policy.whitelist_only
            && let Some(ref pkg) = pkg_name
        {
            let norm_pkg = pkg.replace('-', "_");
            if norm_pkg != expansion_policy.local_crate
                && !expansion_policy.blacklist.contains(&norm_pkg)
            {
                expansion_policy.explicit_crates.insert(norm_pkg);
            }
        }

        let key_api_regex = KeyApiRegex::new(&self.options.config);
        let entry_def_id = tcx.entry_fn(()).map(|(id, _)| id);
        let cgus = tcx.collect_and_partition_mono_items(()).codegen_units;
        let mut instances: Vec<Instance<'tcx>> = cgus
            .iter()
            .flat_map(|cgu| {
                cgu.items().iter().filter_map(|(mono_item, _)| {
                    if let MonoItem::Fn(instance) = mono_item {
                        let def_id = instance.def_id();
                        let keep = entry_def_id == Some(def_id)
                            || (matches!(
                                instance.def,
                                rustc_middle::ty::InstanceKind::Item(_)
                            ) && !rustc_middle::ty::TypeVisitableExt::has_non_region_param(
                                &instance.args,
                            ) && (def_id.is_local()
                                || expansion_policy.should_expand_def(
                                    tcx,
                                    def_id,
                                    &key_api_regex,
                                )));
                        keep.then_some(*instance)
                    } else {
                        None
                    }
                })
            })
            .collect();
        if let Some(entry_did) = entry_def_id
            && tcx.is_mir_available(entry_did)
        {
            let entry_inst = Instance::mono(tcx, entry_did);
            if !instances.contains(&entry_inst) {
                instances.push(entry_inst);
            }
        }

        if self.options.dump_options.dump_mir {
            self.dump_mir_dots(tcx, &instances);
        }

        if self.options.stop_after == StopAfter::AfterMir {
            log::info!("Stopping analysis after MIR output");
            mem_watcher.stop();
            return true;
        }

        let mut callgraph = CallGraph::new();
        callgraph.analyze(
            instances.clone(),
            tcx,
            &key_api_regex,
            &expansion_policy,
        );

        if self.options.dump_options.dump_call_graph {
            if let Err(err) = callgraph.write_dot(self.output_directory.join("callgraph.dot")) {
                error!("failed to write call graph dot file: {err}");
            } else {
                info!("call graph dot exported");
            }
        }

        if self.options.stop_after == StopAfter::AfterCallGraph {
            log::info!("Stopping analysis after call graph construction");
            mem_watcher.stop();
            return true;
        }

        // Single-pass MIR -> Compiler-Independent CIR + DiagnosticDb extraction + Points-to analysis
        // with bounded CallGraph + PTA fixed-point expansion for indirect and virtual callees.
        let mut alias_engine =
            AliasEngine::new(tcx, &callgraph, &self.options.config, &expansion_policy);
        for _ in 0..8 {
            let discovered_indirect = callgraph.collect_indirect_callees_via_pta(tcx, &alias_engine);
            if discovered_indirect.is_empty() {
                break;
            }
            let added_new = callgraph.resolve_indirect_callees_via_pta(
                tcx,
                discovered_indirect,
                &key_api_regex,
                &expansion_policy,
            );
            if !added_new {
                break;
            }
            alias_engine.extend_from_callgraph(&callgraph);
        }
        alias_engine.finalize_virtual_fallbacks();
        let (cir, mut db) = crate::frontend::mir_to_cir::extract_mir_cir(
            tcx,
            &callgraph,
            &mut alias_engine,
            &self.options,
            &key_api_regex,
            &expansion_policy,
        );
        if cir.entry_func.is_none() {
            warn!(
                "Skipping crate `{current_crate_name}`: entry function MIR was not lowered into CIR."
            );
            mem_watcher.stop();
            return true;
        }

        let cir_issues = pn_ir::validate_cir(&cir);
        if !cir_issues.is_empty() {
            for issue in &cir_issues {
                warn!("CIR validation issue: {issue}");
            }
        }

        if self.options.dump_options.dump_cir {
            let path = self.output_directory.join("cir.txt");
            let text = format!("{cir:#?}");
            if let Err(err) = std::fs::write(&path, text) {
                error!("failed to write CIR debug dump to {:?}: {err}", path);
            }
        }

        if self.options.dump_options.dump_cir_json {
            let cir_path = self.output_directory.join("cir.json");
            match serde_json::to_string_pretty(&cir) {
                Ok(json) => {
                    if let Err(err) = std::fs::write(&cir_path, json) {
                        error!("failed to write CIR JSON dump to {:?}: {err}", cir_path);
                    }
                }
                Err(err) => error!("failed to serialize CIR JSON: {err}"),
            }
            let diag_path = self.output_directory.join("diag.json");
            match serde_json::to_string_pretty(&db.snapshot()) {
                Ok(json) => {
                    if let Err(err) = std::fs::write(&diag_path, json) {
                        error!("failed to write DiagnosticSnapshot JSON to {:?}: {err}", diag_path);
                    }
                }
                Err(err) => error!("failed to serialize DiagnosticSnapshot JSON: {err}"),
            }
        }

        let wants_points_to = self.options.modes.contains(&DetectorKind::PointsTo)
            || matches!(self.options.detector_kind, DetectorKind::PointsTo);
        let points_to_only = !self.options.modes.is_empty()
            && self
                .options
                .modes
                .iter()
                .all(|m| matches!(m, DetectorKind::PointsTo));

        if self.options.dump_options.dump_points_to || wants_points_to {
            let report = alias_engine.format_points_to_report();
            let path = self.output_directory.join("points_to_report.txt");
            if let Err(err) = std::fs::write(&path, report) {
                error!("failed to write points-to report to {:?}: {err}", path);
            } else {
                info!("points-to report exported to {:?}", path);
            }
        }

        if self.options.stop_after == StopAfter::AfterPointsTo || points_to_only {
            log::info!("Stopping analysis after pointer analysis");
            mem_watcher.stop();
            return true;
        }

        // Parse user temporal logic specs from CLI, pn.toml, and embedded `#[pn::spec(...)]`
        let mut specs = Vec::new();
        for (idx, raw) in self.options.cli_specs.iter().enumerate() {
            match pn_check::parse_spec_named(&format!("cli_spec_{idx}"), raw) {
                Ok(sp) => specs.push(sp),
                Err(e) => error!("invalid --spec formula: {e}"),
            }
        }
        for (name, raw) in &self.options.config.specs {
            match pn_check::parse_spec_named(name, raw) {
                Ok(sp) => specs.push(sp),
                Err(e) => error!("invalid config spec `{name}`: {e}"),
            }
        }
        for (idx, (fn_spur, raw, _anchor)) in cir.embedded_specs.iter().enumerate() {
            let def_name = format!("{}#{}", db.resolve(*fn_spur), idx);
            match pn_check::parse_spec_named(&def_name, raw) {
                Ok(sp) => specs.push(sp),
                Err(e) => error!("invalid embedded #[pn::spec] on `{def_name}`: {e}"),
            }
        }

        let check_modes = self.check_modes();
        let needs_shared_mem = !specs.is_empty()
            || check_modes
                .iter()
                .any(|m| matches!(m, CheckMode::DataRace | CheckMode::All | CheckMode::Check));
        let needs_por_off = check_modes
            .iter()
            .any(|m| matches!(m, CheckMode::DataRace | CheckMode::Boundedness | CheckMode::All));
        let por_mode = if !self.options.config.por_enabled || needs_por_off {
            pn_engine::PorMode::Off
        } else if specs
            .iter()
            .any(|s| matches!(s, pn_check::SpecFormula::Ctl { .. }))
            || check_modes.iter().any(|m| {
                matches!(
                    m,
                    CheckMode::Deadlock
                        | CheckMode::Starvation
                        | CheckMode::Async
                        | CheckMode::Soundness
                        | CheckMode::Check
                )
            })
        {
            pn_engine::PorMode::Branching
        } else {
            pn_engine::PorMode::Liveness
        };

        let cir_prog = &cir;
        let db_ckpt = db.checkpoint();
        let registry = ModelRegistry::with_builtins();
        let check_cfg = CheckConfig {
            modes: check_modes,
            specs: specs.clone(),
            enable_state_eq_pruning: self.options.config.state_eq_prune,
            compute_p_invariants: true,
            enable_symbolic_check: self.options.config.enable_symbolic_check,
        };

        let max_iters = if self.options.stop_after == StopAfter::AfterPetriNet
            || self.options.stop_after == StopAfter::AfterStateGraph
        {
            0
        } else {
            self.options.config.cegar_max_iters
        };

        let Some(bundle) = self.verify_cir_with_cegar(
            &report_crate_name,
            &callgraph,
            cir_prog,
            &mut db,
            db_ckpt,
            &registry,
            &specs,
            &check_cfg,
            por_mode,
            needs_shared_mem,
            max_iters,
            true,
        ) else {
            mem_watcher.stop();
            return true;
        };

        if let Some(ref sym) = bundle.check_report.stats.symbolic_deadlock {
            log::info!("Structural siphon/trap deadlock analysis: {:?}", sym);
        }

        self.write_summary_metrics(
            &report_crate_name,
            &callgraph,
            &db,
            bundle.net.places.len(),
            bundle.net.transitions.len(),
            bundle.csr_graph.state_count(),
            bundle.csr_graph.edge_count(),
            bundle.csr_graph.deadlock_states.len(),
            bundle.csr_graph.truncated,
            Some(&bundle.check_report),
            bundle.net_construct_time,
            bundle.net_reduce_time,
            bundle.sg_build_time,
            bundle.cegar_iterations,
            bundle.cegar_refined_predicates,
        );

        let por = StaticPor::build(&bundle.net, &bundle.spec_trans_post);
        let emit_cfg = self.emit_cfg(&report_crate_name);
        if let Err(err) = emit_all_outputs(
            &bundle.net,
            &db,
            &bundle.csr_graph,
            &por,
            &bundle.check_report,
            &emit_cfg,
        ) {
            error!("failed to emit analysis reports: {err}");
        }

        mem_watcher.stop();
        true
    }

    fn emit_cfg(&self, crate_name: &str) -> ReportEmitConfig {
        ReportEmitConfig {
            output_dir: self.output_directory.clone(),
            crate_name: crate_name.to_string(),
            modes_label: self.modes_label(),
            formats: self.report_formats(),
            emit_stdout_color: true,
            emit_slice_dots: true,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn verify_cir_with_cegar<'tcx>(
        &self,
        report_crate_name: &str,
        callgraph: &CallGraph<'tcx>,
        cir: &CirProgram,
        db: &mut DiagnosticDb,
        db_ckpt: (usize, usize, usize),
        registry: &ModelRegistry,
        specs: &[SpecFormula],
        check_cfg: &CheckConfig,
        por_mode: pn_engine::PorMode,
        needs_shared_mem: bool,
        max_iters: usize,
        emit_debug_artifacts: bool,
    ) -> Option<VerifiedNetBundle> {
        let mut active_lazy_predicates: FxHashSet<(u32, u32)> = Default::default();
        let mut cegar_iterations = 0usize;

        for iter in 0..=max_iters {
            db.restore(db_ckpt);
            let lower_opts = LowerOptions {
                conservative_unknown_alias: matches!(
                    self.options.config.alias_unknown_policy,
                    AliasUnknownPolicy::Conservative
                ),
                model_unwind_cleanup: self.options.config.unwind_enabled_compat(),
                emit_shared_mem: needs_shared_mem,
                timer_ordering: self.options.config.timer_ordering,
                enable_modular_summaries: self.options.config.enable_modular_summaries,
                active_lazy_predicates: active_lazy_predicates.iter().copied().collect(),
                ..LowerOptions::default()
            };

            let net_construct_start = Instant::now();
            let raw_net = compile_cir_to_net(cir, db, registry, &lower_opts);
            let net_construct_time = net_construct_start.elapsed();
            log::info!("Compiled Petri net in {:?} (cegar iter {iter})", net_construct_time);

            let raw_net_issues = pn_ir::validate_net(&raw_net, Some(db));
            if !raw_net_issues.is_empty() {
                for issue in &raw_net_issues {
                    warn!("Raw CompiledNet validation issue: {issue}");
                }
            }

            if emit_debug_artifacts && iter == 0 {
                for (idx, res) in db
                    .resources()
                    .iter()
                    .filter(|r| r.kind.is_lock())
                    .enumerate()
                {
                    log::info!(
                        "[lockgroup-detail] group #{}: {} ({:?})",
                        idx,
                        res.display_name,
                        res.kind
                    );
                }
            }

            if emit_debug_artifacts && self.options.dump_options.dump_petri_net {
                if let Err(err) = raw_net.write_dot(&self.output_directory.join("petrinet_raw.dot")) {
                    error!("failed to write raw Petri net dot file: {err}");
                }
            }
            if emit_debug_artifacts && self.options.dump_options.dump_net_json {
                let raw_path = self.output_directory.join("net_raw.json");
                match serde_json::to_string_pretty(&raw_net) {
                    Ok(json) => {
                        if let Err(err) = std::fs::write(&raw_path, json) {
                            error!("failed to write raw net JSON to {:?}: {err}", raw_path);
                        }
                    }
                    Err(err) => error!("failed to serialize raw net JSON: {err}"),
                }
            }

            let (spec_places, spec_trans) = pn_check::collect_spec_observables(&raw_net, db, specs);
            let mut net_reduce_time = None::<Duration>;
            let net: CompiledNet = if self.options.config.reduce_net {
                let reduce_start = Instant::now();
                let vis = VisibleSet::from_net(&raw_net, &spec_places, &spec_trans);
                let res = PropertyPreservingReducer::reduce(
                    &raw_net,
                    &vis,
                    emit_debug_artifacts && self.options.dump_options.dump_petri_net,
                );
                net_reduce_time = Some(reduce_start.elapsed());
                log::info!(
                    "Petri net reduced in {:?}: -{} places, -{} transitions",
                    net_reduce_time,
                    res.removed_places,
                    res.removed_transitions
                );
                if emit_debug_artifacts
                    && self.options.dump_options.dump_petri_net
                    && let Some(stages) = &res.stages
                {
                    let _ = stages
                        .after_loop
                        .write_dot(&self.output_directory.join("petrinet_reduce_1_loop.dot"));
                    let _ = stages
                        .after_sequence
                        .write_dot(&self.output_directory.join("petrinet_reduce_2_sequence.dot"));
                    let _ = stages
                        .after_intermediate
                        .write_dot(&self.output_directory.join("petrinet_reduce_3_intermediate.dot"));
                }
                res.net
            } else {
                raw_net
            };

            let net_issues = pn_ir::validate_net(&net, Some(db));
            if !net_issues.is_empty() {
                for issue in &net_issues {
                    warn!("Reduced CompiledNet validation issue: {issue}");
                }
            }

            if emit_debug_artifacts && self.options.dump_options.dump_petri_net {
                if let Err(err) = net.write_dot(&self.output_directory.join("petrinet.dot")) {
                    error!("failed to write Petri net dot file: {err}");
                }
            }
            if emit_debug_artifacts && self.options.dump_options.dump_net_json {
                let red_path = self.output_directory.join("net_reduced.json");
                match serde_json::to_string_pretty(&net) {
                    Ok(json) => {
                        if let Err(err) = std::fs::write(&red_path, json) {
                            error!("failed to write reduced net JSON to {:?}: {err}", red_path);
                        }
                    }
                    Err(err) => error!("failed to serialize reduced net JSON: {err}"),
                }
                let diag_path = self.output_directory.join("diag.json");
                match serde_json::to_string_pretty(&db.snapshot()) {
                    Ok(json) => {
                        if let Err(err) = std::fs::write(&diag_path, json) {
                            error!("failed to write DiagnosticSnapshot JSON to {:?}: {err}", diag_path);
                        }
                    }
                    Err(err) => error!("failed to serialize DiagnosticSnapshot JSON: {err}"),
                }
            }
            if emit_debug_artifacts && !self.options.dump_options.export_unipn.is_empty() {
                let mut export_opts = pn_unipn::UnipnExportOptions {
                    profile: self.options.dump_options.unipn_profile,
                    include_metadata: true,
                    initial_predicate_variants: Default::default(),
                };
                if export_opts.profile == pn_unipn::UnipnProfileMode::Data {
                    export_opts = export_opts.with_cir_initial_predicates(cir);
                }
                match pn_unipn::write_unipn_exports(
                    &net,
                    Some(db),
                    &export_opts,
                    &self.options.dump_options.export_unipn,
                    &self.output_directory,
                    "unipn_net",
                ) {
                    Ok(manifest) => {
                        for entry in &manifest.exports {
                            log::info!(
                                "Exported UniPN ({}, profile={}) -> {} [approx={:?}, degradations={}]",
                                entry.format.as_str(),
                                manifest.profile_mode,
                                entry.file_name,
                                entry.overall_approximation,
                                entry.degradations.entries.len(),
                            );
                        }
                    }
                    Err(err) => error!("failed to export UniPN model: {err}"),
                }
            }

            if emit_debug_artifacts && self.options.stop_after == StopAfter::AfterPetriNet {
                log::info!("Stopping analysis after Petri net construction");
                return None;
            }

            let (_, spec_trans_post) = pn_check::collect_spec_observables(&net, db, specs);
            let explore_cfg = ExploreConfig {
                strategy: SearchStrategy::Bfs,
                state_limit: self.options.config.state_limit,
                use_por: por_mode != pn_engine::PorMode::Off,
                por_mode,
                threads: self.options.config.threads.max(1),
                fail_fast_deadlock: false,
            };
            let sg_build_start = Instant::now();
            let csr_graph = explore(&net, &explore_cfg, &spec_trans_post);
            let sg_build_time = sg_build_start.elapsed();
            log::info!(
                "State graph built in {:?}: {} states, {} edges",
                sg_build_time,
                csr_graph.state_count(),
                csr_graph.edge_count()
            );

            if csr_graph.truncated {
                db.push_warning(ApproximationWarning::StateSpaceTruncated {
                    explored_states: csr_graph.state_count(),
                    limit: self.options.config.state_limit.unwrap_or(0),
                });
                if emit_debug_artifacts {
                    log::warn!(
                        "State space truncated (limit={:?}); results may be incomplete",
                        self.options.config.state_limit
                    );
                }
            }

            if emit_debug_artifacts && self.options.dump_options.dump_state_graph {
                if let Err(err) =
                    csr_graph.write_dot(&net, &self.output_directory.join("stategraph.dot"))
                {
                    error!("failed to write state graph dot file: {err}");
                }
            }

            if emit_debug_artifacts && self.options.stop_after == StopAfter::AfterStateGraph {
                self.write_summary_metrics(
                    report_crate_name,
                    callgraph,
                    db,
                    net.places.len(),
                    net.transitions.len(),
                    csr_graph.state_count(),
                    csr_graph.edge_count(),
                    csr_graph.deadlock_states.len(),
                    csr_graph.truncated,
                    None,
                    net_construct_time,
                    net_reduce_time,
                    sg_build_time,
                    0,
                    0,
                );
                log::info!("Stopping analysis after state graph construction");
                return None;
            }

            let check_report = run_checks(&net, db, &csr_graph, check_cfg);
            if iter < max_iters {
                // Collect declared lazy predicates and their optional function-entry
                // initial variants so CEGAR detects immediate initial-value conflicts
                // and never wastes a pass re-refining already-eager predicates.
                let mut lazy_pred_ids: FxHashSet<(u32, u32)> = FxHashSet::default();
                let mut initial_variants: rustc_data_structures::fx::FxHashMap<(u32, u32), u8> =
                    rustc_data_structures::fx::FxHashMap::default();
                for func in &cir.funcs {
                    for pred in &func.predicates {
                        if pred.lazy {
                            lazy_pred_ids.insert((func.id, pred.id));
                            if let Some(init_v) = pred.initial_variant {
                                initial_variants.insert((func.id, pred.id), init_v);
                            }
                        }
                    }
                }
                let spurious = pn_check::find_spurious_predicates_with_initial(
                    &net,
                    &check_report,
                    &initial_variants,
                );
                let new_preds: Vec<(u32, u32)> = spurious
                    .into_iter()
                    .filter(|p| lazy_pred_ids.contains(p) && !active_lazy_predicates.contains(p))
                    .collect();
                if !new_preds.is_empty() {
                    cegar_iterations = iter + 1;
                    active_lazy_predicates.extend(new_preds);
                    log::info!(
                        "CEGAR iter {}: refining {} lazy predicate(s)",
                        cegar_iterations,
                        active_lazy_predicates.len()
                    );
                    continue;
                }
            }

            return Some(VerifiedNetBundle {
                net,
                net_construct_time,
                net_reduce_time,
                sg_build_time,
                csr_graph,
                spec_trans_post,
                check_report,
                cegar_iterations,
                cegar_refined_predicates: active_lazy_predicates.len(),
            });
        }
        None
    }

    fn dump_mir_dots<'tcx>(&self, tcx: TyCtxt<'tcx>, instances: &[Instance<'tcx>]) {
        use crate::util::mir_dot::write_mir_dot;

        let mir_dir = self.output_directory.join("mir");
        std::fs::create_dir_all(&mir_dir).unwrap_or_else(|e| {
            error!("Failed to create MIR output directory: {}", e);
        });

        for instance in instances {
            let def_id = instance.def_id();
            if !tcx.is_mir_available(def_id) {
                continue;
            }

            let body = tcx.optimized_mir(def_id);
            if body.source.promoted.is_some() {
                continue;
            }

            let fn_name = crate::util::format_name(def_id);
            let safe_fn_name = fn_name
                .replace(':', "_")
                .replace('-', "_")
                .replace('.', "_")
                .replace('/', "_");
            let mir_path = mir_dir.join(format!("{}.dot", safe_fn_name));

            if let Err(err) = write_mir_dot(tcx, def_id, body, &mir_path) {
                error!("Failed to write MIR dot for {}: {}", fn_name, err);
            } else {
                info!("MIR dot exported: {}", mir_path.display());
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn write_summary_metrics<'tcx>(
        &self,
        crate_name: &str,
        callgraph: &CallGraph<'tcx>,
        db: &DiagnosticDb,
        places: usize,
        transitions: usize,
        state_classes: usize,
        state_edges: usize,
        deadlock_states: usize,
        truncated: bool,
        check_report: Option<&CheckReport>,
        net_construct_time: Duration,
        net_reduce_time: Option<Duration>,
        sg_build_time: Duration,
        cegar_iterations: usize,
        cegar_refined_predicates: usize,
    ) {
        #[derive(Serialize)]
        struct SummaryMetrics {
            callable_functions: usize,
            places: usize,
            transitions: usize,
            state_classes: usize,
            state_edges: usize,
            deadlock_states: usize,
            truncated: bool,
            net_construct_time_ms: u64,
            net_reduce_time_ms: Option<u64>,
            state_graph_build_time_ms: u64,
            p_invariants: usize,
            t_invariants: usize,
            p_invariant_mutex_proofs: usize,
            token_pumps: usize,
            bscc_count: usize,
            is_reversible: bool,
            has_home_state: bool,
            lp_pruned: usize,
            findings_count: usize,
            formal_findings_count: usize,
            static_lint_findings_count: usize,
            cegar_iterations: usize,
            cegar_refined_predicates: usize,
            symbolic_deadlock: Option<String>,
            confidence: String,
        }

        #[derive(Serialize)]
        struct SummaryArtifacts {
            callgraph_dot: &'static str,
            petrinet_dot: &'static str,
            petrinet_raw_dot: &'static str,
            petrinet_reduce_1_loop_dot: &'static str,
            petrinet_reduce_2_sequence_dot: &'static str,
            petrinet_reduce_3_intermediate_dot: &'static str,
            stategraph_dot: &'static str,
            deadlock_report: &'static str,
            datarace_report: &'static str,
            atomicity_report: &'static str,
            points_to_report: &'static str,
            report_html: &'static str,
            report_sarif: &'static str,
        }

        #[derive(Serialize)]
        struct Summary {
            crate_name: String,
            mode: String,
            reduced: bool,
            metrics: SummaryMetrics,
            artifacts: SummaryArtifacts,
        }

        let summary = Summary {
            crate_name: crate_name.to_string(),
            mode: self.modes_label(),
            reduced: self.options.config.reduce_net,
            metrics: SummaryMetrics {
                callable_functions: callgraph.graph.node_count(),
                places,
                transitions,
                state_classes,
                state_edges,
                deadlock_states,
                truncated,
                net_construct_time_ms: net_construct_time.as_millis() as u64,
                net_reduce_time_ms: net_reduce_time.map(|t| t.as_millis() as u64),
                state_graph_build_time_ms: sg_build_time.as_millis() as u64,
                p_invariants: check_report.map(|r| r.stats.p_invariants_found).unwrap_or(0),
                t_invariants: check_report.map(|r| r.stats.t_invariants_found).unwrap_or(0),
                p_invariant_mutex_proofs: check_report
                    .map(|r| r.stats.p_invariant_mutex_proofs)
                    .unwrap_or(0),
                token_pumps: check_report.map(|r| r.stats.token_pumps_found).unwrap_or(0),
                bscc_count: check_report.map(|r| r.stats.bscc_count).unwrap_or(0),
                is_reversible: check_report.is_some_and(|r| r.stats.is_reversible),
                has_home_state: check_report.is_some_and(|r| r.stats.has_home_state),
                lp_pruned: check_report.map(|r| r.stats.lp_pruned_targets).unwrap_or(0),
                findings_count: check_report.map(|r| r.findings.len()).unwrap_or(0),
                formal_findings_count: check_report
                    .map(|r| {
                        r.findings
                            .iter()
                            .filter(|f| f.kind.verification_basis().is_formal())
                            .count()
                    })
                    .unwrap_or(0),
                static_lint_findings_count: check_report
                    .map(|r| {
                        r.findings
                            .iter()
                            .filter(|f| !f.kind.verification_basis().is_formal())
                            .count()
                    })
                    .unwrap_or(0),
                cegar_iterations,
                cegar_refined_predicates,
                symbolic_deadlock: check_report
                    .and_then(|r| r.stats.symbolic_deadlock.as_ref())
                    .map(SymbolicDeadlockVerdict::short_label),
                confidence: format!("{:?}", db.confidence()),
            },
            artifacts: SummaryArtifacts {
                callgraph_dot: "callgraph.dot",
                petrinet_dot: "petrinet.dot",
                petrinet_raw_dot: "petrinet_raw.dot",
                petrinet_reduce_1_loop_dot: "petrinet_reduce_1_loop.dot",
                petrinet_reduce_2_sequence_dot: "petrinet_reduce_2_sequence.dot",
                petrinet_reduce_3_intermediate_dot: "petrinet_reduce_3_intermediate.dot",
                stategraph_dot: "stategraph.dot",
                deadlock_report: "deadlock_report.txt",
                datarace_report: "datarace_report.txt",
                atomicity_report: "atomicity_report.txt",
                points_to_report: "points_to_report.txt",
                report_html: "report.html",
                report_sarif: "report.sarif",
            },
        };

        let path = self.output_directory.join("summary.json");
        match serde_json::to_vec_pretty(&summary) {
            Ok(buf) => {
                if let Err(err) = std::fs::write(&path, buf) {
                    error!("failed to write summary {:?}: {err}", path);
                }
            }
            Err(err) => error!("failed to serialize summary: {err}"),
        }
    }
}

struct VerifiedNetBundle {
    net: CompiledNet,
    net_construct_time: Duration,
    net_reduce_time: Option<Duration>,
    sg_build_time: Duration,
    csr_graph: CsrStateGraph,
    spec_trans_post: Vec<pn_ir::TransId>,
    check_report: CheckReport,
    cegar_iterations: usize,
    cegar_refined_predicates: usize,
}

trait UnwindCompat {
    fn unwind_enabled_compat(&self) -> bool;
}

impl UnwindCompat for crate::config::PnConfig {
    fn unwind_enabled_compat(&self) -> bool {
        false
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    #[test]
    fn callbacks_new_does_not_create_output_directory() {
        let output_root = std::env::temp_dir().join(format!(
            "rustpta_callbacks_new_no_create_{}",
            std::process::id()
        ));
        let output_dir = output_root.join("target_crate");
        let _ = std::fs::remove_dir_all(&output_root);

        let options = Options {
            crate_name: "target_crate".to_string(),
            output: Some(output_root.clone()),
            ..Options::default()
        };

        let callbacks = PTACallbacks::new(options);

        assert_eq!(callbacks.output_directory, PathBuf::from(&output_dir));
        assert!(!output_dir.exists());

        let _ = std::fs::remove_dir_all(&output_root);
    }
}
