extern crate rustc_driver;
extern crate rustc_hir;

use std::fmt::{Debug, Formatter, Result};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use log::{debug, error, info, warn};
use pn_check::{
    CheckConfig, CheckFinding, CheckMode, CheckReport, CheckStats, SpecFormula,
    SymbolicDeadlockVerdict, run_checks,
};
use pn_engine::{
    CsrStateGraph, ExploreConfig, NetLayout, PropertyPreservingReducer, SearchStrategy, StaticPor,
    VisibleSet, explore,
};
use pn_ir::{ApproximationWarning, CirProgram, CompiledNet, DiagnosticDb};
use pn_model::{
    AuditTarget, AuditTargetKind, LowerOptions, ModelRegistry, build_audit_slice,
    compile_cir_to_net, screen_library_candidates, screen_test_candidates,
};
use pn_report::{
    RefinedTrace, ReportEmitConfig, ReportFormat, SliceAggregateStats, emit_all_outputs,
    emit_all_outputs_pre_refined, refine_finding_trace,
};
use rustc_data_structures::fx::FxHashSet;
use rustc_driver::Compilation;
use rustc_hir::def::DefKind;
use rustc_hir::def_id::{DefId, LOCAL_CRATE};
use rustc_interface::interface;
use rustc_middle::mir::TerminatorKind;
use rustc_middle::mono::MonoItem;
use rustc_middle::ty::{GenericArgs, Instance, TyCtxt};
use serde::Serialize;

use crate::config::{AliasUnknownPolicy, LibAuditMode};
use crate::frontend::crate_scope::{discover_workspace_info, should_ignore_function};
use crate::frontend::{CallGraph, CrateExpansionPolicy, KeyApiRegex};
use crate::memory::alias_engine::AliasEngine;
use crate::options::{DetectorKind, Options, StopAfter};
use crate::util::format_name;
use crate::util::mem_watcher::MemoryWatcher;

#[derive(Clone)]
pub struct PTACallbacks {
    pub options: Options,
    pub output_directory: PathBuf,
    test_run: bool,
}

impl PTACallbacks {
    pub fn new(options: Options) -> Self {
        let diagnostics_output = options.analysis_output_dir();

        Self {
            options,
            output_directory: diagnostics_output,
            test_run: false,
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

        if config.opts.test {
            debug!("in test only mode");
        }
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

        if self.options.stop_after == StopAfter::AfterMir {
            log::info!("Stopping analysis after MIR output");
            return Compilation::Stop;
        }

        self.analyze_with_pta(compiler, tcx);

        if self.options.stop_after != StopAfter::None || self.test_run {
            Compilation::Stop
        } else {
            Compilation::Continue
        }
    }
}

impl PTACallbacks {
    fn analyze_with_pta<'tcx>(&mut self, _compiler: &interface::Compiler, tcx: TyCtxt<'tcx>) {
        let mut mem_watcher = MemoryWatcher::new();
        mem_watcher.start();

        if tcx.sess.opts.unstable_opts.no_codegen || !tcx.sess.opts.output_types.should_codegen() {
            return;
        }

        let current_crate_name = tcx.crate_name(LOCAL_CRATE).to_string();
        let is_test_crate = tcx.sess.opts.test;
        let is_bin_crate = tcx
            .crate_types()
            .iter()
            .any(|ct| format!("{ct:?}") == "Executable")
            || tcx.entry_fn(()).is_some();
        let pkg_name = std::env::var("CARGO_PKG_NAME").ok();

        if !self.options.targets_invocation(
            &current_crate_name,
            pkg_name.as_deref(),
            is_test_crate,
            is_bin_crate,
        ) {
            debug!(
                "skip Petri net construction for crate {} (target crate: {}, kind: {:?}, test={}, bin={})",
                current_crate_name,
                self.options.crate_name,
                self.options.target_kind,
                is_test_crate,
                is_bin_crate,
            );
            return;
        }

        self.output_directory = self.options.analysis_output_dir_for(&current_crate_name);
        self.ensure_output_directory();

        let cgus = tcx.collect_and_partition_mono_items(()).codegen_units;
        let mut instances: Vec<Instance<'tcx>> = cgus
            .iter()
            .flat_map(|cgu| {
                cgu.items().iter().filter_map(|(mono_item, _)| {
                    if let MonoItem::Fn(instance) = mono_item {
                        Some(*instance)
                    } else {
                        None
                    }
                })
            })
            .collect();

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
        // When analyzing integration tests (`tests/*.rs`) or examples (`examples/*.rs`),
        // automatically allow expanding the package's own library crate (`CARGO_PKG_NAME`).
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
        let ws_info = manifest_dir
            .as_deref()
            .map(discover_workspace_info)
            .unwrap_or_default();
        let should_run_lib_audit_pre = match self.options.config.lib_audit {
            LibAuditMode::Always => true,
            LibAuditMode::Never => false,
            LibAuditMode::Auto => {
                !is_bin_crate
                    && !is_test_crate
                    && !ws_info.is_multi_crate_workspace
                    && !ws_info.has_bin_target
            }
        };
        let allow_polymorphic =
            should_run_lib_audit_pre && !is_test_crate && self.options.config.enable_polymorphic_lib;

        if allow_polymorphic {
            let poly_extra =
                collect_polymorphic_lib_instances(tcx, &instances, &expansion_policy);
            if !poly_extra.is_empty() {
                info!(
                    "Supplementing standalone library `{}` with {} polymorphic generic MIR item(s)",
                    current_crate_name,
                    poly_extra.len()
                );
                instances.extend(poly_extra);
            }
        }

        let test_entry_defs = discover_test_entry_defs(tcx, &instances);
        if is_test_crate {
            info!(
                "Discovered {} #[test] harness entry function(s) in crate `{}`",
                test_entry_defs.len(),
                current_crate_name
            );
        }

        let mut callgraph = CallGraph::new();
        let key_api_regex = KeyApiRegex::new(&self.options.config);
        callgraph.analyze_with_mode(
            instances.clone(),
            tcx,
            &key_api_regex,
            &expansion_policy,
            allow_polymorphic,
        );

        if self.options.dump_options.dump_mir {
            self.dump_mir_dots(tcx, &instances);
        }

        if self.options.dump_options.dump_call_graph {
            if let Err(err) = callgraph.write_dot(self.output_directory.join("callgraph.dot")) {
                error!("failed to write call graph dot file: {err}");
            } else {
                info!("call graph dot exported");
            }
        }

        if self.options.stop_after == StopAfter::AfterCallGraph {
            log::info!("Stopping analysis after call graph construction");
            return;
        }

        // Single-pass MIR -> Compiler-Independent CIR + DiagnosticDb extraction + Points-to analysis
        let (discovered_indirect, mut alias_engine) = {
            let engine = AliasEngine::new(tcx, &callgraph, &self.options.config, &expansion_policy);
            let d = callgraph.collect_indirect_callees_via_pta(tcx, &engine);
            (d, engine)
        };
        if !discovered_indirect.is_empty() {
            drop(alias_engine);
            callgraph.resolve_indirect_callees_via_pta(
                tcx,
                discovered_indirect,
                &key_api_regex,
                &expansion_policy,
            );
            alias_engine = AliasEngine::new(tcx, &callgraph, &self.options.config, &expansion_policy);
        }
        let (cir, mut db) = crate::frontend::mir_to_cir::extract_mir_cir_with_options(
            tcx,
            &callgraph,
            &mut alias_engine,
            &self.options,
            &key_api_regex,
            &expansion_policy,
            allow_polymorphic,
            &test_entry_defs,
        );

        if self.options.dump_options.dump_cir {
            let path = self.output_directory.join("cir.txt");
            let text = format!("{cir:#?}");
            if let Err(err) = std::fs::write(&path, text) {
                error!("failed to write CIR debug dump to {:?}: {err}", path);
            }
        }

        if self.options.dump_options.dump_points_to
            || matches!(self.options.detector_kind, DetectorKind::PointsTo)
        {
            let report = alias_engine.format_points_to_report();
            let path = self.output_directory.join("points_to_report.txt");
            if let Err(err) = std::fs::write(&path, report) {
                error!("failed to write points-to report to {:?}: {err}", path);
            } else {
                info!("points-to report exported to {:?}", path);
            }
        }

        if self.options.stop_after == StopAfter::AfterPointsTo
            || matches!(self.options.detector_kind, DetectorKind::PointsTo)
        {
            log::info!("Stopping analysis after pointer analysis");
            return;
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
        let needs_shared_mem_for_race = check_modes
            .iter()
            .any(|m| matches!(m, CheckMode::DataRace | CheckMode::All));
        let por_mode = if !self.options.config.por_enabled || needs_shared_mem_for_race {
            pn_engine::PorMode::Off
        } else if specs
            .iter()
            .any(|s| matches!(s, pn_check::SpecFormula::Ctl { .. }))
            || check_modes.iter().any(|m| {
                matches!(
                    m,
                    CheckMode::Deadlock | CheckMode::Starvation | CheckMode::Async | CheckMode::Check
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

        let is_concrete_entry = is_bin_crate || cir_prog.entry_func.is_some();
        let should_run_lib_audit = match self.options.config.lib_audit {
            LibAuditMode::Always => true,
            LibAuditMode::Never => false,
            LibAuditMode::Auto => {
                !is_concrete_entry
                    && !is_test_crate
                    && !ws_info.is_multi_crate_workspace
                    && !ws_info.has_bin_target
            }
        } && self.options.stop_after == StopAfter::None;

        if is_test_crate && !test_entry_defs.is_empty() && self.options.stop_after == StopAfter::None
        {
            let test_cap = self.options.config.lib_audit_max_targets.max(256);
            let (mut targets, test_stats) = screen_test_candidates(cir_prog, &db, test_cap);
            info!(
                "Test-harness audit for `{}`: funcs={}, concurrent_tests_selected={}",
                cir_prog.crate_name, test_stats.total_funcs, test_stats.targets_selected
            );
            if self.options.config.lib_audit == LibAuditMode::Always {
                let (lib_targets, lib_stats) = screen_library_candidates(
                    cir_prog,
                    &db,
                    self.options.config.lib_audit_max_targets,
                );
                let mut seen_kinds: FxHashSet<AuditTargetKind> =
                    targets.iter().map(|t| t.kind.clone()).collect();
                for lt in lib_targets {
                    if seen_kinds.insert(lt.kind.clone()) {
                        targets.push(lt);
                    }
                }
                info!(
                    "Merged explicit --lib-audit targets into test run: abba_pairs={}, shared_pairs={}, total_targets={}",
                    lib_stats.lock_order_pairs,
                    lib_stats.shared_resource_pairs,
                    targets.len()
                );
            }
            self.run_targets_audit_pipeline(
                &callgraph,
                cir_prog,
                &mut db,
                db_ckpt,
                &registry,
                &specs,
                &check_cfg,
                por_mode,
                needs_shared_mem,
                self.options.config.cegar_max_iters,
                targets,
                "Test-harness audit",
            );
            mem_watcher.stop();
            return;
        }

        if !should_run_lib_audit && !is_concrete_entry {
            info!(
                "Skipping two-stage library audit for crate `{}` (lib_audit={:?}, multi_crate_workspace={}, has_bin_target={})",
                current_crate_name,
                self.options.config.lib_audit,
                ws_info.is_multi_crate_workspace,
                ws_info.has_bin_target
            );
        }

        if should_run_lib_audit {
            let (targets, screen_stats) = screen_library_candidates(
                cir_prog,
                &db,
                self.options.config.lib_audit_max_targets,
            );
            info!(
                "Two-stage library audit for `{}`: funcs={} (pub={}), selected={} targets \
                 [single={}, abba_pairs={}, shared_pairs={}, filtered_priv={}, filtered_borrow={}]",
                cir_prog.crate_name,
                screen_stats.total_funcs,
                screen_stats.public_funcs,
                screen_stats.targets_selected,
                screen_stats.single_entries,
                screen_stats.lock_order_pairs,
                screen_stats.shared_resource_pairs,
                screen_stats.pairs_filtered_private,
                screen_stats.pairs_filtered_borrow
            );
            self.run_targets_audit_pipeline(
                &callgraph,
                cir_prog,
                &mut db,
                db_ckpt,
                &registry,
                &specs,
                &check_cfg,
                por_mode,
                needs_shared_mem,
                self.options.config.cegar_max_iters,
                targets,
                "Two-stage library audit",
            );
            mem_watcher.stop();
            return;
        }

        let max_iters = if self.options.stop_after == StopAfter::AfterPetriNet
            || self.options.stop_after == StopAfter::AfterStateGraph
        {
            0
        } else {
            self.options.config.cegar_max_iters
        };

        let Some(bundle) = self.verify_cir_with_cegar(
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
            return;
        };

        if let Some(ref sym) = bundle.check_report.stats.symbolic_deadlock {
            log::info!("Structural siphon/trap deadlock analysis: {:?}", sym);
        }

        self.write_summary_metrics(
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
        let emit_cfg = self.emit_cfg();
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
    }

    fn emit_cfg(&self) -> ReportEmitConfig {
        ReportEmitConfig {
            output_dir: self.output_directory.clone(),
            crate_name: self.options.crate_name.clone(),
            modes_label: self.modes_label(),
            formats: self.report_formats(),
            emit_stdout_color: true,
            emit_slice_dots: true,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn verify_cir_with_cegar<'tcx>(
        &self,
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

            if emit_debug_artifacts && self.options.dump_options.dump_petri_net {
                if let Err(err) = net.write_dot(&self.output_directory.join("petrinet.dot")) {
                    error!("failed to write Petri net dot file: {err}");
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
                let spurious = pn_check::find_spurious_predicates(&net, &check_report);
                let new_preds: Vec<(u32, u32)> = spurious
                    .into_iter()
                    .filter(|p| !active_lazy_predicates.contains(p))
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

    #[allow(clippy::too_many_arguments)]
    fn run_targets_audit_pipeline<'tcx>(
        &self,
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
        targets: Vec<AuditTarget>,
        pipeline_label: &str,
    ) {
        let audit_start = Instant::now();

        let mut agg_findings: Vec<CheckFinding> = Vec::new();
        let mut agg_traces: Vec<Option<RefinedTrace>> = Vec::new();
        let mut agg_slice_nets: Vec<CompiledNet> = Vec::new();
        let mut seen_keys: FxHashSet<(String, Vec<(u32, u32)>)> = FxHashSet::default();
        let mut agg_stats = SliceAggregateStats::default();
        let mut total_deadlock_states = 0usize;
        let mut total_p_inv = 0usize;
        let mut total_lp_pruned = 0usize;
        let mut total_net_construct = Duration::ZERO;
        let mut total_net_reduce: Option<Duration> = None;
        let mut total_sg_build = Duration::ZERO;
        let mut max_cegar_iters = 0usize;
        let mut total_cegar_preds = 0usize;
        let mut last_sym_verdict: Option<SymbolicDeadlockVerdict> = None;
        let mut collected_warnings: Vec<ApproximationWarning> = Vec::new();

        for (slice_idx, target) in targets.iter().enumerate() {
            if self.options.config.lib_audit == LibAuditMode::Auto
                && audit_start.elapsed() > Duration::from_secs(60)
            {
                warn!(
                    "{} auto budget (60s) reached after {}/{} slices",
                    pipeline_label,
                    slice_idx,
                    targets.len()
                );
                agg_stats.truncated = true;
                break;
            }

            info!(
                "Lib-audit slice {}/{} (prio={}): {}",
                slice_idx + 1,
                targets.len(),
                target.priority,
                target.reason
            );
            let slice_cir = build_audit_slice(cir, db, target);
            let Some(bundle) = self.verify_cir_with_cegar(
                callgraph,
                &slice_cir,
                db,
                db_ckpt,
                registry,
                specs,
                check_cfg,
                por_mode,
                needs_shared_mem,
                max_iters,
                false,
            ) else {
                continue;
            };

            agg_stats.places += bundle.net.places.len();
            agg_stats.transitions += bundle.net.transitions.len();
            agg_stats.states += bundle.csr_graph.state_count();
            agg_stats.edges += bundle.csr_graph.edge_count();
            agg_stats.truncated |= bundle.csr_graph.truncated;
            total_deadlock_states += bundle.csr_graph.deadlock_states.len();
            total_p_inv += bundle.check_report.stats.p_invariants_found;
            total_lp_pruned += bundle.check_report.stats.lp_pruned_targets;
            total_net_construct += bundle.net_construct_time;
            if let Some(rd) = bundle.net_reduce_time {
                *total_net_reduce.get_or_insert(Duration::ZERO) += rd;
            }
            total_sg_build += bundle.sg_build_time;
            max_cegar_iters = max_cegar_iters.max(bundle.cegar_iterations);
            total_cegar_preds += bundle.cegar_refined_predicates;
            if bundle.check_report.stats.symbolic_deadlock.is_some() {
                last_sym_verdict = bundle.check_report.stats.symbolic_deadlock.clone();
            }
            collected_warnings.extend(db.warnings().iter().cloned());

            let por = StaticPor::build(&bundle.net, &bundle.spec_trans_post);
            for finding in bundle.check_report.findings {
                let mut span_locs: Vec<(u32, u32)> = finding
                    .spans
                    .iter()
                    .filter_map(|sp| db.anchor(sp.anchor).map(|a| (a.file.0, a.start_line)))
                    .collect();
                span_locs.sort_unstable();
                span_locs.dedup();
                let dedup_key = (finding.kind.code().to_string(), span_locs);
                if seen_keys.insert(dedup_key) {
                    // Refine trace BEFORE `db.restore(db_ckpt)` on the next slice so all
                    // exec_unit / resource names resolve cleanly into `RefinedTrace`.
                    let tr = refine_finding_trace(&bundle.net, db, &bundle.csr_graph, &por, &finding);
                    agg_findings.push(finding);
                    agg_traces.push(tr);
                    agg_slice_nets.push(bundle.net.clone());
                }
            }
        }

        db.restore(db_ckpt);
        for w in collected_warnings {
            db.push_warning(w);
        }

        let agg_report = CheckReport {
            findings: agg_findings,
            p_semiflows: Vec::new(),
            stats: CheckStats {
                p_invariants_found: total_p_inv,
                lp_pruned_targets: total_lp_pruned,
                detectors_run: check_cfg
                    .modes
                    .iter()
                    .map(|m| format!("{m:?}"))
                    .collect(),
                spec_vacuous_warnings: Vec::new(),
                symbolic_deadlock: last_sym_verdict,
                elapsed: audit_start.elapsed(),
            },
        };

        self.write_summary_metrics(
            callgraph,
            db,
            agg_stats.places,
            agg_stats.transitions,
            agg_stats.states,
            agg_stats.edges,
            total_deadlock_states,
            agg_stats.truncated,
            Some(&agg_report),
            total_net_construct,
            total_net_reduce,
            total_sg_build,
            max_cegar_iters,
            total_cegar_preds,
        );

        let fallback_net = agg_slice_nets.first().cloned().unwrap_or_else(|| {
            CompiledNet::from_parts(Vec::new(), Vec::new(), Vec::new(), None, None, None)
        });
        let fallback_graph = CsrStateGraph::from_raw(
            &fallback_net,
            NetLayout::from_net(&fallback_net),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            agg_stats.truncated,
            total_sg_build,
        );
        let emit_cfg = self.emit_cfg();
        if let Err(err) = emit_all_outputs_pre_refined(
            &fallback_net,
            db,
            &fallback_graph,
            &agg_report,
            &agg_traces,
            &agg_slice_nets,
            Some(agg_stats),
            &emit_cfg,
        ) {
            error!("failed to emit lib-audit analysis reports: {err}");
        }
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
            crate_name: self.options.crate_name.clone(),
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

/// Supplement monomorphized CGU items with uninstantiated local polymorphic MIR bodies
/// discovered via `tcx.mir_keys(())` so generic library crates (e.g. `spin`, `heapless`,
/// `lock_api`, `oneshot`) do not collapse to zero analyzed functions.
fn collect_polymorphic_lib_instances<'tcx>(
    tcx: TyCtxt<'tcx>,
    mono_instances: &[Instance<'tcx>],
    expansion_policy: &CrateExpansionPolicy,
) -> Vec<Instance<'tcx>> {
    let covered: FxHashSet<DefId> = mono_instances.iter().map(|i| i.def_id()).collect();
    let mut extra = Vec::new();
    for &local_def_id in tcx.mir_keys(()) {
        let def_id = local_def_id.to_def_id();
        if covered.contains(&def_id) {
            continue;
        }
        if !matches!(
            tcx.def_kind(def_id),
            DefKind::Fn | DefKind::AssocFn | DefKind::Closure
        ) {
            continue;
        }
        if !tcx.is_mir_available(def_id) {
            continue;
        }
        if tcx.optimized_mir(def_id).source.promoted.is_some() {
            continue;
        }
        if !expansion_policy.allows_def_for_cir(tcx, def_id)
            || should_ignore_function(&format_name(def_id))
        {
            continue;
        }
        extra.push(Instance::new_raw(
            def_id,
            GenericArgs::identity_for_item(tcx, def_id),
        ));
    }
    extra
}

/// Discover `#[test]` entry functions synthesized by the Rust test harness by matching
/// local wrapper closures that invoke `test::assert_test_result` (or live under a
/// `const` typed as `TestDescAndFn`).
fn discover_test_entry_defs<'tcx>(
    tcx: TyCtxt<'tcx>,
    instances: &[Instance<'tcx>],
) -> FxHashSet<DefId> {
    let mut entries = FxHashSet::default();
    if !tcx.sess.opts.test {
        return entries;
    }
    for inst in instances {
        let def_id = inst.def_id();
        if !def_id.is_local() || !tcx.is_closure_like(def_id) {
            continue;
        }
        let parent = tcx.parent(def_id);
        let is_test_const_closure = tcx.def_kind(parent) == DefKind::Const
            && format!("{:?}", tcx.type_of(parent).instantiate_identity())
                .contains("TestDescAndFn");
        let mut calls_assert_test_result = false;
        let mut found_fn = None;
        if tcx.is_mir_available(def_id) {
            let body = tcx.instance_mir(inst.def);
            for bb in body.basic_blocks.iter() {
                if let TerminatorKind::Call { func, .. } = &bb.terminator.kind
                    && let Some((callee_did, _)) = func.const_fn_def()
                {
                    let callee_path = tcx.def_path_str(callee_did);
                    let callee_crate = tcx.crate_name(callee_did.krate);
                    if callee_crate.as_str() == "test"
                        && callee_path.ends_with("assert_test_result")
                    {
                        calls_assert_test_result = true;
                    } else if callee_did.is_local() && found_fn.is_none() {
                        found_fn = Some(callee_did);
                    }
                }
            }
        }
        if calls_assert_test_result || is_test_const_closure {
            entries.insert(found_fn.unwrap_or(def_id));
        }
    }
    entries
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
