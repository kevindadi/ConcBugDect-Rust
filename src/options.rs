//! Command-line option parsing, target-crate selection, and output directory
//! resolution for the `pn` compiler wrapper.
//!
//! # Key Invariants
//! - Executable-only analysis: [`Options::targets_invocation`] rejects `--test`
//!   harnesses and crates without an entry function (`fn main`).
//! - `-f <FILE>` crate-name fallback: omitting `-p`/`--pn-crate` derives
//!   `crate_name` from the file stem of `-f` before defaulting to `"main"`.
//! - Workspace `--example <NAME>` isolation: when `-p`/`--pn-crate` is explicitly
//!   provided alongside `--example <NAME>`, [`Options::targets_invocation`] checks
//!   both the example binary name and the owning package (`CARGO_PKG_NAME`).
//! - Multi-target `--examples` isolation: [`Options::analysis_output_dir_for`]
//!   assigns each compiled example binary its own subdirectory under `--pn-analysis-dir`.

use std::path::PathBuf;

use clap::error::ErrorKind;

use crate::config::{AliasUnknownPolicy, CrateExpandScope, PnConfig};
use clap::{Arg, ArgGroup, Command};
use rustc_session::EarlyDiagCtxt;

const DEFAULT_ANALYSIS_DIR: &str = "./tmp";
#[derive(Debug, Clone)]
pub enum CrateNameList {
    White(Vec<String>),
    Black(Vec<String>),
}

impl Default for CrateNameList {
    fn default() -> Self {
        CrateNameList::White(Vec::new())
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub enum DetectorKind {
    All,
    Deadlock,
    AtomicityViolation,
    DataRace,
    Async,
    Starvation,
    Order,
    Soundness,
    Boundedness,
    Check,
    PointsTo,
}

fn make_options_parser() -> clap::Command {
    let analysis_help =
        "Analysis mode(s): deadlock, datarace, atomic, async, starvation, order, soundness, boundedness, check, all, or pointsto.";

    let analysis_arg = Arg::new("analysis_mode")
        .short('m')
        .long("mode")
        .help(analysis_help)
        .default_values(&["deadlock"])
        .hide_default_value(true)
        .value_delimiter(',')
        .action(clap::ArgAction::Append)
        .value_parser([
            "deadlock",
            "datarace",
            "atomic",
            "async",
            "starvation",
            "order",
            "soundness",
            "boundedness",
            "check",
            "all",
            "pointsto",
        ]);

    let parser = Command::new("pn")
        .no_binary_name(true)
        .version(env!("CARGO_PKG_VERSION"))
        .arg(analysis_arg)
        .arg(
            Arg::new("diagnostics_output")
                .long("pn-analysis-dir")
                .value_name("PATH")
                .help("Directory for Petri net analysis outputs")
                .default_value(DEFAULT_ANALYSIS_DIR),
        )
        .arg(
            Arg::new("config_file")
                .long("config")
                .value_name("FILE")
                .help("Path to configuration file (default: pn.toml)"),
        )
        .arg(
            Arg::new("target_crate")
                .short('p')
                .long("pn-crate")
                .help("Target crate for analysis (required for cargo; optional for single file; default: main)"),
        )
        .arg(
            Arg::new("input_file")
                .short('f')
                .long("file")
                .value_name("FILE")
                .help("Single .rs file to analyze (optional; not needed for cargo)"),
        )
        .group(
            ArgGroup::new("visualization")
                .args([
                    "dump_callgraph",
                    "dump_petrinet",
                    "dump_stategraph",
                    "dump_points_to",
                    "dump_mir",
                ])
                .multiple(true),
        )
        .arg(
            Arg::new("dump_callgraph")
                .long("viz-callgraph")
                .help("Generate call graph visualization")
                .action(clap::ArgAction::SetTrue),
        )
        .arg(
            Arg::new("dump_petrinet")
                .long("viz-petrinet")
                .help("Generate Petri net visualization")
                .action(clap::ArgAction::SetTrue),
        )
        .arg(
            Arg::new("dump_stategraph")
                .long("viz-stategraph")
                .help("Generate state graph visualization")
                .action(clap::ArgAction::SetTrue),
        )
        .arg(
            Arg::new("dump_points_to")
                .long("viz-pointsto")
                .help("Generate points-to relations report")
                .action(clap::ArgAction::SetTrue),
        )
        .arg(
            Arg::new("dump_mir")
                .long("viz-mir")
                .help("Generate MIR visualization (dot format)")
                .action(clap::ArgAction::SetTrue),
        )
        .arg(
            Arg::new("dump_cir")
                .long("viz-cir")
                .help("Write CIR debug dump (cir.txt)")
                .action(clap::ArgAction::SetTrue),
        )
        .arg(
            Arg::new("dump_cir_json")
                .long("dump-cir-json")
                .help("Write machine-readable CIR snapshot (cir.json + diag.json)")
                .action(clap::ArgAction::SetTrue),
        )
        .arg(
            Arg::new("dump_net_json")
                .long("dump-net-json")
                .help("Write machine-readable Petri net snapshots (net_raw.json, net_reduced.json, diag.json)")
                .action(clap::ArgAction::SetTrue),
        )
        .arg(
            Arg::new("export_unipn")
                .long("export-unipn")
                .value_name("FMT")
                .help("Export Petri net via UniPN v0.4 codecs (comma-separated or repeated: json, pnml, tina, lola)")
                .value_delimiter(',')
                .action(clap::ArgAction::Append)
                .value_parser(["json", "pnml", "tina", "lola"]),
        )
        .arg(
            Arg::new("unipn_profile")
                .long("unipn-profile")
                .value_name("PROFILE")
                .help("UniPN export profile: lpn (default, discrete Labeled Petri Net) or data (LPN + Data guards/updates)")
                .value_parser(["lpn", "data"]),
        )
        .arg(
            Arg::new("stop_after")
                .long("stop-after")
                .value_name("STAGE")
                .help("Stop analysis after specified stage: mir, callgraph, pointsto, petrinet, stategraph")
                .value_parser(["mir", "callgraph", "pointsto", "petrinet", "stategraph"]),
        )
        .arg(
            Arg::new("state_limit")
                .long("state-limit")
                .value_name("N")
                .help("Max states to explore in reachability (default: 50000, 0 = unlimited)")
                .value_parser(clap::value_parser!(usize)),
        )
        .arg(
            Arg::new("full")
                .long("full")
                .help("Translate all functions (disables entry-reachable and concurrent-roots filtering)")
                .action(clap::ArgAction::SetTrue),
        )
        .arg(
            Arg::new("crate_whitelist")
                .short('l')
                .long("crate-whitelist")
                .value_name("CRATES")
                .help("Comma-separated crate names to analyze (disables automatic workspace expansion)")
                .value_delimiter(',')
                .action(clap::ArgAction::Append),
        )
        .arg(
            Arg::new("crate_blacklist")
                .short('b')
                .long("crate-blacklist")
                .value_name("CRATES")
                .help("Comma-separated crate names to exclude from cross-crate expansion")
                .value_delimiter(',')
                .action(clap::ArgAction::Append),
        )
        .arg(
            Arg::new("expand_scope")
                .long("expand-scope")
                .value_name("SCOPE")
                .help("Cross-crate MIR expansion scope: workspace (default) or local")
                .value_parser(["local", "workspace"]),
        )
        .arg(
            Arg::new("expand_crates")
                .long("expand-crates")
                .value_name("CRATES")
                .help("Comma-separated extra crate names to expand across crate boundaries")
                .value_delimiter(',')
                .action(clap::ArgAction::Append),
        )
        .arg(
            Arg::new("no_reduce")
                .long("no-reduce")
                .help("Disable Petri net reduction before reachability")
                .action(clap::ArgAction::SetTrue),
        )
        .arg(
            Arg::new("por")
                .long("por")
                .help("Enable partial order reduction (POR) to reduce equivalent interleavings")
                .action(clap::ArgAction::SetTrue),
        )
        .arg(
            Arg::new("no_concurrent_roots")
                .long("no-concurrent-roots")
                .help("Disable translating functions that use locks/atomics/condvars/channels (and their callees)")
                .action(clap::ArgAction::SetTrue),
        )
        .arg(
            Arg::new("alias_unknown_policy")
                .long("alias-unknown-policy")
                .value_name("POLICY")
                .help("When alias analysis returns Unknown: conservative (treat as Possibly, sound) or optimistic (treat as Unlikely)")
                .value_parser(["conservative", "optimistic"]),
        )
        .arg(
            Arg::new("pta_k")
                .long("pta-k")
                .value_name("N")
                .help("Call-site sensitivity depth (k-CFA) for the pointer-analysis engine (default: 1, 0 = context-insensitive)")
                .value_parser(clap::value_parser!(usize)),
        )
        .arg(
            Arg::new("spec")
                .long("spec")
                .value_name("FORMULA")
                .help("Temporal specification formula (INV:/CTL:/LTL:/FAIR(...) => ...) to verify")
                .action(clap::ArgAction::Append),
        )
        .arg(
            Arg::new("format")
                .long("format")
                .value_name("FMT")
                .help("Output formats (text, html, sarif, json)")
                .value_delimiter(',')
                .action(clap::ArgAction::Append)
                .value_parser(["text", "html", "sarif", "json"]),
        )
        .arg(
            Arg::new("threads")
                .long("threads")
                .value_name("N")
                .help("Parallel exploration threads (default: 1)")
                .value_parser(clap::value_parser!(usize)),
        )
        .arg(
            Arg::new("no_state_eq_prune")
                .long("no-state-eq-prune")
                .help("Disable LP state-equation reachability pruning")
                .action(clap::ArgAction::SetTrue),
        )
        .arg(
            Arg::new("timer_order")
                .long("timer-order")
                .help("Enable explicit timer-epoch deadline ordering for tokio::time::sleep and interval")
                .action(clap::ArgAction::SetTrue),
        )
        .arg(
            Arg::new("cegar_iters")
                .long("cegar-iters")
                .value_name("N")
                .help("Maximum CEGAR lazy predicate refinement iterations (default: 4)")
                .value_parser(clap::value_parser!(usize)),
        )
        .arg(
            Arg::new("no_cegar")
                .long("no-cegar")
                .help("Disable counterexample-guided lazy predicate refinement (CEGAR)")
                .action(clap::ArgAction::SetTrue),
        )
        .arg(
            Arg::new("no_summaries")
                .long("no-summaries")
                .help("Disable modular Pure/InlineLeaf function summaries")
                .action(clap::ArgAction::SetTrue),
        )
        .arg(
            Arg::new("symbolic_check")
                .long("symbolic-check")
                .help("Run structural Siphon/Trap deadlock verification alongside state exploration")
                .action(clap::ArgAction::SetTrue),
        )
        .arg(
            Arg::new("examples")
                .long("examples")
                .help("Analyze all example binary targets (`cargo build --examples`)")
                .action(clap::ArgAction::SetTrue),
        )
        .arg(
            Arg::new("example")
                .long("example")
                .value_name("NAME")
                .help("Analyze a specific example binary target (`cargo build --example <NAME>`)"),
        );
    parser
}
/// Which Cargo compilation target kinds a `pn` invocation should analyze.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub enum TargetKindFilter {
    #[default]
    Default,
    Examples,
    Example(String),
}

#[derive(Debug, Clone)]
pub struct Options {
    pub detector_kind: DetectorKind,
    pub modes: Vec<DetectorKind>,
    pub cli_specs: Vec<String>,
    pub report_formats: Vec<String>,
    pub output: Option<PathBuf>,
    pub crate_name: String,
    /// `true` when `-p` / `--pn-crate` was explicitly supplied on the CLI.
    pub crate_name_explicit: bool,
    /// Single-file analysis path (`-f`), used for CIR / filtering when set.
    pub input_file: Option<PathBuf>,
    pub target_kind: TargetKindFilter,
    pub crate_filter: CrateNameList,
    pub dump_options: DumpOptions,
    pub stop_after: StopAfter,
    pub config: PnConfig,
}

impl Default for Options {
    fn default() -> Self {
        Options {
            detector_kind: DetectorKind::Deadlock,
            modes: vec![DetectorKind::Deadlock],
            cli_specs: Vec::new(),
            report_formats: vec!["text".to_string(), "html".to_string(), "sarif".to_string()],
            output: Option::default(),
            crate_name: String::new(),
            crate_name_explicit: false,
            input_file: None,
            target_kind: TargetKindFilter::default(),
            crate_filter: CrateNameList::default(),
            dump_options: DumpOptions::default(),
            stop_after: StopAfter::None,
            config: PnConfig::default(),
        }
    }
}

#[derive(Debug, Clone)]
pub struct DumpOptions {
    pub dump_call_graph: bool,
    pub dump_petri_net: bool,
    pub dump_state_graph: bool,
    pub dump_points_to: bool,
    pub dump_mir: bool,
    /// Emit `cir.txt` (concurrency IR debug dump) alongside analysis outputs.
    pub dump_cir: bool,
    /// Emit `cir.json` + `diag.json` machine-readable CIR snapshots.
    pub dump_cir_json: bool,
    /// Emit `net_raw.json`, `net_reduced.json`, and `diag.json` machine-readable Petri-net snapshots.
    pub dump_net_json: bool,
    /// Export the compiled Petri net via UniPN v0.4 codecs (`json`, `pnml`, `tina`, `lola`).
    pub export_unipn: Vec<pn_backend::unipn_bridge::UnipnExportFormat>,
    /// Target UniPN profile (`Lpn` by default, or `Data`).
    pub unipn_profile: pn_backend::unipn_bridge::UnipnProfileMode,
}

/// Pipeline stop point for debugging.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StopAfter {
    None,
    AfterMir,        // Stop after MIR dump
    AfterCallGraph,  // Stop after call graph construction
    AfterPointsTo,   // Stop after pointer analysis
    AfterPetriNet,   // Stop after Petri net construction
    AfterStateGraph, // Stop after state graph construction
}

impl Default for DumpOptions {
    fn default() -> Self {
        DumpOptions {
            dump_call_graph: false,
            dump_petri_net: false,
            dump_state_graph: false,
            dump_points_to: false,
            dump_mir: false,
            dump_cir: false,
            dump_cir_json: false,
            dump_net_json: false,
            export_unipn: Vec::new(),
            unipn_profile: pn_backend::unipn_bridge::UnipnProfileMode::Lpn,
        }
    }
}

impl Options {
    pub fn parse_from_str(&mut self, s: &str, handler: &EarlyDiagCtxt) -> Vec<String> {
        let args = shellwords::split(s).unwrap_or_else(|e| {
            handler.early_fatal(format!("Cannot parse argument string: {e:?}"))
        });

        self.parse_from_args(&args)
    }

    pub fn parse_from_args(&mut self, args: &[String]) -> Vec<String> {
        let (pn_args, rustc_args) = match args.iter().position(|s| s == "--") {
            Some(pos) => (&args[..pos], &args[pos + 1..]),
            None => (args, &[][..]),
        };

        let matches = make_options_parser()
            .try_get_matches_from(pn_args.iter())
            .unwrap_or_else(|e| match e.kind() {
                ErrorKind::DisplayHelp | ErrorKind::DisplayVersion => {
                    e.exit();
                }
                // Unknown arguments are rustc flags — keep recognized PN flags and their values.
                ErrorKind::UnknownArgument => {
                    log::debug!("Unknown PN arg (skipping, likely rustc arg): {}", e);
                    let parser = make_options_parser();
                    let kept = strip_unknown_flags(&parser, pn_args);
                    parser.get_matches_from(kept)
                }
                _ => {
                    log::debug!("{e}");
                    e.exit();
                }
            });

        let parsed_modes: Vec<DetectorKind> = matches
            .get_many::<String>("analysis_mode")
            .map(|vals| {
                vals.map(|v| match v.as_str() {
                    "deadlock" => DetectorKind::Deadlock,
                    "atomic" => DetectorKind::AtomicityViolation,
                    "all" => DetectorKind::All,
                    "datarace" => DetectorKind::DataRace,
                    "async" => DetectorKind::Async,
                    "starvation" => DetectorKind::Starvation,
                    "order" => DetectorKind::Order,
                    "soundness" => DetectorKind::Soundness,
                    "boundedness" => DetectorKind::Boundedness,
                    "check" => DetectorKind::Check,
                    "pointsto" => DetectorKind::PointsTo,
                    _ => DetectorKind::Deadlock,
                })
                .collect()
            })
            .unwrap_or_else(|| vec![DetectorKind::Deadlock]);
        self.modes = parsed_modes.clone();
        self.detector_kind = if parsed_modes.len() == 1 {
            parsed_modes[0].clone()
        } else if parsed_modes.contains(&DetectorKind::All) {
            DetectorKind::All
        } else {
            parsed_modes
                .first()
                .cloned()
                .unwrap_or(DetectorKind::Deadlock)
        };

        if let Some(specs) = matches.get_many::<String>("spec") {
            self.cli_specs = specs.cloned().collect();
        }
        if let Some(fmts) = matches.get_many::<String>("format") {
            self.report_formats = fmts.cloned().collect();
        }

        self.input_file = matches.get_one::<String>("input_file").map(PathBuf::from);
        let explicit_crate = matches.get_one::<String>("target_crate").cloned();
        self.crate_name_explicit = explicit_crate.is_some();
        self.crate_name = explicit_crate
            .or_else(|| {
                matches.get_one::<String>("input_file").map(|f| {
                    std::path::Path::new(f)
                        .file_stem()
                        .and_then(|s| s.to_str())
                        .unwrap_or("main")
                        .to_string()
                })
            })
            .unwrap_or_else(|| "main".to_string());
        self.output = matches
            .get_one::<String>("diagnostics_output")
            .cloned()
            .map(PathBuf::from);

        let export_unipn: Vec<pn_backend::unipn_bridge::UnipnExportFormat> = matches
            .get_many::<String>("export_unipn")
            .map(|vals| {
                vals.filter_map(|v| v.parse::<pn_backend::unipn_bridge::UnipnExportFormat>().ok())
                    .collect()
            })
            .unwrap_or_default();
        let unipn_profile = matches
            .get_one::<String>("unipn_profile")
            .and_then(|v| v.parse::<pn_backend::unipn_bridge::UnipnProfileMode>().ok())
            .unwrap_or(pn_backend::unipn_bridge::UnipnProfileMode::Lpn);

        self.dump_options = DumpOptions {
            dump_call_graph: matches.get_flag("dump_callgraph"),
            dump_petri_net: matches.get_flag("dump_petrinet"),
            dump_state_graph: matches.get_flag("dump_stategraph"),
            dump_points_to: matches.get_flag("dump_points_to"),
            dump_mir: matches.get_flag("dump_mir"),
            dump_cir: matches.get_flag("dump_cir"),
            dump_cir_json: matches.get_flag("dump_cir_json"),
            dump_net_json: matches.get_flag("dump_net_json"),
            export_unipn,
            unipn_profile,
        };

        self.stop_after = match matches.get_one::<String>("stop_after") {
            Some(stage) => match stage.as_str() {
                "mir" => StopAfter::AfterMir,
                "callgraph" => StopAfter::AfterCallGraph,
                "pointsto" => StopAfter::AfterPointsTo,
                "petrinet" => StopAfter::AfterPetriNet,
                "stategraph" => StopAfter::AfterStateGraph,
                _ => StopAfter::None,
            },
            None => StopAfter::None,
        };

        let config_path = matches
            .get_one::<String>("config_file")
            .map(PathBuf::from)
            .unwrap_or_else(|| PathBuf::from("pn.toml"));

        match PnConfig::load_from_file(&config_path) {
            Ok(cfg) => self.config = cfg,
            Err(e) => {
                log::warn!("Failed to load config from {:?}: {}", config_path, e);
            }
        }

        if let Some(&n) = matches.get_one::<usize>("state_limit") {
            self.config.state_limit = if n == 0 { None } else { Some(n) };
        }
        if matches.get_flag("full") {
            self.config.entry_reachable = false;
        }
        if let Some(crates) = matches.get_many::<String>("crate_whitelist") {
            self.crate_filter = CrateNameList::White(crates.cloned().collect());
        } else if let Some(crates) = matches.get_many::<String>("crate_blacklist") {
            self.crate_filter = CrateNameList::Black(crates.cloned().collect());
        }
        if let Some(scope) = matches.get_one::<String>("expand_scope") {
            self.config.expand_scope = match scope.as_str() {
                "local" => CrateExpandScope::Local,
                _ => CrateExpandScope::Workspace,
            };
        }
        if let Some(crates) = matches.get_many::<String>("expand_crates") {
            self.config.expand_crates.extend(crates.cloned());
        }
        if matches.get_flag("no_reduce") {
            self.config.reduce_net = false;
        }
        if matches.get_flag("por") {
            self.config.por_enabled = true;
        }
        if matches.get_flag("no_concurrent_roots") {
            self.config.translate_concurrent_roots = false;
        }
        if let Some(policy) = matches.get_one::<String>("alias_unknown_policy") {
            self.config.alias_unknown_policy = match policy.as_str() {
                "optimistic" => AliasUnknownPolicy::Optimistic,
                _ => AliasUnknownPolicy::Conservative,
            };
        }
        if let Some(&k) = matches.get_one::<usize>("pta_k") {
            self.config.pta_k = k;
        }
        if let Some(&t) = matches.get_one::<usize>("threads") {
            self.config.threads = t.max(1);
        }
        if matches.get_flag("no_state_eq_prune") {
            self.config.state_eq_prune = false;
        }
        if matches.get_flag("timer_order") {
            self.config.timer_ordering = true;
        }
        if matches.get_flag("no_cegar") {
            self.config.cegar_max_iters = 0;
        } else if let Some(&iters) = matches.get_one::<usize>("cegar_iters") {
            self.config.cegar_max_iters = iters;
        }
        if matches.get_flag("no_summaries") {
            self.config.enable_modular_summaries = false;
        }
        if matches.get_flag("symbolic_check") {
            self.config.enable_symbolic_check = true;
        }
        if let Some(name) = matches.get_one::<String>("example") {
            self.target_kind = TargetKindFilter::Example(name.clone());
        } else if matches.get_flag("examples") {
            self.target_kind = TargetKindFilter::Examples;
        }

        rustc_args.to_vec()
    }

    pub fn targets_current_crate(&self, current_crate_name: &str) -> bool {
        fn normalize(name: &str) -> String {
            name.replace('-', "_")
        }

        normalize(&self.crate_name) == normalize(current_crate_name)
    }

    /// Decide whether the current `rustc` invocation matches the requested executable crate
    /// and target kind. Test harnesses (`--test`) and non-entry library crates are never targeted.
    pub fn targets_invocation(
        &self,
        current_crate_name: &str,
        pkg_name: Option<&str>,
        is_test_crate: bool,
        has_entry_fn: bool,
    ) -> bool {
        fn normalize(name: &str) -> String {
            name.replace('-', "_")
        }

        if is_test_crate || !has_entry_fn {
            return false;
        }

        let pkg_matches = self.targets_current_crate(current_crate_name)
            || pkg_name.is_some_and(|p| self.targets_current_crate(p));

        match &self.target_kind {
            TargetKindFilter::Default => self.targets_current_crate(current_crate_name),
            TargetKindFilter::Examples => pkg_matches,
            TargetKindFilter::Example(name) => {
                if normalize(name) != normalize(current_crate_name) {
                    return false;
                }
                if self.crate_name_explicit {
                    pkg_matches
                } else {
                    true
                }
            }
        }
    }

    pub fn analysis_output_dir(&self) -> PathBuf {
        let base = self
            .output
            .clone()
            .unwrap_or_else(|| PathBuf::from(DEFAULT_ANALYSIS_DIR));
        base.join(&self.crate_name)
    }

    /// Resolve output directory for a specific compiled crate name so multi-target
    /// `--examples` runs write isolated report folders without overwriting each other.
    pub fn analysis_output_dir_for(&self, current_crate_name: &str) -> PathBuf {
        if self.targets_current_crate(current_crate_name) {
            self.analysis_output_dir()
        } else {
            let base = self
                .output
                .clone()
                .unwrap_or_else(|| PathBuf::from(DEFAULT_ANALYSIS_DIR));
            base.join(current_crate_name)
        }
    }
}

/// Filter `args` down to flags recognized by `cmd` (and their associated values)
/// so unknown rustc flags do not strip valid PN flags during fallback parsing.
fn strip_unknown_flags(cmd: &clap::Command, args: &[String]) -> Vec<String> {
    let mut kept = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let tok = &args[i];
        if let Some(rest) = tok.strip_prefix("--") {
            let (name, has_inline_val) = match rest.split_once('=') {
                Some((n, _)) => (n, true),
                None => (rest, false),
            };
            if let Some(arg) = cmd.get_arguments().find(|a| a.get_long() == Some(name)) {
                kept.push(tok.clone());
                let takes_val = matches!(
                    arg.get_action(),
                    clap::ArgAction::Set | clap::ArgAction::Append
                );
                if takes_val && !has_inline_val && i + 1 < args.len() {
                    i += 1;
                    kept.push(args[i].clone());
                }
            }
        } else if let Some(rest) = tok.strip_prefix('-')
            && let Some(ch) = rest.chars().next()
            && let Some(arg) = cmd.get_arguments().find(|a| a.get_short() == Some(ch))
        {
            kept.push(tok.clone());
            let takes_val = matches!(
                arg.get_action(),
                clap::ArgAction::Set | clap::ArgAction::Append
            );
            if takes_val && rest.len() == ch.len_utf8() && i + 1 < args.len() {
                i += 1;
                kept.push(args[i].clone());
            }
        }
        i += 1;
    }
    kept
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unknown_flag_preserves_known_pn_flags() {
        let mut options = Options::default();
        options.parse_from_args(&[
            "-m".to_string(),
            "all".to_string(),
            "--unknown-rustc-flag".to_string(),
            "--por".to_string(),
        ]);

        assert_eq!(options.detector_kind, DetectorKind::All);
        assert!(options.config.por_enabled);
    }

    #[test]
    fn parses_timer_order_flag() {
        let mut options = Options::default();
        assert!(!options.config.timer_ordering);
        options.parse_from_args(&["--timer-order".to_string()]);
        assert!(options.config.timer_ordering);
    }

    #[test]
    fn matches_only_the_target_crate() {
        let options = Options {
            crate_name: "dr_1".to_string(),
            ..Options::default()
        };

        assert!(options.targets_current_crate("dr_1"));
        assert!(!options.targets_current_crate("hashbrown"));
    }

    #[test]
    fn normalizes_hyphenated_cargo_package_names() {
        let options = Options {
            crate_name: "my-crate".to_string(),
            ..Options::default()
        };

        assert!(options.targets_current_crate("my_crate"));
    }

    #[test]
    fn analysis_output_dir_uses_target_crate_name() {
        let options = Options {
            crate_name: "dr_1".to_string(),
            output: Some(PathBuf::from("./tmp/pn-tests")),
            ..Options::default()
        };

        assert_eq!(
            options.analysis_output_dir(),
            PathBuf::from("./tmp/pn-tests/dr_1")
        );
    }

    #[test]
    fn parses_cross_crate_expansion_flags() {
        let mut opts = Options::default();
        assert_eq!(opts.config.expand_scope, CrateExpandScope::Workspace);
        opts.parse_from_args(&[
            "--expand-scope".to_string(),
            "local".to_string(),
            "--expand-crates".to_string(),
            "foo,bar-baz".to_string(),
            "-l".to_string(),
            "dep_a".to_string(),
        ]);
        assert_eq!(opts.config.expand_scope, CrateExpandScope::Local);
        assert_eq!(
            opts.config.expand_crates,
            vec!["foo".to_string(), "bar-baz".to_string()]
        );
        match opts.crate_filter {
            CrateNameList::White(v) => assert_eq!(v, vec!["dep_a".to_string()]),
            CrateNameList::Black(_) => panic!("expected whitelist"),
        }

        let mut opts_black = Options::default();
        opts_black.parse_from_args(&["-b".to_string(), "dep_b".to_string()]);
        match opts_black.crate_filter {
            CrateNameList::Black(v) => assert_eq!(v, vec!["dep_b".to_string()]),
            CrateNameList::White(_) => panic!("expected blacklist"),
        }
    }

    #[test]
    fn parses_target_kind_flags_and_requires_entry_fn() {
        let mut opts = Options::default();
        assert_eq!(opts.target_kind, TargetKindFilter::Default);
        opts.parse_from_args(&[
            "-p".to_string(),
            "my-bin".to_string(),
            "--pn-analysis-dir".to_string(),
            "./tmp/out".to_string(),
        ]);
        assert!(opts.targets_invocation("my_bin", Some("my-bin"), false, true));
        assert!(!opts.targets_invocation("my_bin", Some("my-bin"), false, false));
        assert!(!opts.targets_invocation("my_bin", Some("my-bin"), true, true));
        assert_eq!(
            opts.analysis_output_dir_for("my_bin"),
            PathBuf::from("./tmp/out/my-bin")
        );

        let mut opts_ex = Options::default();
        opts_ex.parse_from_args(&[
            "-p".to_string(),
            "my-pkg".to_string(),
            "--example".to_string(),
            "demo-deadlock".to_string(),
        ]);
        assert_eq!(
            opts_ex.target_kind,
            TargetKindFilter::Example("demo-deadlock".to_string())
        );
        assert!(opts_ex.targets_invocation("demo_deadlock", Some("my-pkg"), false, true));
        assert!(
            !opts_ex.targets_invocation("demo_deadlock", Some("other-pkg"), false, true),
            "explicit -p package filter must isolate same-named examples across workspace crates"
        );
        assert!(!opts_ex.targets_invocation("other_ex", Some("my-pkg"), false, true));
        assert!(!opts_ex.targets_invocation("demo_deadlock", Some("my-pkg"), true, true));
        assert!(!opts_ex.targets_invocation("demo_deadlock", Some("my-pkg"), false, false));

        // When -p is omitted, `--example` still matches the example crate by name.
        let mut opts_ex_no_pkg = Options::default();
        opts_ex_no_pkg.parse_from_args(&[
            "--example".to_string(),
            "demo-deadlock".to_string(),
        ]);
        assert!(!opts_ex_no_pkg.crate_name_explicit);
        assert!(opts_ex_no_pkg.targets_invocation("demo_deadlock", Some("any-pkg"), false, true));

        let mut opts_exs = Options::default();
        opts_exs.parse_from_args(&[
            "-p".to_string(),
            "my-pkg".to_string(),
            "--examples".to_string(),
        ]);
        assert_eq!(opts_exs.target_kind, TargetKindFilter::Examples);
        assert!(opts_exs.targets_invocation("demo_deadlock", Some("my-pkg"), false, true));
        assert!(!opts_exs.targets_invocation("my_pkg", Some("my-pkg"), false, false));
    }

    #[test]
    fn single_file_flag_derives_crate_name_when_target_crate_omitted() {
        let mut opts = Options::default();
        opts.parse_from_args(&["-f".to_string(), "examples/my_prog.rs".to_string()]);
        assert!(!opts.crate_name_explicit);
        assert_eq!(opts.crate_name, "my_prog");

        // Explicit `-p` overrides the `-f` file-stem fallback.
        let mut opts_explicit = Options::default();
        opts_explicit.parse_from_args(&[
            "-p".to_string(),
            "custom_name".to_string(),
            "-f".to_string(),
            "examples/my_prog.rs".to_string(),
        ]);
        assert!(opts_explicit.crate_name_explicit);
        assert_eq!(opts_explicit.crate_name, "custom_name");

        // Omitting both `-p` and `-f` defaults cleanly to `"main"`.
        let mut opts_default = Options::default();
        opts_default.parse_from_args(&[]);
        assert!(!opts_default.crate_name_explicit);
        assert_eq!(opts_default.crate_name, "main");
    }

    #[test]
    fn parses_unipn_export_flags() {
        let mut opts = Options::default();
        assert!(opts.dump_options.export_unipn.is_empty());
        assert_eq!(
            opts.dump_options.unipn_profile,
            pn_backend::unipn_bridge::UnipnProfileMode::Lpn
        );

        opts.parse_from_args(&[
            "--export-unipn".to_string(),
            "json,pnml,lola".to_string(),
            "--unipn-profile".to_string(),
            "data".to_string(),
        ]);
        assert_eq!(
            opts.dump_options.export_unipn,
            vec![
                pn_backend::unipn_bridge::UnipnExportFormat::Json,
                pn_backend::unipn_bridge::UnipnExportFormat::Pnml,
                pn_backend::unipn_bridge::UnipnExportFormat::Lola,
            ]
        );
        assert_eq!(
            opts.dump_options.unipn_profile,
            pn_backend::unipn_bridge::UnipnProfileMode::Data
        );
    }
}
