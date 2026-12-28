//! Shared data structures for report configuration and refined counterexample traces.
//!
//! This module defines the compiler-independent reporting model consumed across all
//! output backends ([`crate::report::terminal`], [`crate::report::html`], [`crate::report::sarif`],
//! [`crate::report::slice_dot`], and JSON serialization):
//! - [`ReportFormat`] and [`ReportEmitConfig`] configure output destinations and enabled
//!   artifact formats.
//! - [`RefinedStep`], [`WaitForEdge`], and [`RefinedTrace`] represent a Foata-refined
//!   counterexample trace enriched with execution-unit labels, human-readable action
//!   descriptions, source locations, context-switch markers, and wait-for dependencies.

use std::path::PathBuf;

use crate::ir::{ExecUnitId, ResourceId, SourceAnchorId, TransId};
use serde::{Deserialize, Serialize};

/// Supported output artifact formats for [`crate::report::emit_all_outputs`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum ReportFormat {
    /// Plain-text report files (`report.txt` and per-mode `*_report.txt`) plus optional ANSI stdout.
    Text,
    /// Self-contained offline single-file interactive HTML report (`report.html`).
    Html,
    /// Static Analysis Results Interchange Format 2.1.0 (`report.sarif`).
    Sarif,
    /// Structured JSON report with raw findings and refined traces (`report.json`).
    Json,
}

/// Configuration controlling report artifact generation in [`crate::report::emit_all_outputs`].
#[derive(Debug, Clone)]
pub struct ReportEmitConfig {
    /// Directory into which report files and optional DOT slices are written.
    pub output_dir: PathBuf,
    /// Analyzed crate display name shown in report headers.
    pub crate_name: String,
    /// Comma-separated list of detector modes requested for the run (e.g., `"Deadlock"`, `"All"`).
    pub modes_label: String,
    /// Set of output formats to generate.
    pub formats: Vec<ReportFormat>,
    /// Whether to print the ANSI-colored unified report to stdout when [`ReportFormat::Text`] is enabled.
    pub emit_stdout_color: bool,
    /// Whether to write per-incident Graphviz DOT slices (`incident_<k>_slice.dot`).
    pub emit_slice_dots: bool,
}

impl Default for ReportEmitConfig {
    fn default() -> Self {
        Self {
            output_dir: PathBuf::from("pn_analysis"),
            crate_name: "crate".to_string(),
            modes_label: "deadlock".to_string(),
            formats: vec![ReportFormat::Text, ReportFormat::Html, ReportFormat::Sarif],
            emit_stdout_color: true,
            emit_slice_dots: true,
        }
    }
}

/// Single step in a refined counterexample execution timeline.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RefinedStep {
    /// 1-based display step index in the refined trace.
    pub step_no: usize,
    /// Source state ID in the explored [`crate::engine::CsrStateGraph`].
    pub from_state: u32,
    /// Destination state ID in the explored [`crate::engine::CsrStateGraph`].
    pub to_state: u32,
    /// Petri-net transition fired at this step.
    pub trans: TransId,
    /// Execution unit responsible for this step, if attributed to a specific thread/task.
    pub unit: Option<ExecUnitId>,
    /// Formatted execution-unit label (e.g., `"T0 (main)"` or `"System"`).
    pub unit_name: String,
    /// Short semantic action verb (e.g., `"lock"`, `"send"`, `"await_suspend"`).
    pub verb: String,
    /// Human-readable description of the semantic action.
    pub description: String,
    /// Source-location anchor associated with the transition.
    pub anchor: SourceAnchorId,
    /// Formatted `file:line:col` location string (falling back to the transition name).
    pub formatted_loc: String,
    /// `true` when `unit` differs from the immediately preceding attributed step's unit.
    pub context_switch: bool,
    /// `true` on the first step of a lasso counterexample's repeating cycle suffix.
    pub is_loop_entry: bool,
}

/// Directed wait-for edge derived from a blocked execution unit snapshot.
///
/// For shared resources held concurrently by multiple execution units (such as `RwLock`
/// read guards or multi-permit `Semaphore`s), one edge is emitted per distinct holder.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct WaitForEdge {
    /// Blocked execution unit waiting for a resource or control condition.
    pub unit: ExecUnitId,
    /// Formatted label for `unit`.
    pub unit_name: String,
    /// Resource the unit is waiting on, or `None` for non-resource control blocking.
    pub waiting_on: Option<ResourceId>,
    /// Display name of the waited resource (or `"control"` when `waiting_on` is `None`).
    pub resource_name: String,
    /// Execution unit currently holding `waiting_on`, if known.
    pub holder_unit: Option<ExecUnitId>,
    /// Formatted label for `holder_unit`, if known.
    pub holder_name: Option<String>,
}

/// Counterexample trace after Foata commutation, invisible-step elision, and wait-for derivation.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RefinedTrace {
    /// Retained steps in execution order.
    pub steps: Vec<RefinedStep>,
    /// Number of non-visible `NoopControl` steps elided from the raw witness trace.
    pub elided_noop_count: usize,
    /// Total execution-unit context switches across `steps`.
    pub context_switches: usize,
    /// 0-based index into `steps` where a lasso cycle begins, if the witness is a lasso.
    pub lasso_loop_start: Option<usize>,
    /// Wait-for dependency edges extracted from the finding's blocked units.
    pub wait_for_cycle: Vec<WaitForEdge>,
    /// Diagnostic note carried from the model checker's raw witness trace.
    pub note: String,
}
