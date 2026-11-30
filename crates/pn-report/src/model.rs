use std::path::PathBuf;

use pn_ir::{ExecUnitId, ResourceId, SourceAnchorId, TransId};
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum ReportFormat {
    Text,
    Html,
    Sarif,
    Json,
}

#[derive(Debug, Clone)]
pub struct ReportEmitConfig {
    pub output_dir: PathBuf,
    pub crate_name: String,
    pub modes_label: String,
    pub formats: Vec<ReportFormat>,
    pub emit_stdout_color: bool,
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

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RefinedStep {
    pub step_no: usize,
    pub from_state: u32,
    pub to_state: u32,
    pub trans: TransId,
    pub unit: Option<ExecUnitId>,
    pub unit_name: String,
    pub verb: String,
    pub description: String,
    pub anchor: SourceAnchorId,
    pub formatted_loc: String,
    pub context_switch: bool,
    pub is_loop_entry: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct WaitForEdge {
    pub unit: ExecUnitId,
    pub unit_name: String,
    pub waiting_on: Option<ResourceId>,
    pub resource_name: String,
    pub holder_unit: Option<ExecUnitId>,
    pub holder_name: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RefinedTrace {
    pub steps: Vec<RefinedStep>,
    pub elided_noop_count: usize,
    pub context_switches: usize,
    pub lasso_loop_start: Option<usize>,
    pub wait_for_cycle: Vec<WaitForEdge>,
    pub note: String,
}
