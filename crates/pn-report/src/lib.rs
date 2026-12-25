pub mod html;
pub mod model;
pub mod refiner;
pub mod sarif;
pub mod slice_dot;
pub mod terminal;

use std::fs;
use std::io;

use pn_check::CheckReport;
use pn_engine::{CsrStateGraph, StaticPor};
use pn_ir::{CompiledNet, DiagnosticDb};

pub use html::{SliceAggregateStats, render_html_report, render_html_report_with_slices};
pub use model::{RefinedStep, RefinedTrace, ReportEmitConfig, ReportFormat, WaitForEdge};
pub use refiner::refine_finding_trace;

/// Refines all counterexample traces and emits all configured report artifacts
/// (`*_report.txt`, ANSI stdout, `incident_<k>_slice.dot`, `report.html`, `report.sarif`, `report.json`).
pub fn emit_all_outputs(
    net: &CompiledNet,
    db: &DiagnosticDb,
    graph: &CsrStateGraph,
    por: &StaticPor,
    report: &CheckReport,
    cfg: &ReportEmitConfig,
) -> io::Result<()> {
    let refined_traces: Vec<Option<RefinedTrace>> = report
        .findings
        .iter()
        .map(|f| refine_finding_trace(net, db, graph, por, f))
        .collect();
    emit_all_outputs_pre_refined(
        net,
        db,
        graph,
        report,
        &refined_traces,
        &[],
        None,
        cfg,
    )
}

/// Emit all configured report formats using pre-refined traces and optional per-finding
/// slice Petri nets (used by Two-Stage Library Audit where each finding comes from a distinct slice).
pub fn emit_all_outputs_pre_refined(
    net: &CompiledNet,
    db: &DiagnosticDb,
    graph: &CsrStateGraph,
    report: &CheckReport,
    refined_traces: &[Option<RefinedTrace>],
    slice_nets: &[CompiledNet],
    override_stats: Option<SliceAggregateStats>,
    cfg: &ReportEmitConfig,
) -> io::Result<()> {
    fs::create_dir_all(&cfg.output_dir)?;

    if cfg.formats.contains(&ReportFormat::Text) {
        // Legacy-compatible mode-specific plain text files + unified report.txt
        let modes_lower = cfg.modes_label.to_ascii_lowercase();
        let emit_pair = |file: &str, cat: Option<&str>, mode_hdr: &str| -> io::Result<()> {
            let txt = terminal::render_report_document(
                net,
                db,
                report,
                refined_traces,
                cfg,
                cat,
                mode_hdr,
                false,
            );
            fs::write(cfg.output_dir.join(file), txt)
        };

        emit_pair("report.txt", None, &cfg.modes_label)?;
        if modes_lower.contains("deadlock") || modes_lower.contains("all") {
            emit_pair("deadlock_report.txt", Some("deadlock"), "Deadlock")?;
        }
        if modes_lower.contains("datarace") || modes_lower.contains("all") {
            emit_pair("datarace_report.txt", Some("datarace"), "DataRace")?;
        }
        if modes_lower.contains("atomic") || modes_lower.contains("all") {
            emit_pair("atomicity_report.txt", Some("atomic"), "AtomicityViolation")?;
        }
        if modes_lower.contains("async") || modes_lower.contains("all") {
            emit_pair("async_report.txt", Some("async"), "AsyncHazard")?;
        }
        if modes_lower.contains("starvation") || modes_lower.contains("all") {
            emit_pair("starvation_report.txt", Some("liveness"), "Starvation")?;
        }
        if modes_lower.contains("order") || modes_lower.contains("all") {
            emit_pair("order_report.txt", Some("order"), "OrderViolation")?;
        }
        if modes_lower.contains("check") {
            emit_pair("spec_report.txt", Some("spec"), "CustomSpec")?;
        }

        if cfg.emit_stdout_color {
            let colored = terminal::render_report_document(
                net,
                db,
                report,
                refined_traces,
                cfg,
                None,
                &cfg.modes_label,
                true,
            );
            terminal::print_to_stdout(&colored, true);
        }
    }

    if cfg.emit_slice_dots {
        for (idx, f) in report.findings.iter().enumerate() {
            let finding_net = slice_nets.get(idx).unwrap_or(net);
            let dot_path = cfg.output_dir.join(format!("incident_{}_slice.dot", idx + 1));
            slice_dot::write_counterexample_slice_dot(
                finding_net,
                db,
                f,
                refined_traces.get(idx).and_then(|o| o.as_ref()),
                &dot_path,
            )?;
        }
    }

    if cfg.formats.contains(&ReportFormat::Html) {
        html::write_default_html_with_slices(
            net,
            db,
            graph,
            report,
            refined_traces,
            slice_nets,
            override_stats,
            cfg,
        )?;
    }

    if cfg.formats.contains(&ReportFormat::Sarif) {
        sarif::write_sarif_file(
            db,
            report,
            refined_traces,
            cfg,
            &cfg.output_dir.join("report.sarif"),
        )?;
    }

    if cfg.formats.contains(&ReportFormat::Json) {
        let formal_findings_count = report
            .findings
            .iter()
            .filter(|f| f.kind.verification_basis().is_formal())
            .count();
        let static_lint_findings_count = report
            .findings
            .len()
            .saturating_sub(formal_findings_count);
        let finding_verification_bases: Vec<&'static str> = report
            .findings
            .iter()
            .map(|f| f.kind.verification_basis().as_str())
            .collect();
        let json_payload = serde_json::json!({
            "crate_name": cfg.crate_name,
            "modes": cfg.modes_label,
            "bug_count": report.findings.len(),
            "formal_findings_count": formal_findings_count,
            "static_lint_findings_count": static_lint_findings_count,
            "finding_verification_bases": finding_verification_bases,
            "findings": report.findings,
            "refined_traces": refined_traces,
        });
        let pretty = serde_json::to_string_pretty(&json_payload).map_err(io::Error::other)?;
        fs::write(cfg.output_dir.join("report.json"), pretty)?;
    }

    Ok(())
}
