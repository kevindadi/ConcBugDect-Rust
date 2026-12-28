//! Multi-format diagnostic reporting and counterexample trace refinement backend (`pn-report`).
//!
//! # Pipeline & Artifacts
//! Given a verified [`crate::ir::CompiledNet`], [`crate::ir::DiagnosticDb`], [`crate::engine::CsrStateGraph`],
//! [`crate::engine::StaticPor`], and [`crate::check::CheckReport`], [`emit_all_outputs`]:
//! 1. Refines every counterexample witness via [`refine_finding_trace`] (Foata independent
//!    commutation, visibility-aware `NoopControl` elision, and multi-holder Wait-For graph
//!    derivation).
//! 2. Emits unified and mode-specific plain-text reports (`report.txt`, `deadlock_report.txt`,
//!    `datarace_report.txt`, `atomicity_report.txt`, `async_report.txt`, `starvation_report.txt`,
//!    `order_report.txt`, `soundness_report.txt`, `boundedness_report.txt`, `spec_report.txt`)
//!    plus optional ANSI stdout via [`terminal`].
//! 3. Writes per-incident Graphviz counterexample Petri-net slices (`incident_<k>_slice.dot`)
//!    via [`slice_dot`].
//! 4. Renders a 100% offline self-contained interactive HTML report (`report.html`) via [`html`].
//! 5. Emits SARIF 2.1.0 (`report.sarif`) via [`sarif`] and structured JSON (`report.json`).

pub mod html;
pub mod model;
pub mod refiner;
pub mod sarif;
pub mod slice_dot;
pub mod terminal;

use std::fs;
use std::io;

use crate::check::{CheckReport, FindingKind};
use crate::engine::{CsrStateGraph, StaticPor};
use crate::ir::{CompiledNet, DiagnosticDb};

pub use html::render_html_report;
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
    fs::create_dir_all(&cfg.output_dir)?;

    if cfg.formats.contains(&ReportFormat::Text) {
        // Legacy-compatible mode-specific plain text files + unified report.txt.
        // Tokenize `modes_label` cleanly so mode matching never suffers substring collisions.
        let modes_lower = cfg.modes_label.to_ascii_lowercase();
        let mode_tokens: Vec<&str> = modes_lower
            .split(|c: char| !c.is_ascii_alphanumeric())
            .filter(|tok| !tok.is_empty())
            .collect();
        let has_all = mode_tokens.iter().any(|&t| t == "all");
        let has_explicit_mode = |prefix: &str| -> bool {
            mode_tokens
                .iter()
                .any(|&t| t == prefix || t.starts_with(prefix))
        };

        let emit_pair = |file: &str, filter: Option<&str>, mode_hdr: &str| -> io::Result<()> {
            let txt = terminal::render_report_document(
                net,
                db,
                report,
                &refined_traces,
                cfg,
                filter,
                mode_hdr,
                false,
            );
            fs::write(cfg.output_dir.join(file), txt)
        };

        emit_pair("report.txt", None, &cfg.modes_label)?;
        if has_all || has_explicit_mode("deadlock") {
            emit_pair("deadlock_report.txt", Some("deadlock"), "Deadlock")?;
        }
        if has_all || has_explicit_mode("datarace") {
            emit_pair("datarace_report.txt", Some("datarace"), "DataRace")?;
        }
        if has_all || has_explicit_mode("atomic") {
            emit_pair("atomicity_report.txt", Some("atomic"), "AtomicityViolation")?;
        }
        if has_all || has_explicit_mode("async") {
            emit_pair("async_report.txt", Some("async"), "AsyncHazard")?;
        }
        if has_all || has_explicit_mode("starvation") {
            emit_pair("starvation_report.txt", Some("starvation"), "Starvation")?;
        }
        if has_all || has_explicit_mode("order") {
            emit_pair("order_report.txt", Some("order"), "OrderViolation")?;
        }
        if has_all || has_explicit_mode("soundness") {
            emit_pair("soundness_report.txt", Some("soundness"), "Soundness")?;
        }
        // `CheckMode::All` excludes `CheckMode::Boundedness` in `pn-check`; emit `boundedness_report.txt`
        // whenever boundedness mode was requested or boundedness findings were produced.
        let has_boundedness_findings = report.findings.iter().any(|f| {
            matches!(
                f.kind,
                FindingKind::CapacityOverflow { .. } | FindingKind::DeadSyncTransition { .. }
            )
        });
        if has_explicit_mode("boundedness") || has_boundedness_findings {
            emit_pair("boundedness_report.txt", Some("boundedness"), "Boundedness")?;
        }
        let has_spec_output = report
            .findings
            .iter()
            .any(|f| matches!(f.kind, FindingKind::SpecViolation { .. }))
            || !report.stats.spec_vacuous_warnings.is_empty();
        if has_all || has_explicit_mode("check") || has_spec_output {
            emit_pair("spec_report.txt", Some("spec"), "CustomSpec")?;
        }

        if cfg.emit_stdout_color {
            let colored = terminal::render_report_document(
                net,
                db,
                report,
                &refined_traces,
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
            let dot_path = cfg.output_dir.join(format!("incident_{}_slice.dot", idx + 1));
            slice_dot::write_counterexample_slice_dot(
                net,
                db,
                f,
                refined_traces.get(idx).and_then(|o| o.as_ref()),
                &dot_path,
            )?;
        }
    }

    if cfg.formats.contains(&ReportFormat::Html) {
        html::write_default_html_if_needed(net, db, graph, report, &refined_traces, cfg)?;
    }

    if cfg.formats.contains(&ReportFormat::Sarif) {
        sarif::write_sarif_file(
            db,
            report,
            &refined_traces,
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
