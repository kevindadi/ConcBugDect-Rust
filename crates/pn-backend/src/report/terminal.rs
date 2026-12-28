//! Plain-text and ANSI-colored terminal report renderer powered by `ariadne`.
//!
//! # Responsibilities & Soundness Guarantees
//! - Formats individual [`CheckFinding`] diagnostics with multi-span source snippets via
//!   `ariadne`, falling back cleanly to a plain-text header/summary/hint block whenever
//!   direct/trace spans are unavailable **or** `ariadne` encounters a write/cache error (so
//!   findings are never silently dropped).
//! - Renders Wait-For dependency graphs and Foata-refined swimlane timelines.
//! - Routes mode-specific text documents (`deadlock_report.txt`, `starvation_report.txt`,
//!   `soundness_report.txt`, `boundedness_report.txt`, `spec_report.txt`, etc.) via exact
//!   [`FindingKind`] matching in [`matches_report_filter`] so findings like `PN007`
//!   (`Livelock`) land accurately in `soundness_report.txt` rather than being dropped or
//!   misrouted by coarse category strings.

use std::fmt::Write as _;
use std::fs;
use std::io::Write as _;

use ariadne::{Color, Config, IndexType, Label, Report, ReportKind, Source};
use crate::check::{CheckFinding, CheckReport, FindingKind, Severity, VerificationBasis};
use crate::ir::{CompiledNet, DiagnosticDb, FileId, SourceAnchorId};
use rustc_hash::FxHashMap;

use crate::report::model::{RefinedTrace, ReportEmitConfig};

/// In-memory `ariadne::Cache` backed by `DiagnosticDb` snapshots with lazy disk fallback.
struct FileCacheMap(FxHashMap<String, Source<String>>);

impl ariadne::Cache<String> for FileCacheMap {
    type Storage = String;

    fn fetch(&mut self, id: &String) -> Result<&Source<Self::Storage>, impl std::fmt::Debug> {
        if !self.0.contains_key(id)
            && let Ok(content) = fs::read_to_string(id)
        {
            self.0.insert(id.clone(), Source::from(content));
        }
        self.0
            .get(id)
            .ok_or_else(|| format!("missing source file: {id}"))
    }

    fn display<'a>(&self, id: &'a String) -> Option<impl std::fmt::Display + 'a> {
        Some(Box::new(id.as_str()))
    }
}

fn build_source_cache(db: &DiagnosticDb) -> (FileCacheMap, FxHashMap<String, String>) {
    let mut map = FxHashMap::default();
    let mut raw_texts = FxHashMap::default();
    for entry in db.files() {
        let path = db.resolve(entry.path).to_string();
        if let Some(src) = &entry.source {
            let s = src.to_string();
            map.insert(path.clone(), Source::from(s.clone()));
            raw_texts.insert(path, s);
        } else if let Ok(s) = fs::read_to_string(&path) {
            map.insert(path.clone(), Source::from(s.clone()));
            raw_texts.insert(path, s);
        }
    }
    (FileCacheMap(map), raw_texts)
}

fn byte_span_to_char_range(src: &str, byte_start: u32, byte_end: u32) -> std::ops::Range<usize> {
    let mut bs = (byte_start as usize).min(src.len());
    let mut be = (byte_end as usize).min(src.len());
    while bs > 0 && !src.is_char_boundary(bs) {
        bs -= 1;
    }
    while be < src.len() && !src.is_char_boundary(be) {
        be += 1;
    }
    if be < bs {
        be = bs;
    }
    let cs = src[..bs].chars().count();
    let mut ce = src[..be].chars().count();
    let total_chars = src.chars().count();
    if ce <= cs && total_chars > 0 {
        ce = (cs + 1).min(total_chars);
    }
    cs.min(total_chars)..ce.min(total_chars)
}

fn anchor_to_span(
    db: &DiagnosticDb,
    raw_texts: &mut FxHashMap<String, String>,
    cache: &mut FileCacheMap,
    anchor_id: SourceAnchorId,
) -> Option<(String, std::ops::Range<usize>)> {
    let anchor = db.anchor(anchor_id)?;
    if anchor.file == FileId::NONE {
        return None;
    }
    let path = db.file_path(anchor.file)?.to_string();
    if !raw_texts.contains_key(&path)
        && let Ok(content) = fs::read_to_string(&path)
    {
        cache.0.insert(path.clone(), Source::from(content.clone()));
        raw_texts.insert(path.clone(), content);
    }
    let text = raw_texts.get(&path)?;
    if text.is_empty() {
        return None;
    }
    let range = byte_span_to_char_range(text, anchor.byte_start, anchor.byte_end);
    Some((path, range))
}

/// Exact `FindingKind`-based predicate for mode-specific report routing.
///
/// Mirrors the `CheckMode` detector partitions in `pn-check`:
/// - `"deadlock"`: `PN001`–`PN005` (`GlobalDeadlock`, `CycleDeadlock`, `PartialDeadlock`, `DoubleLock`, `LostWakeup`).
/// - `"starvation"`: `PN006` (`Starvation`).
/// - `"liveness"`: `PN005`–`PN007` (`LostWakeup`, `Starvation`, `Livelock`) for callers explicitly filtering by the liveness category.
/// - `"soundness"`: `PN007`–`PN009` (`Livelock`, `ResourceLeak`, `OrphanedTask`).
/// - `"datarace"`: `PN010` (`DataRace`).
/// - `"boundedness"`: `PN011`–`PN012` (`CapacityOverflow`, `DeadSyncTransition`).
/// - `"atomic"`: `PN020` (`AtomicityViolation`).
/// - `"order"`: `PN030`–`PN031` (`OrderViolation`, `OverRelease`).
/// - `"async"`: `PN040`–`PN044` (`SyncLockAcrossAwait`, `ChannelClosedSendOrDeadlock`, `CancelSafetyViolation`, `BlockingInAsync`, `ChannelShutdownHang`).
/// - `"spec"`: `PN050` (`SpecViolation`).
pub fn matches_report_filter(kind: &FindingKind, filter: &str) -> bool {
    match filter {
        "deadlock" => matches!(
            kind,
            FindingKind::GlobalDeadlock
                | FindingKind::CycleDeadlock
                | FindingKind::PartialDeadlock { .. }
                | FindingKind::DoubleLock { .. }
                | FindingKind::LostWakeup { .. }
        ),
        "starvation" => matches!(kind, FindingKind::Starvation { .. }),
        "liveness" => matches!(
            kind,
            FindingKind::LostWakeup { .. }
                | FindingKind::Starvation { .. }
                | FindingKind::Livelock { .. }
        ),
        "soundness" => matches!(
            kind,
            FindingKind::Livelock { .. }
                | FindingKind::ResourceLeak { .. }
                | FindingKind::OrphanedTask { .. }
        ),
        "datarace" => matches!(kind, FindingKind::DataRace { .. }),
        "boundedness" => matches!(
            kind,
            FindingKind::CapacityOverflow { .. } | FindingKind::DeadSyncTransition { .. }
        ),
        "atomic" => matches!(kind, FindingKind::AtomicityViolation { .. }),
        "order" => matches!(
            kind,
            FindingKind::OrderViolation { .. } | FindingKind::OverRelease { .. }
        ),
        "async" => matches!(
            kind,
            FindingKind::SyncLockAcrossAwait { .. }
                | FindingKind::ChannelClosedSendOrDeadlock { .. }
                | FindingKind::CancelSafetyViolation { .. }
                | FindingKind::BlockingInAsync { .. }
                | FindingKind::ChannelShutdownHang { .. }
        ),
        "spec" => matches!(kind, FindingKind::SpecViolation { .. }),
        other => kind.category() == other,
    }
}

/// Renders one finding into a polished terminal string (`color=true` for ANSI stdout, `false` for `.txt`).
pub fn render_finding_text(
    _net: &CompiledNet,
    db: &DiagnosticDb,
    finding: &CheckFinding,
    refined: Option<&RefinedTrace>,
    idx_one_based: usize,
    color: bool,
) -> String {
    let mut out = String::new();
    let kind_tag = finding.kind.code();
    let sev_label = match finding.severity {
        Severity::Error => "error",
        Severity::Warning => "warning",
        Severity::Info => "info",
    };

    let (mut cache, mut raw_texts) = build_source_cache(db);
    let mut resolved_spans: Vec<(String, std::ops::Range<usize>, String, bool)> = Vec::new();
    for sl in &finding.spans {
        if let Some((path, range)) = anchor_to_span(db, &mut raw_texts, &mut cache, sl.anchor) {
            resolved_spans.push((path, range, sl.label.clone(), sl.primary));
        }
    }
    // Fallback to the first up-to-3 valid refined trace step spans if finding had no direct spans.
    if resolved_spans.is_empty()
        && let Some(tr) = refined
    {
        for st in &tr.steps {
            if resolved_spans.len() >= 3 {
                break;
            }
            if let Some((path, range)) = anchor_to_span(db, &mut raw_texts, &mut cache, st.anchor) {
                resolved_spans.push((
                    path,
                    range,
                    format!("[#{}] {}: {}", st.step_no, st.unit_name, st.description),
                    resolved_spans.is_empty(),
                ));
            }
        }
    }

    let mut ariadne_ok = false;
    if let Some((first_path, first_range, _, _)) = resolved_spans.first() {
        let rk = match finding.severity {
            Severity::Error => ReportKind::Error,
            Severity::Warning => ReportKind::Warning,
            Severity::Info => ReportKind::Advice,
        };
        let cfg = Config::default()
            .with_color(color)
            .with_index_type(IndexType::Char);
        let mut builder = Report::build(rk, (first_path.clone(), first_range.clone()))
            .with_config(cfg)
            .with_code(kind_tag)
            .with_message(format!("[#{idx_one_based}] {}", finding.title));

        let palette = [Color::Red, Color::Cyan, Color::Yellow, Color::Magenta];
        for (si, (p, r, msg, is_primary)) in resolved_spans.iter().enumerate() {
            let lbl_color = if *is_primary {
                Color::Red
            } else {
                palette[(si + 1) % palette.len()]
            };
            let mut lbl = Label::new((p.clone(), r.clone())).with_message(msg);
            if color {
                lbl = lbl.with_color(lbl_color);
            }
            builder = builder.with_label(lbl);
        }
        builder = builder.with_note(&finding.summary);
        if !finding.hint.is_empty() {
            builder = builder.with_help(&finding.hint);
        }
        let mut buf = Vec::new();
        if builder.finish().write(&mut cache, &mut buf).is_ok()
            && let Ok(rendered) = String::from_utf8(buf)
            && !rendered.is_empty()
        {
            out.push_str(&rendered);
            ariadne_ok = true;
        }
    }
    if !ariadne_ok {
        let _ = writeln!(
            out,
            "{sev_label}[{kind_tag}] (#{idx_one_based}): {}",
            finding.title
        );
        let _ = writeln!(out, "  summary: {}", finding.summary);
        if !finding.hint.is_empty() {
            let _ = writeln!(out, "  help: {}", finding.hint);
        }
    }

    if finding.kind.verification_basis() == VerificationBasis::StaticPatternLint {
        let _ = writeln!(
            out,
            "  Basis: static pattern lint (heuristic/syntactic check; not a formal Petri-net proof)"
        );
    }

    // Render Wait-For Cycle / Blocked Units if present
    if let Some(tr) = refined {
        if !tr.wait_for_cycle.is_empty() {
            let _ = writeln!(out, "  Wait-For Graph:");
            for edge in &tr.wait_for_cycle {
                match &edge.holder_name {
                    Some(hn) => {
                        let _ = writeln!(
                            out,
                            "    {} ──waits({})──▶ {}",
                            edge.unit_name, edge.resource_name, hn
                        );
                    }
                    None => {
                        let _ = writeln!(
                            out,
                            "    {} ──blocked on({})──▶ ⊗",
                            edge.unit_name, edge.resource_name
                        );
                    }
                }
            }
        }

        // Render Swimlane Timeline
        if !tr.steps.is_empty() {
            let _ = writeln!(
                out,
                "  Execution Timeline ({} steps, {} context switches, {} no-op steps elided):",
                tr.steps.len(),
                tr.context_switches,
                tr.elided_noop_count
            );
            let _ = writeln!(out, "  {:-<78}", "");
            let _ = writeln!(
                out,
                "  {:>4} | {:<24} | {:<32} | {}",
                "Step", "Unit", "Action", "Location"
            );
            let _ = writeln!(out, "  {:-<78}", "");
            for st in &tr.steps {
                let prefix = if st.is_loop_entry {
                    "↻ "
                } else if st.context_switch {
                    "⚡"
                } else {
                    "  "
                };
                let action_col = format!("{prefix}{}", st.description);
                let _ = writeln!(
                    out,
                    "  {:>4} | {:<24} | {:<32} | {}",
                    st.step_no,
                    truncate_str(&st.unit_name, 24),
                    truncate_str(&action_col, 32),
                    st.formatted_loc
                );
            }
            let _ = writeln!(out, "  {:-<78}", "");
        }
    }
    out.push('\n');
    out
}

fn truncate_str(s: &str, max_chars: usize) -> String {
    let count = s.chars().count();
    if count <= max_chars {
        s.to_string()
    } else if max_chars > 3 {
        let mut out: String = s.chars().take(max_chars - 3).collect();
        out.push_str("...");
        out
    } else {
        s.chars().take(max_chars).collect()
    }
}

/// Formats a complete plain or colored text report document (preserving legacy top header lines
/// when `legacy_mode_name` is provided).
pub fn render_report_document(
    net: &CompiledNet,
    db: &DiagnosticDb,
    report: &CheckReport,
    refined_traces: &[Option<RefinedTrace>],
    cfg: &ReportEmitConfig,
    filter_category: Option<&str>,
    legacy_mode_name: &str,
    color: bool,
) -> String {
    let selected: Vec<(usize, &CheckFinding, Option<&RefinedTrace>)> = report
        .findings
        .iter()
        .enumerate()
        .filter(|(_, f)| match filter_category {
            Some(filter) => matches_report_filter(&f.kind, filter),
            None => true,
        })
        .map(|(i, f)| (i + 1, f, refined_traces.get(i).and_then(|o| o.as_ref())))
        .collect();

    let mut out = String::new();
    let _ = writeln!(out, "=== ConcBugDetector Report ===");
    let _ = writeln!(out, "Crate: {}", cfg.crate_name);
    let _ = writeln!(out, "Mode: {legacy_mode_name}");
    let status = if selected.is_empty() {
        "OK"
    } else {
        "BUG FOUND"
    };
    let _ = writeln!(out, "Result: {status}");
    let _ = writeln!(out, "Bug count: {}", selected.len());
    let _ = writeln!(out, "Confidence: {:?}", db.confidence());
    let _ = writeln!(
        out,
        "Verification stats: P-invariants={}, LP-pruned={}, check-time={:.2}ms",
        report.stats.p_invariants_found,
        report.stats.lp_pruned_targets,
        report.stats.elapsed.as_secs_f64() * 1000.0
    );
    out.push('\n');

    for (orig_idx, finding, tr) in selected {
        out.push_str(&render_finding_text(net, db, finding, tr, orig_idx, color));
    }

    if !report.stats.spec_vacuous_warnings.is_empty() {
        let _ = writeln!(out, "Specification Notes:");
        for msg in &report.stats.spec_vacuous_warnings {
            let _ = writeln!(out, "  - {msg}");
        }
        out.push('\n');
    }

    if !db.warnings().is_empty() {
        let _ = writeln!(out, "Approximation / Coverage Warnings ({}):", db.warnings().len());
        for w in db.warnings().iter().take(12) {
            let _ = writeln!(out, "  - {w:?}");
        }
        if db.warnings().len() > 12 {
            let _ = writeln!(
                out,
                "  ... and {} more warning(s)",
                db.warnings().len() - 12
            );
        }
    }

    out
}

/// Prints a formatted report string to stdout with optional ANSI color preservation.
pub fn print_to_stdout(text: &str, use_color: bool) {
    if use_color {
        let mut stdout = anstream::stdout().lock();
        let _ = stdout.write_all(text.as_bytes());
    } else {
        let mut plain = anstream::AutoStream::never(std::io::stdout().lock());
        let _ = plain.write_all(text.as_bytes());
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::check::CheckStats;
    use crate::ir::{ExecUnitId, NetBuilder, ResourceId};

    fn dummy_finding(kind: FindingKind, title: &str) -> CheckFinding {
        CheckFinding {
            kind,
            severity: Severity::Error,
            title: title.to_string(),
            summary: format!("summary for {title}"),
            hint: String::new(),
            spans: Vec::new(),
            blocked_units: Vec::new(),
            trace: None,
        }
    }

    #[test]
    fn report_filter_routes_livelock_lost_wakeup_starvation_and_soundness_accurately() {
        let livelock = FindingKind::Livelock {
            active_units: vec![ExecUnitId(0)],
            bscc_size: 2,
        };
        let lost_wakeup = FindingKind::LostWakeup {
            unit: ExecUnitId(0),
            res: ResourceId(0),
        };
        let starvation = FindingKind::Starvation {
            unit: ExecUnitId(0),
            res: ResourceId(0),
        };
        let resource_leak = FindingKind::ResourceLeak {
            res: ResourceId(0),
            expected_tokens: 1,
            actual_tokens: 0,
        };
        let capacity = FindingKind::CapacityOverflow {
            place_name: "ch".into(),
            res: Some(ResourceId(0)),
            capacity: 4,
            kind: "unbounded_backlog".into(),
        };

        // PN007 Livelock belongs in soundness, NOT deadlock or starvation.
        assert!(matches_report_filter(&livelock, "soundness"));
        assert!(!matches_report_filter(&livelock, "deadlock"));
        assert!(!matches_report_filter(&livelock, "starvation"));

        // PN005 LostWakeup belongs in deadlock, NOT starvation or soundness.
        assert!(matches_report_filter(&lost_wakeup, "deadlock"));
        assert!(!matches_report_filter(&lost_wakeup, "starvation"));
        assert!(!matches_report_filter(&lost_wakeup, "soundness"));

        // PN006 Starvation belongs in starvation, NOT deadlock or soundness.
        assert!(matches_report_filter(&starvation, "starvation"));
        assert!(!matches_report_filter(&starvation, "deadlock"));
        assert!(!matches_report_filter(&starvation, "soundness"));

        // PN008 ResourceLeak -> soundness; PN011 CapacityOverflow -> boundedness.
        assert!(matches_report_filter(&resource_leak, "soundness"));
        assert!(matches_report_filter(&capacity, "boundedness"));
    }

    #[test]
    fn render_report_document_handles_short_refined_traces_slice_without_panicking() {
        let net = NetBuilder::new().build();
        let db = DiagnosticDb::new();
        let report = CheckReport {
            findings: vec![
                dummy_finding(FindingKind::GlobalDeadlock, "dl-1"),
                dummy_finding(
                    FindingKind::Livelock {
                        active_units: vec![ExecUnitId(0)],
                        bscc_size: 2,
                    },
                    "ll-2",
                ),
            ],
            p_semiflows: Vec::new(),
            stats: CheckStats::default(),
        };
        // Intentionally pass an empty refined_traces slice shorter than report.findings.
        let doc = render_report_document(
            &net,
            &db,
            &report,
            &[],
            &ReportEmitConfig::default(),
            Some("soundness"),
            "Soundness",
            false,
        );
        assert!(doc.contains("Result: BUG FOUND"));
        assert!(doc.contains("Bug count: 1"));
        assert!(doc.contains("PN007"));
        assert!(doc.contains("ll-2"));
        assert!(!doc.contains("dl-1"));
    }
}
