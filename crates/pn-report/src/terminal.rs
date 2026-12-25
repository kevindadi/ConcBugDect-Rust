use std::fmt::Write as _;
use std::fs;
use std::io::Write as _;

use ariadne::{Color, Config, IndexType, Label, Report, ReportKind, Source};
use pn_check::{CheckFinding, CheckReport, Severity, VerificationBasis};
use pn_ir::{CompiledNet, DiagnosticDb, FileId, SourceAnchorId};
use rustc_hash::FxHashMap;

use crate::model::{RefinedTrace, ReportEmitConfig};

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
    // Fallback to key refined trace step spans if finding had no direct spans
    if resolved_spans.is_empty()
        && let Some(tr) = refined
    {
        for st in tr.steps.iter().take(3) {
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
        {
            out.push_str(&rendered);
        }
    } else {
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
/// when `legacy_mode_label` is provided).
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
            Some("deadlock") => {
                matches!(f.kind.category(), "deadlock" | "liveness")
            }
            Some(cat) => f.kind.category() == cat,
            None => true,
        })
        .map(|(i, f)| (i + 1, f, refined_traces[i].as_ref()))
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

pub fn print_to_stdout(text: &str, use_color: bool) {
    if use_color {
        let mut stdout = anstream::stdout().lock();
        let _ = stdout.write_all(text.as_bytes());
    } else {
        let mut plain = anstream::AutoStream::never(std::io::stdout().lock());
        let _ = plain.write_all(text.as_bytes());
    }
}
