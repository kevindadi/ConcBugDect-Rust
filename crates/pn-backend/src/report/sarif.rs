//! SARIF 2.1.0 report generator validated against `serde_sarif::sarif::Sarif`.
//!
//! # Key Guarantees
//! - Registers metadata and `verificationBasis` properties for every rule (`PN001`–`PN050`).
//! - Normalizes filesystem paths into RFC 3986 / SARIF 2.1.0 `artifactLocation.uri` strings
//!   via [`path_to_sarif_uri`] (`file:///C:/...` for Windows drives, `file://server/...` for
//!   UNC paths, `file:///...` for POSIX absolutes, relative URI-references for relative paths,
//!   with percent-encoding of spaces, `%`, `#`, `?`, brackets, and non-ASCII bytes).
//! - Falls back to the first up-to-3 valid trace-step anchors in `refined_traces` whenever
//!   `finding.spans` yields empty `locations` (e.g., `CTL:` / `LTL:` `PN050` findings),
//!   ensuring IDE and CI SARIF viewers can always navigate to concrete source locations.

use std::fmt::Write as _;
use std::fs;
use std::io;
use std::path::Path;

use crate::check::{CheckReport, Severity};
use crate::ir::{DiagnosticDb, SourceAnchorId};
use serde_json::{Value, json};
use serde_sarif::sarif::Sarif;

use crate::report::model::{RefinedTrace, ReportEmitConfig};

fn severity_to_sarif_level(sev: Severity) -> &'static str {
    match sev {
        Severity::Error => "error",
        Severity::Warning => "warning",
        Severity::Info => "note",
    }
}

/// Percent-encodes path bytes according to RFC 3986 path syntax (`pchar` + `/`).
///
/// Colons are encoded except at byte index 1 when `preserve_drive_colon` is `true`
/// (Windows drive letters like `C:/...`), which also prevents relative URI first-segment
/// scheme ambiguity (RFC 3986 §4.2).
fn percent_encode_uri_path(s: &str, preserve_drive_colon: bool) -> String {
    let mut out = String::with_capacity(s.len());
    for (i, b) in s.bytes().enumerate() {
        let keep_raw = b.is_ascii_alphanumeric()
            || matches!(
                b,
                b'-' | b'.'
                    | b'_'
                    | b'~'
                    | b'/'
                    | b'!'
                    | b'$'
                    | b'&'
                    | b'\''
                    | b'('
                    | b')'
                    | b'*'
                    | b'+'
                    | b','
                    | b';'
                    | b'='
                    | b'@'
            )
            || (preserve_drive_colon && i == 1 && b == b':');
        if keep_raw {
            out.push(b as char);
        } else {
            let _ = write!(out, "%{b:02X}");
        }
    }
    out
}

/// Converts a filesystem path (Windows drive, UNC, POSIX absolute, or relative) into a
/// valid RFC 3986 / SARIF 2.1.0 URI or relative URI-reference.
pub fn path_to_sarif_uri(raw: &str) -> String {
    let normalized = raw.replace('\\', "/");
    let bytes = normalized.as_bytes();
    if bytes.len() >= 3
        && bytes[0].is_ascii_alphabetic()
        && bytes[1] == b':'
        && bytes[2] == b'/'
    {
        format!("file:///{}", percent_encode_uri_path(&normalized, true))
    } else if let Some(rest) = normalized.strip_prefix("//") {
        format!("file://{}", percent_encode_uri_path(rest, false))
    } else if normalized.starts_with('/') {
        format!("file://{}", percent_encode_uri_path(&normalized, false))
    } else {
        percent_encode_uri_path(&normalized, false)
    }
}

fn anchor_to_physical_location(db: &DiagnosticDb, anchor_id: SourceAnchorId) -> Option<Value> {
    let anchor = db.anchor(anchor_id)?;
    let raw_path = db.file_path(anchor.file)?;
    let start_line = anchor.start_line.max(1);
    let start_col = anchor.start_col.max(1);
    let end_line = anchor.end_line.max(start_line);
    let end_col = if end_line == start_line {
        anchor.end_col.max(start_col + 1)
    } else {
        anchor.end_col.max(1)
    };
    Some(json!({
        "artifactLocation": {
            "uri": path_to_sarif_uri(raw_path)
        },
        "region": {
            "startLine": start_line,
            "startColumn": start_col,
            "endLine": end_line,
            "endColumn": end_col
        }
    }))
}

/// Builds a SARIF 2.1.0 document validated against `serde_sarif::sarif::Sarif`.
pub fn build_sarif(
    db: &DiagnosticDb,
    report: &CheckReport,
    refined_traces: &[Option<RefinedTrace>],
    _cfg: &ReportEmitConfig,
) -> Result<Sarif, serde_json::Error> {
    let rules = vec![
        ("PN001", "GlobalDeadlock", "Global deadlock across blocking primitives", "petri_net_model_check"),
        ("PN002", "CycleDeadlock", "Cycle deadlock or spin livelock", "petri_net_model_check"),
        ("PN003", "PartialDeadlock", "Partial deadlock blocking a subset of tasks", "petri_net_model_check"),
        ("PN004", "DoubleLock", "Non-reentrant double lock acquisition", "petri_net_model_check"),
        ("PN005", "LostWakeup", "Lost notification wakeup on Condvar/Notify", "petri_net_model_check"),
        ("PN006", "Starvation", "Unfair lock scheduling starvation", "petri_net_model_check"),
        ("PN007", "Livelock", "Non-progress Bottom SCC livelock trapping active execution units", "petri_net_model_check"),
        ("PN008", "ResourceLeak", "Workflow-net proper-termination violation: lock or semaphore token leaked on normal exit", "petri_net_model_check"),
        ("PN009", "OrphanedTask", "Orphaned background thread or async task still active on main exit", "petri_net_model_check"),
        ("PN010", "DataRace", "Unsynchronized concurrent memory access", "petri_net_model_check"),
        ("PN011", "CapacityOverflow", "Petri-net capacity overflow or contact violation (over-release, unbounded backlog, or re-entrant FuncStart)", "petri_net_model_check"),
        ("PN012", "DeadSyncTransition", "L0-dead synchronization transition never enabled in any reachable marking", "petri_net_model_check"),
        ("PN020", "AtomicityViolation", "Static trace-pattern lint for interleaved atomic sequences or weak-memory message passing", "static_pattern_lint"),
        ("PN030", "OrderViolation", "Temporal ordering protocol violation", "petri_net_model_check"),
        ("PN031", "OverRelease", "Double-unlock or unbalanced lock release while holding zero guards", "petri_net_model_check"),
        ("PN040", "SyncLockAcrossAwait", "Blocking sync lock held across .await point", "petri_net_model_check"),
        ("PN041", "ChannelClosedSendOrDeadlock", "Send or blocked send on a closed channel", "petri_net_model_check"),
        ("PN042", "CancelSafetyViolation", "Non-cancel-safe protocol or heuristic uncommitted effect dropped by tokio::select!", "mixed"),
        ("PN043", "BlockingInAsync", "Static API pattern lint: synchronous blocking call inside async runtime context", "static_pattern_lint"),
        ("PN044", "ChannelShutdownHang", "Channel receiver hangs waiting for EOF due to leaked Sender clone", "petri_net_model_check"),
        ("PN050", "SpecViolation", "User temporal logic specification violation", "petri_net_model_check"),
    ];

    let rules_json: Vec<Value> = rules
        .into_iter()
        .map(|(id, name, desc, basis)| {
            json!({
                "id": id,
                "name": name,
                "shortDescription": { "text": desc },
                "properties": {
                    "verificationBasis": basis
                }
            })
        })
        .collect();

    let mut results_json = Vec::with_capacity(report.findings.len());
    for (idx, finding) in report.findings.iter().enumerate() {
        let mut locations: Vec<Value> = finding
            .spans
            .iter()
            .filter_map(|sp| {
                anchor_to_physical_location(db, sp.anchor).map(|phys| {
                    json!({
                        "physicalLocation": phys,
                        "message": { "text": sp.label }
                    })
                })
            })
            .collect();

        // Fallback to the first up-to-3 valid trace-step anchors when direct spans are empty
        // (e.g., CTL/LTL PN050 violations whose witness lives in the refined trace).
        if locations.is_empty()
            && let Some(Some(tr)) = refined_traces.get(idx)
        {
            locations = tr
                .steps
                .iter()
                .filter_map(|st| {
                    anchor_to_physical_location(db, st.anchor).map(|phys| {
                        json!({
                            "physicalLocation": phys,
                            "message": {
                                "text": format!(
                                    "[Step #{}] {}: {}",
                                    st.step_no, st.unit_name, st.description
                                )
                            }
                        })
                    })
                })
                .take(3)
                .collect();
        }

        let code_flows: Vec<Value> = if let Some(Some(tr)) = refined_traces.get(idx)
            && !tr.steps.is_empty()
        {
            let tf_locs: Vec<Value> = tr
                .steps
                .iter()
                .map(|st| {
                    let loc = anchor_to_physical_location(db, st.anchor).map(|phys| {
                        json!({
                            "physicalLocation": phys,
                            "message": {
                                "text": format!("[Step #{}] {}: {}", st.step_no, st.unit_name, st.description)
                            }
                        })
                    });
                    json!({
                        "nestingLevel": 0,
                        "executionOrder": st.step_no,
                        "location": loc.unwrap_or_else(|| json!({
                            "message": {
                                "text": format!("[Step #{}] {}: {}", st.step_no, st.unit_name, st.description)
                            }
                        }))
                    })
                })
                .collect();
            vec![json!({
                "threadFlows": [{
                    "locations": tf_locs
                }]
            })]
        } else {
            Vec::new()
        };

        let mut res_obj = json!({
            "ruleId": finding.kind.code(),
            "level": severity_to_sarif_level(finding.severity),
            "message": {
                "text": format!("{} — {}", finding.title, finding.summary)
            },
            "properties": {
                "verificationBasis": finding.kind.verification_basis().as_str()
            }
        });
        if let Value::Object(ref mut map) = res_obj {
            if !locations.is_empty() {
                map.insert("locations".to_string(), Value::Array(locations));
            }
            if !code_flows.is_empty() {
                map.insert("codeFlows".to_string(), Value::Array(code_flows));
            }
        }
        results_json.push(res_obj);
    }

    let sarif_json = json!({
        "version": "2.1.0",
        "$schema": "https://json.schemastore.org/sarif-2.1.0.json",
        "runs": [{
            "tool": {
                "driver": {
                    "name": "ConcBugDetector",
                    "version": env!("CARGO_PKG_VERSION"),
                    "rules": rules_json
                }
            },
            "results": results_json
        }]
    });

    serde_json::from_value(sarif_json)
}

/// Builds and writes a pretty-printed SARIF 2.1.0 document to `path`.
pub fn write_sarif_file(
    db: &DiagnosticDb,
    report: &CheckReport,
    refined_traces: &[Option<RefinedTrace>],
    cfg: &ReportEmitConfig,
    path: &Path,
) -> io::Result<()> {
    let sarif = build_sarif(db, report, refined_traces, cfg).map_err(io::Error::other)?;
    let pretty = serde_json::to_string_pretty(&sarif).map_err(io::Error::other)?;
    fs::write(path, pretty)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::report::model::RefinedStep;
    use crate::check::{CheckFinding, CheckStats, FindingKind};
    use crate::ir::{ExecUnitId, SourceAnchor, TransId};

    #[test]
    fn path_to_sarif_uri_handles_windows_posix_unc_relative_and_reserved_chars() {
        assert_eq!(path_to_sarif_uri("src\\main.rs"), "src/main.rs");
        assert_eq!(
            path_to_sarif_uri("src\\my file#1?%<>.rs"),
            "src/my%20file%231%3F%25%3C%3E.rs"
        );
        assert_eq!(
            path_to_sarif_uri("C:\\Users\\Alice Smith\\proj#1\\src\\main.rs"),
            "file:///C:/Users/Alice%20Smith/proj%231/src/main.rs"
        );
        assert_eq!(
            path_to_sarif_uri("/home/alice/my repo/src/lib.rs"),
            "file:///home/alice/my%20repo/src/lib.rs"
        );
        assert_eq!(
            path_to_sarif_uri("\\\\fileserver\\share name\\src\\main.rs"),
            "file://fileserver/share%20name/src/main.rs"
        );
        // Colons in relative path segments are encoded to avoid RFC 3986 scheme ambiguity.
        assert_eq!(path_to_sarif_uri("dir:v1/main.rs"), "dir%3Av1/main.rs");
    }

    #[test]
    fn sarif_falls_back_to_trace_step_anchors_when_finding_spans_are_empty() {
        let mut db = DiagnosticDb::new();
        let fid = db.register_file("C:\\my proj\\src\\main.rs", None);
        let fn_sym = db.intern("main");
        let a1 = db.add_anchor(SourceAnchor {
            file: fid,
            byte_start: 0,
            byte_end: 5,
            start_line: 10,
            start_col: 5,
            end_line: 10,
            end_col: 10,
            enclosing_fn: fn_sym,
            var_name: None,
            macro_callsite: None,
            macro_name: None,
        });
        let a2 = db.add_anchor(SourceAnchor {
            file: fid,
            byte_start: 10,
            byte_end: 15,
            start_line: 20,
            start_col: 5,
            end_line: 20,
            end_col: 10,
            enclosing_fn: fn_sym,
            var_name: None,
            macro_callsite: None,
            macro_name: None,
        });

        let finding = CheckFinding {
            kind: FindingKind::SpecViolation {
                spec_name: "CTL: AG(!deadlocked)".into(),
            },
            severity: Severity::Error,
            title: "Custom spec violated".into(),
            summary: "Counterexample found".into(),
            hint: String::new(),
            spans: Vec::new(),
            blocked_units: Vec::new(),
            trace: None,
        };
        let trace = RefinedTrace {
            steps: vec![
                RefinedStep {
                    step_no: 1,
                    from_state: 0,
                    to_state: 1,
                    trans: TransId(0),
                    unit: Some(ExecUnitId(0)),
                    unit_name: "T0 (main)".into(),
                    verb: "step".into(),
                    description: "unanchored step".into(),
                    anchor: SourceAnchorId::NONE,
                    formatted_loc: "t0".into(),
                    context_switch: false,
                    is_loop_entry: false,
                },
                RefinedStep {
                    step_no: 2,
                    from_state: 1,
                    to_state: 2,
                    trans: TransId(1),
                    unit: Some(ExecUnitId(0)),
                    unit_name: "T0 (main)".into(),
                    verb: "lock".into(),
                    description: "acquired `m1`".into(),
                    anchor: a1,
                    formatted_loc: "main.rs:10:5".into(),
                    context_switch: false,
                    is_loop_entry: false,
                },
                RefinedStep {
                    step_no: 3,
                    from_state: 2,
                    to_state: 3,
                    trans: TransId(2),
                    unit: Some(ExecUnitId(0)),
                    unit_name: "T0 (main)".into(),
                    verb: "lock".into(),
                    description: "acquired `m2`".into(),
                    anchor: a2,
                    formatted_loc: "main.rs:20:5".into(),
                    context_switch: false,
                    is_loop_entry: false,
                },
            ],
            elided_noop_count: 0,
            context_switches: 0,
            lasso_loop_start: None,
            wait_for_cycle: Vec::new(),
            note: String::new(),
        };
        let report = CheckReport {
            findings: vec![finding],
            p_semiflows: Vec::new(),
            stats: CheckStats::default(),
        };

        let sarif = build_sarif(&db, &report, &[Some(trace)], &ReportEmitConfig::default())
            .expect("SARIF must build");
        let val = serde_json::to_value(&sarif).expect("SARIF to Value");
        let locs = val["runs"][0]["results"][0]["locations"]
            .as_array()
            .expect("fallback locations must be populated");
        assert_eq!(locs.len(), 2);
        assert_eq!(
            locs[0]["physicalLocation"]["artifactLocation"]["uri"],
            "file:///C:/my%20proj/src/main.rs"
        );
        assert_eq!(locs[0]["physicalLocation"]["region"]["startLine"], 10);
        assert_eq!(locs[1]["physicalLocation"]["region"]["startLine"], 20);
    }
}
