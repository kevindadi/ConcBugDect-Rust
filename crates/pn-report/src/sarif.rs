use std::fs;
use std::io;
use std::path::Path;

use pn_check::{CheckReport, Severity};
use pn_ir::{DiagnosticDb, SourceAnchorId};
use serde_json::{Value, json};
use serde_sarif::sarif::Sarif;

use crate::model::{RefinedTrace, ReportEmitConfig};

fn severity_to_sarif_level(sev: Severity) -> &'static str {
    match sev {
        Severity::Error => "error",
        Severity::Warning => "warning",
        Severity::Info => "note",
    }
}

fn anchor_to_physical_location(db: &DiagnosticDb, anchor_id: SourceAnchorId) -> Option<Value> {
    let anchor = db.anchor(anchor_id)?;
    let uri = db.file_path(anchor.file)?;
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
            "uri": uri.replace('\\', "/")
        },
        "region": {
            "startLine": start_line,
            "startColumn": start_col,
            "endLine": end_line,
            "endColumn": end_col
        }
    }))
}

/// Builds a SARIF 2.1.0 document validated against `serde_sarif::sarif::Sarif` and writes it to disk.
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
        let locations: Vec<Value> = finding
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
