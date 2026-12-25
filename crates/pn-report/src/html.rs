use std::fs;
use std::io;
use std::path::Path;

use pn_check::CheckReport;
use pn_engine::CsrStateGraph;
use pn_ir::{CompiledNet, DiagnosticDb, NetArcKind, PlaceId, PlaceRoleKind, TransId};
use rustc_hash::{FxHashMap, FxHashSet};
use serde_json::{Value, json};

use crate::model::{RefinedTrace, ReportEmitConfig};

/// Aggregated net and state-graph metrics displayed when findings originate from
/// multiple independent library-audit slices.
#[derive(Debug, Clone, Copy, Default)]
pub struct SliceAggregateStats {
    pub places: usize,
    pub transitions: usize,
    pub states: usize,
    pub edges: usize,
    pub truncated: bool,
}

/// Generates a completely self-contained single-file interactive `report.html`
/// (zero external stylesheets, scripts, fonts, or CDN URLs).
pub fn render_html_report(
    net: &CompiledNet,
    db: &DiagnosticDb,
    graph: &CsrStateGraph,
    report: &CheckReport,
    refined_traces: &[Option<RefinedTrace>],
    cfg: &ReportEmitConfig,
) -> String {
    render_html_report_with_slices(net, db, graph, report, refined_traces, &[], None, cfg)
}

/// Like [`render_html_report`], but uses per-finding `slice_nets[idx]` (when provided)
/// so multi-slice audits render accurate Petri-net fragments per incident.
pub fn render_html_report_with_slices(
    net: &CompiledNet,
    db: &DiagnosticDb,
    graph: &CsrStateGraph,
    report: &CheckReport,
    refined_traces: &[Option<RefinedTrace>],
    slice_nets: &[CompiledNet],
    override_stats: Option<SliceAggregateStats>,
    cfg: &ReportEmitConfig,
) -> String {
    let mut files_payload = FxHashMap::default();
    for f in db.files() {
        let path = db.resolve(f.path).to_string();
        if let Some(src) = &f.source {
            files_payload.insert(path, src.to_string());
        } else if let Ok(src) = fs::read_to_string(&path) {
            files_payload.insert(path, src);
        }
    }

    let mut incidents_json = Vec::with_capacity(report.findings.len());
    for (idx, f) in report.findings.iter().enumerate() {
        let trace = refined_traces.get(idx).and_then(|o| o.as_ref());
        let spans: Vec<Value> = f
            .spans
            .iter()
            .filter_map(|sp| {
                let anchor = db.anchor(sp.anchor)?;
                let path = db.file_path(anchor.file)?;
                Some(json!({
                    "file": path,
                    "startLine": anchor.start_line,
                    "endLine": anchor.end_line,
                    "label": sp.label,
                    "primary": sp.primary
                }))
            })
            .collect();

        let steps: Vec<Value> = trace
            .map(|tr| {
                tr.steps
                    .iter()
                    .map(|st| {
                        let anchor = db.anchor(st.anchor);
                        let file = anchor.and_then(|a| db.file_path(a.file));
                        let line = anchor.map(|a| a.start_line).unwrap_or(0);
                        json!({
                            "stepNo": st.step_no,
                            "fromState": st.from_state,
                            "toState": st.to_state,
                            "transId": st.trans.0,
                            "unitName": st.unit_name,
                            "verb": st.verb,
                            "description": st.description,
                            "file": file,
                            "line": line,
                            "loc": st.formatted_loc,
                            "contextSwitch": st.context_switch,
                            "isLoopEntry": st.is_loop_entry
                        })
                    })
                    .collect()
            })
            .unwrap_or_default();

        let wait_for: Vec<Value> = trace
            .map(|tr| {
                tr.wait_for_cycle
                    .iter()
                    .map(|w| {
                        json!({
                            "unit": w.unit_name,
                            "resource": w.resource_name,
                            "holder": w.holder_name
                        })
                    })
                    .collect()
            })
            .unwrap_or_default();

        let finding_net = slice_nets.get(idx).unwrap_or(net);
        let net_slice = build_net_slice_json(finding_net, trace);

        let basis = f.kind.verification_basis();
        incidents_json.push(json!({
            "index": idx + 1,
            "code": f.kind.code(),
            "category": f.kind.category(),
            "severity": format!("{:?}", f.severity),
            "verificationBasis": basis.as_str(),
            "verificationBasisLabel": basis.short_label(),
            "title": f.title,
            "summary": f.summary,
            "hint": f.hint,
            "spans": spans,
            "steps": steps,
            "waitFor": wait_for,
            "elidedNoop": trace.map(|t| t.elided_noop_count).unwrap_or(0),
            "contextSwitches": trace.map(|t| t.context_switches).unwrap_or(0),
            "netSlice": net_slice
        }));
    }

    let formal_findings = report
        .findings
        .iter()
        .filter(|f| f.kind.verification_basis().is_formal())
        .count();
    let static_lint_findings = report.findings.len().saturating_sub(formal_findings);

    let (st_places, st_trans, st_states, st_edges, st_trunc) = match override_stats {
        Some(agg) => (agg.places, agg.transitions, agg.states, agg.edges, agg.truncated),
        None => (
            net.places.len(),
            net.transitions.len(),
            graph.state_count(),
            graph.edge_count(),
            graph.truncated,
        ),
    };

    let payload = json!({
        "crateName": cfg.crate_name,
        "modes": cfg.modes_label,
        "bugCount": report.findings.len(),
        "formalFindingsCount": formal_findings,
        "staticLintFindingsCount": static_lint_findings,
        "confidence": format!("{:?}", db.confidence()),
        "stats": {
            "places": st_places,
            "transitions": st_trans,
            "states": st_states,
            "edges": st_edges,
            "truncated": st_trunc,
            "pInvariants": report.stats.p_invariants_found,
            "lpPruned": report.stats.lp_pruned_targets,
            "checkMs": (report.stats.elapsed.as_secs_f64() * 1000.0)
        },
        "warnings": db.warnings().iter().take(20).map(|w| json!({
            "kind": format!("{w:?}"),
            "message": format!("{w:?}")
        })).collect::<Vec<_>>(),
        "files": files_payload,
        "incidents": incidents_json
    });

    let safe_json = serde_json::to_string(&payload)
        .unwrap_or_else(|_| "{}".to_string())
        .replace("</", "<\\/");

    HTML_TEMPLATE.replace("__PN_REPORT_DATA__", &safe_json)
}

fn build_net_slice_json(net: &CompiledNet, trace: Option<&RefinedTrace>) -> Value {
    let mut keep_trans: FxHashSet<TransId> = FxHashSet::default();
    if let Some(tr) = trace {
        for st in &tr.steps {
            keep_trans.insert(st.trans);
        }
    }
    if keep_trans.is_empty() {
        for t in net.transitions.iter().take(12) {
            keep_trans.insert(t.id);
        }
    }

    let mut keep_places: FxHashSet<PlaceId> = FxHashSet::default();
    for &tid in &keep_trans {
        for a in net.arcs_of_trans(tid) {
            keep_places.insert(a.place);
            if let NetArcKind::BroadcastTo(dst) = a.kind {
                keep_places.insert(dst);
            }
        }
    }

    let mut places_vec: Vec<PlaceId> = keep_places.into_iter().collect();
    places_vec.sort_by_key(|p| p.0);
    let mut trans_vec: Vec<TransId> = keep_trans.into_iter().collect();
    trans_vec.sort_by_key(|t| t.0);

    let places_json: Vec<Value> = places_vec
        .iter()
        .enumerate()
        .map(|(i, &pid)| {
            let p = &net.places[pid.index()];
            let kind = match p.role {
                PlaceRoleKind::ResourcePool(_) => "resource",
                PlaceRoleKind::ContendWait { .. } | PlaceRoleKind::ParkWait { .. } => "wait",
                _ => "control",
            };
            json!({
                "id": pid.0,
                "name": p.name,
                "kind": kind,
                "initial": p.initial,
                "row": i
            })
        })
        .collect();

    let trans_json: Vec<Value> = trans_vec
        .iter()
        .enumerate()
        .map(|(i, &tid)| {
            let t = &net.transitions[tid.index()];
            json!({
                "id": tid.0,
                "label": t.action.short_verb(),
                "name": t.name,
                "row": i
            })
        })
        .collect();

    let place_set: FxHashSet<PlaceId> = places_vec.into_iter().collect();
    let trans_set: FxHashSet<TransId> = trans_vec.into_iter().collect();
    let edges_json: Vec<Value> = net
        .arcs
        .iter()
        .filter(|a| trans_set.contains(&a.trans) && place_set.contains(&a.place))
        .flat_map(|a| match a.kind {
            NetArcKind::Input(_) | NetArcKind::Read(_) | NetArcKind::Inhibitor(_) => vec![json!({
                "fromKind": "p", "from": a.place.0, "toKind": "t", "to": a.trans.0, "style": format!("{:?}", a.kind)
            })],
            NetArcKind::Output(_) => vec![json!({
                "fromKind": "t", "from": a.trans.0, "toKind": "p", "to": a.place.0, "style": "Output"
            })],
            NetArcKind::BroadcastTo(dst) => {
                let mut v = vec![json!({
                    "fromKind": "p", "from": a.place.0, "toKind": "t", "to": a.trans.0, "style": "bcast_in"
                })];
                if place_set.contains(&dst) {
                    v.push(json!({
                        "fromKind": "t", "from": a.trans.0, "toKind": "p", "to": dst.0, "style": "bcast_out"
                    }));
                }
                v
            }
            NetArcKind::Reset => vec![json!({
                "fromKind": "p", "from": a.place.0, "toKind": "t", "to": a.trans.0, "style": "reset"
            })],
        })
        .collect();

    json!({
        "places": places_json,
        "transitions": trans_json,
        "edges": edges_json
    })
}

pub fn write_html_file(
    net: &CompiledNet,
    db: &DiagnosticDb,
    graph: &CsrStateGraph,
    report: &CheckReport,
    refined_traces: &[Option<RefinedTrace>],
    cfg: &ReportEmitConfig,
    path: &Path,
) -> io::Result<()> {
    let html = render_html_report(net, db, graph, report, refined_traces, cfg);
    fs::write(path, html)
}

const HTML_TEMPLATE: &str = r###"<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1.0">
<title>ConcBugDetector Verification Report</title>
<style>
  :root {
    --bg: #0f172a; --panel: #1e293b; --panel-2: #0b1220; --border: #334155;
    --text: #e2e8f0; --muted: #94a3b8; --accent: #38bdf8; --danger: #f87171;
    --warn: #fbbf24; --ok: #4ade80; --mono: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
  }
  @media (prefers-color-scheme: light) {
    :root {
      --bg: #f8fafc; --panel: #ffffff; --panel-2: #f1f5f9; --border: #cbd5e1;
      --text: #0f172a; --muted: #475569; --accent: #0284c7; --danger: #dc2626;
      --warn: #d97706; --ok: #16a34a;
    }
  }
  * { box-sizing: border-box; }
  body { margin: 0; font-family: system-ui, -apple-system, Segoe UI, sans-serif; background: var(--bg); color: var(--text); }
  header { padding: 16px 24px; border-bottom: 1px solid var(--border); background: var(--panel); display: flex; justify-content: space-between; align-items: center; flex-wrap: wrap; gap: 12px; }
  .metrics { display: flex; gap: 16px; flex-wrap: wrap; font-size: 13px; color: var(--muted); }
  .metric strong { color: var(--text); font-size: 15px; margin-right: 4px; }
  .badge { padding: 3px 9px; border-radius: 999px; font-weight: 600; font-size: 12px; }
  .badge-err { background: rgba(248,113,113,.15); color: var(--danger); border: 1px solid var(--danger); }
  .badge-ok { background: rgba(74,222,128,.15); color: var(--ok); border: 1px solid var(--ok); }
  .basis-pill { display: inline-block; padding: 1px 7px; border-radius: 999px; font-size: 10px; font-weight: 600; margin-left: 6px; vertical-align: middle; }
  .basis-formal { background: rgba(56,189,248,.14); color: var(--accent); border: 1px solid rgba(56,189,248,.45); }
  .basis-lint { background: rgba(251,191,36,.15); color: var(--warn); border: 1px solid rgba(251,191,36,.55); }
  .layout { display: grid; grid-template-columns: 320px 1fr; min-height: calc(100vh - 68px); }
  .sidebar { border-right: 1px solid var(--border); padding: 14px; overflow-y: auto; background: var(--panel-2); }
  .main { padding: 20px 24px; overflow-y: auto; display: flex; flex-direction: column; gap: 18px; }
  .card { background: var(--panel); border: 1px solid var(--border); border-radius: 10px; padding: 14px 16px; }
  .incident-item { padding: 10px 12px; border-radius: 8px; border: 1px solid var(--border); margin-bottom: 10px; cursor: pointer; background: var(--panel); transition: border-color .15s; }
  .incident-item.active { border-color: var(--accent); box-shadow: 0 0 0 1px var(--accent); }
  .incident-code { font-family: var(--mono); font-size: 11px; color: var(--danger); font-weight: 700; }
  .controls { display: flex; gap: 8px; align-items: center; margin-bottom: 10px; flex-wrap: wrap; }
  button { background: var(--panel-2); color: var(--text); border: 1px solid var(--border); padding: 6px 12px; border-radius: 6px; cursor: pointer; font-size: 13px; }
  button:hover { border-color: var(--accent); }
  table { width: 100%; border-collapse: collapse; font-size: 13px; }
  th, td { text-align: left; padding: 7px 10px; border-bottom: 1px solid var(--border); }
  tr.step-row { cursor: pointer; }
  tr.step-row.active { background: rgba(56,189,248,.16); }
  pre.code { font-family: var(--mono); font-size: 12px; line-height: 1.5; background: var(--panel-2); padding: 12px; border-radius: 8px; overflow-x: auto; margin: 0; border: 1px solid var(--border); }
  .code-line { display: block; padding: 0 6px; }
  .code-line.hl { background: rgba(248,113,113,.22); border-left: 3px solid var(--danger); }
  .grid-2 { display: grid; grid-template-columns: 1fr 1fr; gap: 16px; }
  @media (max-width: 960px) { .layout { grid-template-columns: 1fr; } .grid-2 { grid-template-columns: 1fr; } }
  svg { width: 100%; height: 280px; background: var(--panel-2); border-radius: 8px; border: 1px solid var(--border); }
</style>
</head>
<body>
<header>
  <div>
    <h2 style="margin:0;font-size:18px;">ConcBugDetector Report — <span id="crate-name"></span></h2>
    <div style="font-size:12px;color:var(--muted);margin-top:2px;">Modes: <span id="modes"></span> | Confidence: <span id="confidence"></span></div>
  </div>
  <div class="metrics" id="metrics-bar"></div>
</header>
<div class="layout">
  <aside class="sidebar" id="sidebar"></aside>
  <main class="main" id="main"></main>
</div>
<script>
const DATA = __PN_REPORT_DATA__;
let selectedIdx = 0;
let activeStep = 0;

function esc(s) {
  return String(s).replace(/&/g,"&amp;").replace(/</g,"&lt;").replace(/>/g,"&gt;");
}

function init() {
  document.getElementById("crate-name").textContent = DATA.crateName;
  document.getElementById("modes").textContent = DATA.modes;
  document.getElementById("confidence").textContent = DATA.confidence;
  const st = DATA.stats || {};
  const badgeClass = DATA.bugCount > 0 ? "badge-err" : "badge-ok";
  const badgeTxt = DATA.bugCount > 0 ? DATA.bugCount + " Bug(s) Found" : "0 Bugs (OK)";
  const basisSummary = DATA.bugCount > 0
    ? `<span class="metric"><strong>${DATA.formalFindingsCount||0}</strong>formal PN</span>` +
      `<span class="metric"><strong>${DATA.staticLintFindingsCount||0}</strong>static lint</span>`
    : "";
  document.getElementById("metrics-bar").innerHTML =
    `<span class="badge ${badgeClass}">${badgeTxt}</span>` +
    basisSummary +
    `<span class="metric"><strong>${st.states||0}</strong>states</span>` +
    `<span class="metric"><strong>${st.edges||0}</strong>edges</span>` +
    `<span class="metric"><strong>${st.pInvariants||0}</strong>P-invariants</span>` +
    `<span class="metric"><strong>${(st.checkMs||0).toFixed(1)}ms</strong>check</span>`;
  renderSidebar();
  renderMain();
  window.addEventListener("keydown", (e) => {
    if (e.key === "ArrowRight") stepBy(1);
    if (e.key === "ArrowLeft") stepBy(-1);
  });
}

function stepBy(delta) {
  const inc = (DATA.incidents || [])[selectedIdx];
  if (!inc || !inc.steps || inc.steps.length === 0) return;
  activeStep = Math.max(0, Math.min(inc.steps.length - 1, activeStep + delta));
  renderMain();
}

function renderSidebar() {
  const sb = document.getElementById("sidebar");
  if (!DATA.incidents || DATA.incidents.length === 0) {
    sb.innerHTML = `<div class="card"><strong>No issues detected.</strong><p style="font-size:13px;color:var(--muted)">All checked safety &amp; liveness properties held across ${DATA.stats.states||0} reachable states.</p></div>`;
    return;
  }
  sb.innerHTML = DATA.incidents.map((inc, i) => {
    const bCls = inc.verificationBasis === "static_pattern_lint" ? "basis-lint" : "basis-formal";
    const bLbl = inc.verificationBasisLabel || "Formal PN";
    return `<div class="incident-item ${i===selectedIdx?'active':''}" onclick="selectIncident(${i})">` +
      `<div class="incident-code">#${inc.index} · ${esc(inc.code)} (${esc(inc.category)})<span class="basis-pill ${bCls}">${esc(bLbl)}</span></div>` +
      `<div style="font-size:13px;font-weight:600;margin-top:4px">${esc(inc.title)}</div>` +
      `</div>`;
  }).join("");
}

function selectIncident(i) {
  selectedIdx = i;
  activeStep = 0;
  renderSidebar();
  renderMain();
}

function renderCodeSnippet(inc) {
  const step = inc.steps && inc.steps[activeStep];
  const targetFile = (step && step.file) || (inc.spans[0] && inc.spans[0].file);
  const targetLine = (step && step.line > 0 ? step.line : (inc.spans[0] && inc.spans[0].startLine)) || 0;
  if (!targetFile || !DATA.files[targetFile]) {
    return `<pre class="code">Source preview unavailable for this span.</pre>`;
  }
  const lines = DATA.files[targetFile].split("\n");
  const start = Math.max(1, targetLine - 8);
  const end = Math.min(lines.length, targetLine + 8);
  let html = `<div style="font-size:12px;color:var(--muted);margin-bottom:6px">${esc(targetFile)}:${targetLine}</div><pre class="code">`;
  for (let ln = start; ln <= end; ln++) {
    const cls = ln === targetLine ? "code-line hl" : "code-line";
    html += `<span class="${cls}">${String(ln).padStart(4," ")} | ${esc(lines[ln-1])}</span>`;
  }
  return html + "</pre>";
}

function renderSvgNet(inc) {
  const slice = inc.netSlice || { places: [], transitions: [], edges: [] };
  const ps = slice.places || [], ts = slice.transitions || [], es = slice.edges || [];
  const step = inc.steps && inc.steps[activeStep];
  const activeTid = step ? step.transId : -1;
  const h = Math.max(260, Math.max(ps.length, ts.length) * 44 + 40);
  const pPos = {}, tPos = {};
  let svg = `<svg viewBox="0 0 640 ${h}">`;
  ps.forEach((p, i) => {
    const x = 90, y = 32 + i * 40;
    pPos[p.id] = { x, y };
    const fill = p.kind === "wait" ? "#ef4444" : p.kind === "resource" ? "#f59e0b" : "#38bdf8";
    svg += `<circle cx="${x}" cy="${y}" r="12" fill="${fill}" fill-opacity="0.2" stroke="${fill}" stroke-width="2"/>`;
    svg += `<text x="${x+18}" y="${y+4}" fill="currentColor" font-size="11">${esc(p.name.slice(0,22))}</text>`;
  });
  ts.forEach((t, i) => {
    const x = 440, y = 32 + i * 40;
    tPos[t.id] = { x, y };
    const isAct = t.id === activeTid;
    const stroke = isAct ? "#ef4444" : "#64748b";
    const fill = isAct ? "#ef4444" : "#94a3b8";
    svg += `<rect x="${x-14}" y="${y-11}" width="28" height="22" rx="4" fill="${fill}" fill-opacity="${isAct?0.45:0.15}" stroke="${stroke}" stroke-width="${isAct?3:1.5}"/>`;
    svg += `<text x="${x+20}" y="${y+4}" fill="currentColor" font-size="11">${esc(t.label)}</text>`;
  });
  es.forEach((e) => {
    const a = e.fromKind === "p" ? pPos[e.from] : tPos[e.from];
    const b = e.toKind === "p" ? pPos[e.to] : tPos[e.to];
    if (!a || !b) return;
    svg += `<line x1="${a.x}" y1="${a.y}" x2="${b.x}" y2="${b.y}" stroke="#64748b" stroke-opacity="0.5" stroke-width="1.3"/>`;
  });
  return svg + "</svg>";
}

function renderMain() {
  const main = document.getElementById("main");
  const inc = (DATA.incidents || [])[selectedIdx];
  if (!inc) {
    main.innerHTML = `<div class="card"><h3>Verification Summary</h3><p style="color:var(--muted)">No findings reported.</p></div>`;
    return;
  }
  const waitHtml = (inc.waitFor && inc.waitFor.length)
    ? `<div class="card"><strong>Wait-For Dependencies</strong><ul>` +
      inc.waitFor.map(w => `<li>${esc(w.unit)} waits on <code>${esc(w.resource)}</code>${w.holder ? " held by " + esc(w.holder) : ""}</li>`).join("") +
      `</ul></div>`
    : "";
  const stepsHtml = (inc.steps || []).map((st, idx) =>
    `<tr class="step-row ${idx===activeStep?'active':''}" onclick="activeStep=${idx};renderMain()">` +
    `<td>${st.stepNo}${st.isLoopEntry?' ↻':st.contextSwitch?' ⚡':''}</td>` +
    `<td>${esc(st.unitName)}</td><td>${esc(st.description)}</td><td><code>${esc(st.loc)}</code></td></tr>`
  ).join("");
  const bCls = inc.verificationBasis === "static_pattern_lint" ? "basis-lint" : "basis-formal";
  const bLbl = inc.verificationBasisLabel || "Formal PN";
  main.innerHTML =
    `<div class="card">` +
    `<div class="incident-code">${esc(inc.code)} · ${esc(inc.severity)}<span class="basis-pill ${bCls}">${esc(bLbl)}</span></div>` +
    `<h3 style="margin:6px 0">${esc(inc.title)}</h3>` +
    `<p style="margin:6px 0;color:var(--muted)">${esc(inc.summary)}</p>` +
    `<div style="font-size:13px;color:var(--ok)">Hint: ${esc(inc.hint)}</div>` +
    `</div>` +
    waitHtml +
    `<div class="grid-2">` +
    `<div class="card"><div class="controls"><strong>Source Focus</strong>` +
    `<button onclick="stepBy(-1)">◀ Prev</button><button onclick="stepBy(1)">Next ▶</button>` +
    `<span style="font-size:12px;color:var(--muted)">Step ${(inc.steps.length?activeStep+1:0)}/${inc.steps.length} (←/→ keys)</span></div>` +
    renderCodeSnippet(inc) + `</div>` +
    `<div class="card"><strong>Petri-Net Slice</strong><div style="margin-top:8px">${renderSvgNet(inc)}</div></div>` +
    `</div>` +
    `<div class="card"><strong>Counterexample Swimlane (${inc.contextSwitches} context switches, ${inc.elidedNoop} elided)</strong>` +
    `<table><thead><tr><th>#</th><th>Execution Unit</th><th>Action</th><th>Location</th></tr></thead><tbody>${stepsHtml}</tbody></table></div>`;
}

init();
</script>
</body>
</html>
"###;

pub fn write_default_html_if_needed(
    net: &CompiledNet,
    db: &DiagnosticDb,
    graph: &CsrStateGraph,
    report: &CheckReport,
    refined_traces: &[Option<RefinedTrace>],
    cfg: &ReportEmitConfig,
) -> io::Result<()> {
    write_default_html_with_slices(net, db, graph, report, refined_traces, &[], None, cfg)
}

pub fn write_default_html_with_slices(
    net: &CompiledNet,
    db: &DiagnosticDb,
    graph: &CsrStateGraph,
    report: &CheckReport,
    refined_traces: &[Option<RefinedTrace>],
    slice_nets: &[CompiledNet],
    override_stats: Option<SliceAggregateStats>,
    cfg: &ReportEmitConfig,
) -> io::Result<()> {
    let html = render_html_report_with_slices(
        net,
        db,
        graph,
        report,
        refined_traces,
        slice_nets,
        override_stats,
        cfg,
    );
    fs::write(cfg.output_dir.join("report.html"), html)
}
