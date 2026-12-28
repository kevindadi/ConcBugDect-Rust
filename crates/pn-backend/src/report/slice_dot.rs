//! Counterexample Petri-net slice renderer in Graphviz DOT format (`incident_<k>_slice.dot`).
//!
//! # Slice Construction & Visual Semantics
//! Rather than dumping the entire whole-program Petri net, this module projects the net
//! down to the subgraph relevant to one finding:
//! - Every transition that fired along the finding's [`RefinedTrace`] (colored **green**
//!   and annotated with 1-based step badges `[#1,#4]`).
//! - Non-`NoopControl` transitions belonging to blocked execution units; transitions that
//!   did **not** already fire in the trace and match a unit's blocking wait condition are
//!   highlighted **red** so already-succeeded acquisitions are never mislabeled as blocked.
//! - All incident places (including `BroadcastTo` targets) and 1-hop resource places
//!   associated with `blocked_units[*].waiting_on`.
//!
//! Labels are normalized by stripping CR (`\r`) and escaping backslashes, quotes, and
//! actual newlines (`\n` -> DOT `\n`) so Graphviz renders multi-line labels cleanly.

use std::fmt::Write as _;
use std::fs;
use std::io;
use std::path::Path;

use crate::check::CheckFinding;
use crate::ir::{
    CompiledNet, DiagnosticDb, ExecUnitId, NetArcKind, PlaceId, PlaceRoleKind, ResourceId,
    SemanticAction, TransId,
};
use rustc_hash::{FxHashMap, FxHashSet};

use crate::report::model::RefinedTrace;

/// Escapes a string for inclusion inside a double-quoted Graphviz DOT label.
///
/// Strips `\r` (CRLF normalization on Windows) and converts actual newline characters
/// (`\n`) into Graphviz `\n` line breaks without double-escaping.
fn dot_escape(s: &str) -> String {
    s.replace('\r', "")
        .replace('\\', "\\\\")
        .replace('"', "\\\"")
        .replace('\n', "\\n")
}

/// Returns `true` when `action` represents a potentially blocking synchronization operation.
fn is_blocking_sync_action(action: &SemanticAction) -> bool {
    matches!(
        action,
        SemanticAction::AcquireEnter { .. }
            | SemanticAction::WaitWake { .. }
            | SemanticAction::ChannelSend { .. }
            | SemanticAction::ChannelRecv { .. }
            | SemanticAction::BarrierArrive { .. }
            | SemanticAction::Join { .. }
    )
}

/// Renders a Graphviz DOT counterexample slice for `finding` into a string.
pub fn render_counterexample_slice_dot(
    net: &CompiledNet,
    _db: &DiagnosticDb,
    finding: &CheckFinding,
    refined: Option<&RefinedTrace>,
) -> String {
    let mut keep_trans: FxHashSet<TransId> = FxHashSet::default();
    let mut trace_step_of_trans: FxHashMap<TransId, Vec<usize>> = FxHashMap::default();
    if let Some(tr) = refined {
        for st in &tr.steps {
            keep_trans.insert(st.trans);
            trace_step_of_trans
                .entry(st.trans)
                .or_default()
                .push(st.step_no);
        }
    }

    // Track each blocked execution unit's waited resource(s) so we only mark matching
    // non-fired blocking transitions as red, never already-succeeded trace acquisitions.
    let mut blocked_waits: FxHashMap<ExecUnitId, Vec<Option<ResourceId>>> = FxHashMap::default();
    for b in &finding.blocked_units {
        blocked_waits.entry(b.unit).or_default().push(b.waiting_on);
    }

    let mut blocked_trans: FxHashSet<TransId> = FxHashSet::default();
    for tm in net.transitions() {
        let tid = TransId(tm.id.index() as u32);
        if let Some(u) = tm.label.unit
            && let Some(waits) = blocked_waits.get(&u)
            && !matches!(tm.label.action, SemanticAction::NoopControl)
        {
            keep_trans.insert(tid);
            if !trace_step_of_trans.contains_key(&tid) && is_blocking_sync_action(&tm.label.action) {
                let action_res = tm.label.action.resource();
                let matches_wait = waits
                    .iter()
                    .any(|w| w.is_none() || *w == action_res);
                if matches_wait {
                    blocked_trans.insert(tid);
                }
            }
        }
    }

    let mut keep_places: FxHashSet<PlaceId> = FxHashSet::default();
    for &tid in &keep_trans {
        for arc in net.arcs_of_trans(tid) {
            keep_places.insert(arc.place);
            if let NetArcKind::BroadcastTo(dst) = arc.kind {
                keep_places.insert(dst);
            }
        }
    }
    for b in &finding.blocked_units {
        if let Some(res) = b.waiting_on {
            for p in net.places() {
                if p.label.role.resource_id() == Some(res) {
                    keep_places.insert(PlaceId(p.id.index() as u32));
                }
            }
        }
    }

    let mut out = String::from("digraph IncidentSlice {\n");
    out.push_str("  rankdir=LR;\n");
    out.push_str("  graph [fontname=\"Inter,Helvetica,sans-serif\", bgcolor=\"#ffffff\"];\n");
    out.push_str("  node [fontname=\"Inter,Helvetica,sans-serif\", fontsize=11];\n");
    out.push_str("  edge [fontname=\"Inter,Helvetica,sans-serif\", fontsize=10];\n");
    let _ = writeln!(out, "  label=\"{}\";", dot_escape(&finding.title));

    let mut sorted_places: Vec<PlaceId> = keep_places.iter().copied().collect();
    sorted_places.sort_by_key(|p| p.0);
    for pid in sorted_places {
        let p = &net.places()[pid.index()];
        let init = net.place_initial(pid);
        let (shape, fill, color) = match p.label.role {
            PlaceRoleKind::ResourcePool(_) => ("doublecircle", "#fef3c7", "#d97706"),
            PlaceRoleKind::ContendWait { .. } | PlaceRoleKind::ParkWait { .. } => {
                ("circle", "#fee2e2", "#dc2626")
            }
            _ => ("circle", "#eff6ff", "#2563eb"),
        };
        let label = if init > 0 {
            format!("{}\n[init={}]", p.name, init)
        } else {
            p.name.clone()
        };
        let _ = writeln!(
            out,
            "  p{} [shape={}, style=filled, fillcolor=\"{}\", color=\"{}\", label=\"{}\"];",
            pid.0,
            shape,
            fill,
            color,
            dot_escape(&label)
        );
    }

    let mut sorted_trans: Vec<TransId> = keep_trans.iter().copied().collect();
    sorted_trans.sort_by_key(|t| t.0);
    for tid in sorted_trans {
        let t = &net.transitions()[tid.index()];
        let badge = trace_step_of_trans
            .get(&tid)
            .map(|steps| {
                let s: Vec<String> = steps.iter().map(|n| format!("#{n}")).collect();
                format!(" [{}]", s.join(","))
            })
            .unwrap_or_default();
        // Fired counterexample steps take priority (green) over blocked frontier steps (red).
        let (fill, color) = if trace_step_of_trans.contains_key(&tid) {
            ("#dcfce7", "#16a34a")
        } else if blocked_trans.contains(&tid) {
            ("#fee2e2", "#dc2626")
        } else {
            ("#f3f4f6", "#4b5563")
        };
        let label = format!("{}{badge}", t.label.action.short_verb());
        let _ = writeln!(
            out,
            "  t{} [shape=box, style=filled, fillcolor=\"{}\", color=\"{}\", label=\"{}\"];",
            tid.0,
            fill,
            color,
            dot_escape(&label)
        );
    }

    for arc in net.all_arcs() {
        if !keep_trans.contains(&arc.trans) || !keep_places.contains(&arc.place) {
            continue;
        }
        match arc.kind {
            NetArcKind::Input(w) => {
                let lbl = if w > 1 { format!("{w}") } else { String::new() };
                let _ = writeln!(out, "  p{} -> t{} [label=\"{}\"];", arc.place.0, arc.trans.0, lbl);
            }
            NetArcKind::Output(w) => {
                let lbl = if w > 1 { format!("{w}") } else { String::new() };
                let _ = writeln!(out, "  t{} -> p{} [label=\"{}\"];", arc.trans.0, arc.place.0, lbl);
            }
            NetArcKind::Read(w) => {
                let _ = writeln!(
                    out,
                    "  p{} -> t{} [style=dashed, arrowhead=none, label=\"read({w})\"];",
                    arc.place.0, arc.trans.0
                );
            }
            NetArcKind::Inhibitor(w) => {
                let _ = writeln!(
                    out,
                    "  p{} -> t{} [arrowhead=odot, color=\"#dc2626\", label=\"inhib({w})\"];",
                    arc.place.0, arc.trans.0
                );
            }
            NetArcKind::Reset => {
                let _ = writeln!(
                    out,
                    "  p{} -> t{} [style=dotted, color=\"#9333ea\", label=\"reset\"];",
                    arc.place.0, arc.trans.0
                );
            }
            NetArcKind::BroadcastTo(dst) => {
                let _ = writeln!(
                    out,
                    "  p{} -> t{} [style=bold, color=\"#0284c7\", label=\"broadcast\"];",
                    arc.place.0, arc.trans.0
                );
                let _ = writeln!(
                    out,
                    "  t{} -> p{} [style=bold, color=\"#0284c7\"];",
                    arc.trans.0, dst.0
                );
            }
        }
    }

    out.push_str("}\n");
    out
}

/// Writes `incident_<idx>_slice.dot` containing only places & transitions along the counterexample
/// trace, the blocked units' immediate frontiers, and their 1-hop resource neighbors.
pub fn write_counterexample_slice_dot(
    net: &CompiledNet,
    db: &DiagnosticDb,
    finding: &CheckFinding,
    refined: Option<&RefinedTrace>,
    path: &Path,
) -> io::Result<()> {
    let out = render_counterexample_slice_dot(net, db, finding, refined);
    fs::write(path, out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::report::model::RefinedStep;
    use crate::check::{BlockedUnitSnapshot, FindingKind, Severity};
    use crate::ir::{ExecUnitKind, NetBuilder, ResourceKind, SourceAnchorId};

    #[test]
    fn dot_escape_strips_cr_and_emits_single_newline_escape() {
        assert_eq!(dot_escape("line1\r\nline2\n\"q\"\\x"), "line1\\nline2\\n\\\"q\\\"\\\\x");
    }

    #[test]
    fn slice_dot_formats_init_newline_and_colors_fired_green_over_blocked_red() {
        let mut db = DiagnosticDb::new();
        let f0 = db.intern("t0");
        let f1 = db.intern("t1");
        let u0 = db.add_exec_unit(ExecUnitKind::MainThread, "t0".into(), f0, SourceAnchorId::NONE);
        let u1 = db.add_exec_unit(ExecUnitKind::OsThread, "t1".into(), f1, SourceAnchorId::NONE);
        let m1 = db.add_resource("m1".into(), None, ResourceKind::SyncMutex, SourceAnchorId::NONE, 1, 1);
        let m2 = db.add_resource("m2".into(), None, ResourceKind::SyncMutex, SourceAnchorId::NONE, 1, 1);

        let mut b = NetBuilder::new();
        let p0a = b.add_place("p0a".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let p0b = b.add_place("p0b".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let p0e = b.add_place("p0e".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);
        let pm1 = b.add_place("m1".into(), PlaceRoleKind::ResourcePool(m1), 1, Some(1), SourceAnchorId::NONE);
        let pm2 = b.add_place("m2".into(), PlaceRoleKind::ResourcePool(m2), 1, Some(1), SourceAnchorId::NONE);

        let t_fired = b.add_transition(
            "t0_acq_m1".into(),
            Some(u0),
            SemanticAction::AcquireEnter { unit: u0, res: m1, is_write: true },
            SourceAnchorId::NONE,
        );
        b.add_input(p0a, t_fired, 1);
        b.add_input(pm1, t_fired, 1);
        b.add_output(t_fired, p0b, 1);

        let t_blocked = b.add_transition(
            "t0_acq_m2".into(),
            Some(u0),
            SemanticAction::AcquireEnter { unit: u0, res: m2, is_write: true },
            SourceAnchorId::NONE,
        );
        b.add_input(p0b, t_blocked, 1);
        b.add_input(pm2, t_blocked, 1);
        b.add_output(t_blocked, p0e, 1);

        let net = b.build();
        let finding = CheckFinding {
            kind: FindingKind::GlobalDeadlock,
            severity: Severity::Error,
            title: "Deadlock\r\nAB-BA".into(),
            summary: "summary".into(),
            hint: "hint".into(),
            spans: Vec::new(),
            blocked_units: vec![BlockedUnitSnapshot {
                unit: u0,
                waiting_on: Some(m2),
                holding: vec![m1],
                anchor: SourceAnchorId::NONE,
            }],
            trace: None,
        };
        let refined = RefinedTrace {
            steps: vec![RefinedStep {
                step_no: 1,
                from_state: 0,
                to_state: 1,
                trans: t_fired,
                unit: Some(u0),
                unit_name: "T0 (t0)".into(),
                verb: "lock".into(),
                description: "acquired `m1`".into(),
                anchor: SourceAnchorId::NONE,
                formatted_loc: "t0_acq_m1".into(),
                context_switch: false,
                is_loop_entry: false,
            }],
            elided_noop_count: 0,
            context_switches: 0,
            lasso_loop_start: None,
            wait_for_cycle: Vec::new(),
            note: String::new(),
        };

        let dot = render_counterexample_slice_dot(&net, &db, &finding, Some(&refined));
        // Must emit single-escaped Graphviz newline `\n[init=1]`, never double-escaped `\\n[init=1]`.
        assert!(dot.contains("m1\\n[init=1]"), "expected Graphviz newline in place label:\n{dot}");
        assert!(!dot.contains("\\\\n[init="), "must not double-escape \\n in DOT:\n{dot}");
        assert!(!dot.contains('\r'), "must strip CR characters from DOT labels:\n{dot}");
        // Fired transition t0 (`[#1]`) MUST be green, while un-fired waiting transition t1 MUST be red.
        let fired_line = dot
            .lines()
            .find(|l| l.trim_start().starts_with(&format!("t{} ", t_fired.0)))
            .expect("fired transition line");
        assert!(
            fired_line.contains("#dcfce7") && fired_line.contains("#16a34a"),
            "already-succeeded trace step must be green, got: {fired_line}"
        );
        let blocked_line = dot
            .lines()
            .find(|l| l.trim_start().starts_with(&format!("t{} ", t_blocked.0)))
            .expect("blocked transition line");
        assert!(
            blocked_line.contains("#fee2e2") && blocked_line.contains("#dc2626"),
            "blocked waiting transition must be red, got: {blocked_line}"
        );
        let _ = u1;
    }
}
