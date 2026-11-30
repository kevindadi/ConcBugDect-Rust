use std::fmt::Write as _;
use std::fs;
use std::io;
use std::path::Path;

use pn_check::CheckFinding;
use pn_ir::{CompiledNet, DiagnosticDb, NetArcKind, PlaceId, PlaceRoleKind, TransId};
use rustc_hash::{FxHashMap, FxHashSet};

use crate::model::RefinedTrace;

fn dot_escape(s: &str) -> String {
    s.replace('\\', "\\\\")
        .replace('"', "\\\"")
        .replace('\n', "\\n")
}

/// Writes `incident_<idx>_slice.dot` containing only places & transitions along the counterexample
/// trace, the blocked units' immediate frontiers, and their 1-hop resource neighbors.
pub fn write_counterexample_slice_dot(
    net: &CompiledNet,
    _db: &DiagnosticDb,
    finding: &CheckFinding,
    refined: Option<&RefinedTrace>,
    path: &Path,
) -> io::Result<()> {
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

    let blocked_units: FxHashSet<_> = finding.blocked_units.iter().map(|b| b.unit).collect();
    let mut blocked_trans: FxHashSet<TransId> = FxHashSet::default();
    for tm in &net.transitions {
        if let Some(u) = tm.unit
            && blocked_units.contains(&u)
            && !matches!(tm.action, pn_ir::SemanticAction::NoopControl)
        {
            keep_trans.insert(tm.id);
            if matches!(
                tm.action,
                pn_ir::SemanticAction::AcquireEnter { .. }
                    | pn_ir::SemanticAction::WaitWake { .. }
                    | pn_ir::SemanticAction::ChannelSend { .. }
                    | pn_ir::SemanticAction::ChannelRecv { .. }
            ) {
                blocked_trans.insert(tm.id);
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
            for p in &net.places {
                if p.role.resource_id() == Some(res) {
                    keep_places.insert(p.id);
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
        let p = &net.places[pid.index()];
        let (shape, fill, color) = match p.role {
            PlaceRoleKind::ResourcePool(_) => ("doublecircle", "#fef3c7", "#d97706"),
            PlaceRoleKind::ContendWait { .. } | PlaceRoleKind::ParkWait { .. } => {
                ("circle", "#fee2e2", "#dc2626")
            }
            _ => ("circle", "#eff6ff", "#2563eb"),
        };
        let label = if p.initial > 0 {
            format!("{}\\n[init={}]", p.name, p.initial)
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
        let t = &net.transitions[tid.index()];
        let badge = trace_step_of_trans
            .get(&tid)
            .map(|steps| {
                let s: Vec<String> = steps.iter().map(|n| format!("#{n}")).collect();
                format!(" [{}]", s.join(","))
            })
            .unwrap_or_default();
        let (fill, color) = if blocked_trans.contains(&tid) {
            ("#fee2e2", "#dc2626")
        } else if trace_step_of_trans.contains_key(&tid) {
            ("#dcfce7", "#16a34a")
        } else {
            ("#f3f4f6", "#4b5563")
        };
        let label = format!("{}{badge}", t.action.short_verb());
        let _ = writeln!(
            out,
            "  t{} [shape=box, style=filled, fillcolor=\"{}\", color=\"{}\", label=\"{}\"];",
            tid.0,
            fill,
            color,
            dot_escape(&label)
        );
    }

    for arc in &net.arcs {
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
    fs::write(path, out)
}
