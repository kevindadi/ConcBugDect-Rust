//! Graphviz DOT visualization for Rust MIR control-flow graphs (`--viz-mir`).
//!
//! # Key Invariants
//! - Each non-cleanup, non-empty-unreachable basic block is rendered as a single DOT
//!   node whose label lines are escaped exactly once (no double-escaping of `\n` or `\"`).
//! - `SwitchInt` terminators emit edges for both explicit discriminant values and the
//!   `otherwise()` default branch, and `Drop` terminators emit explicit `drop` edges to
//!   their continuation target rather than synthetic dangling `end_*` nodes.

use rustc_hir::def_id::DefId;
use rustc_middle::mir::{Body, Statement, Terminator, TerminatorKind};
use rustc_middle::ty::TyCtxt;
use std::fmt::Write;
use std::fs;
use std::path::Path;

pub fn write_mir_dot<'tcx, P: AsRef<Path>>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    body: &Body<'tcx>,
    path: P,
) -> std::io::Result<()> {
    if let Some(parent) = path.as_ref().parent() {
        fs::create_dir_all(parent)?;
    }

    let dot = generate_mir_dot(tcx, def_id, body);
    fs::write(path, dot)?;
    Ok(())
}

/// Format a multi-line DOT label from raw unescaped lines, escaping each line
/// once and joining with Graphviz's `\n` line break separator.
fn format_dot_lines(lines: &[String]) -> String {
    lines
        .iter()
        .map(|line| escape_label(line))
        .collect::<Vec<_>>()
        .join("\\n")
}

/// Emit a Graphviz DOT representation of MIR.
fn generate_mir_dot<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId, body: &Body<'tcx>) -> String {
    let fn_name = tcx.def_path_str(def_id);
    let mut dot = String::new();

    let _ = writeln!(&mut dot, "digraph MIR_{} {{", sanitize_name(&fn_name));
    let _ = writeln!(&mut dot, "    rankdir=TB;");
    let _ = writeln!(&mut dot, "    node [fontname=\"Helvetica\", fontsize=10];");
    let _ = writeln!(&mut dot, "    edge [fontname=\"Helvetica\", fontsize=9];");

    let is_emitted_bb = |bb_idx: rustc_middle::mir::BasicBlock| -> bool {
        let bb = &body.basic_blocks[bb_idx];
        !bb.is_cleanup && !bb.is_empty_unreachable()
    };

    // Emit basic-block nodes.
    for (bb_idx, bb) in body.basic_blocks.iter_enumerated() {
        if !is_emitted_bb(bb_idx) {
            continue;
        }

        let node_id = format!("bb{}", bb_idx.index());
        let mut label_lines = vec![format!("BB{}", bb_idx.index())];

        if !bb.statements.is_empty() {
            for (idx, stmt) in bb.statements.iter().enumerate() {
                if idx < 3 {
                    label_lines.push(format_statement(stmt));
                } else if idx == 3 {
                    label_lines.push("...".to_string());
                    break;
                }
            }
        }

        label_lines.push("---".to_string());
        label_lines.push(format_terminator(&bb.terminator));

        let shape = if bb_idx.index() == 0 {
            "ellipse"
        } else {
            "box"
        };

        let fillcolor = if bb.is_cleanup { "#ffcccc" } else { "#e3f2fd" };

        let _ = writeln!(
            &mut dot,
            "    {} [label=\"{}\", shape={}, style=filled, fillcolor=\"{}\"];",
            node_id,
            format_dot_lines(&label_lines),
            shape,
            fillcolor
        );
    }

    for (bb_idx, bb) in body.basic_blocks.iter_enumerated() {
        if !is_emitted_bb(bb_idx) {
            continue;
        }

        let from_id = format!("bb{}", bb_idx.index());

        let term = &bb.terminator;
        match &term.kind {
            TerminatorKind::Goto { target, .. } => {
                if is_emitted_bb(*target) {
                    let _ = writeln!(&mut dot, "    {} -> bb{};", from_id, target.index());
                }
            }
            TerminatorKind::SwitchInt { targets, .. } => {
                for (value, target) in targets.iter() {
                    if !is_emitted_bb(target) {
                        continue;
                    }
                    let label = format!("{value:?}");
                    let _ = writeln!(
                        &mut dot,
                        "    {} -> bb{} [label=\"{}\"];",
                        from_id,
                        target.index(),
                        escape_label(&label)
                    );
                }
                let otherwise_bb = targets.otherwise();
                if is_emitted_bb(otherwise_bb) {
                    let _ = writeln!(
                        &mut dot,
                        "    {} -> bb{} [label=\"otherwise\"];",
                        from_id,
                        otherwise_bb.index()
                    );
                }
            }
            TerminatorKind::Call { target, .. } => {
                if let Some(target_bb) = target
                    && is_emitted_bb(*target_bb)
                {
                    let _ = writeln!(
                        &mut dot,
                        "    {} -> bb{} [label=\"call\"];",
                        from_id,
                        target_bb.index()
                    );
                }
            }
            TerminatorKind::Drop { target, .. } => {
                if is_emitted_bb(*target) {
                    let _ = writeln!(
                        &mut dot,
                        "    {} -> bb{} [label=\"drop\"];",
                        from_id,
                        target.index()
                    );
                }
            }
            TerminatorKind::Return => {
                let _ = writeln!(&mut dot, "    {} -> return [label=\"return\"];", from_id);
            }
            TerminatorKind::Assert { target, .. } => {
                if is_emitted_bb(*target) {
                    let _ = writeln!(
                        &mut dot,
                        "    {} -> bb{} [label=\"assert\"];",
                        from_id,
                        target.index()
                    );
                }
            }
            _ => {
                let label = format!("{:?}", term.kind);
                let _ = writeln!(
                    &mut dot,
                    "    {} -> end_{} [label=\"{}\"];",
                    from_id,
                    bb_idx.index(),
                    escape_label(&label)
                );
            }
        }
    }

    let _ = writeln!(&mut dot, "}}");
    dot
}

fn format_statement(stmt: &Statement<'_>) -> String {
    match &stmt.kind {
        rustc_middle::mir::StatementKind::Assign(assign) => {
            let (place, rvalue) = &**assign;
            format!("{:?} = {:?}", place, rvalue)
        }
        rustc_middle::mir::StatementKind::FakeRead(..) => "FakeRead".to_string(),
        rustc_middle::mir::StatementKind::SetDiscriminant { .. } => "SetDiscriminant".to_string(),
        rustc_middle::mir::StatementKind::StorageLive(..) => "StorageLive".to_string(),
        rustc_middle::mir::StatementKind::StorageDead(..) => "StorageDead".to_string(),
        // rustc_middle::mir::StatementKind::Retag(.., _) => "Retag".to_string(),
        rustc_middle::mir::StatementKind::PlaceMention(..) => "PlaceMention".to_string(),
        rustc_middle::mir::StatementKind::AscribeUserType(..) => "AscribeUserType".to_string(),
        rustc_middle::mir::StatementKind::Coverage(..) => "Coverage".to_string(),
        rustc_middle::mir::StatementKind::Intrinsic(..) => "Intrinsic".to_string(),
        rustc_middle::mir::StatementKind::ConstEvalCounter => "ConstEvalCounter".to_string(),
        rustc_middle::mir::StatementKind::Nop => "Nop".to_string(),
        _ => format!("{:?}", stmt.kind),
    }
}

fn format_terminator(term: &Terminator<'_>) -> String {
    match &term.kind {
        TerminatorKind::Goto { target, .. } => format!("goto BB{}", target.index()),
        TerminatorKind::SwitchInt { targets, .. } => {
            format!("switch ({} targets)", targets.all_targets().len())
        }
        TerminatorKind::Call { .. } => "call".to_string(),
        TerminatorKind::Return => "return".to_string(),
        TerminatorKind::Assert { .. } => "assert".to_string(),
        TerminatorKind::Drop { .. } => "drop".to_string(),
        TerminatorKind::Unreachable => "unreachable".to_string(),
        _ => format!("{:?}", term.kind),
    }
}

fn escape_label(s: &str) -> String {
    s.replace('\\', "\\\\")
        .replace('"', "\\\"")
        .replace('\n', "\\n")
        .replace('\r', "")
        .replace('{', "\\{")
        .replace('}', "\\}")
        .replace('<', "\\<")
        .replace('>', "\\>")
}

fn sanitize_name(name: &str) -> String {
    name.replace('-', "_")
        .replace(':', "_")
        .replace('.', "_")
        .replace('/', "_")
        .replace(' ', "_")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn format_dot_lines_escapes_once_without_double_escaping_newlines() {
        let lines = vec![
            "BB0".to_string(),
            "_1 = \"hi\"".to_string(),
            "---".to_string(),
            "goto BB1".to_string(),
        ];
        let label = format_dot_lines(&lines);
        assert_eq!(label, "BB0\\n_1 = \\\"hi\\\"\\n---\\ngoto BB1");
        assert!(
            !label.contains("\\\\n"),
            "DOT line breaks must not be double-escaped: {label}"
        );
    }
}
