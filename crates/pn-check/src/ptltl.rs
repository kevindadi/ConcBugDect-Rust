use pn_ir::TransId;

use crate::ast::{LtlFormula, TraceStep};
use crate::eval_ctx::EvalContext;

/// Collects all subformulas in topological bottom-up order (post-order), returning `(nodes, root_idx)`.
pub fn flatten_ptltl(formula: &LtlFormula) -> Result<(Vec<PtNode>, usize), &'static str> {
    let mut nodes = Vec::new();
    let root = build_rec(formula, &mut nodes)?;
    Ok((nodes, root))
}

#[derive(Debug, Clone)]
pub enum PtNode {
    Atom(crate::ast::AtomPred),
    Not(usize),
    And(usize, usize),
    Or(usize, usize),
    Implies(usize, usize),
    Yesterday(usize),
    Once(usize),
    Historically(usize),
    Since(usize, usize),
}

fn build_rec(f: &LtlFormula, nodes: &mut Vec<PtNode>) -> Result<usize, &'static str> {
    let node = match f {
        LtlFormula::Atom(a) => PtNode::Atom(a.clone()),
        LtlFormula::Not(x) => PtNode::Not(build_rec(x, nodes)?),
        LtlFormula::And(a, b) => PtNode::And(build_rec(a, nodes)?, build_rec(b, nodes)?),
        LtlFormula::Or(a, b) => PtNode::Or(build_rec(a, nodes)?, build_rec(b, nodes)?),
        LtlFormula::Implies(a, b) => {
            PtNode::Implies(build_rec(a, nodes)?, build_rec(b, nodes)?)
        }
        LtlFormula::Y(x) => PtNode::Yesterday(build_rec(x, nodes)?),
        LtlFormula::O(x) => PtNode::Once(build_rec(x, nodes)?),
        LtlFormula::H(x) => PtNode::Historically(build_rec(x, nodes)?),
        LtlFormula::S(a, b) => PtNode::Since(build_rec(a, nodes)?, build_rec(b, nodes)?),
        LtlFormula::X(_)
        | LtlFormula::F(_)
        | LtlFormula::G(_)
        | LtlFormula::U(_, _)
        | LtlFormula::R(_, _)
        | LtlFormula::W(_, _) => {
            return Err("future LTL operators are not allowed inside past-only ptLTL monitor");
        }
    };
    let idx = nodes.len();
    nodes.push(node);
    Ok(idx)
}

/// Bit-packed `O(1)` per-step past-time LTL monitor (`now` and `prev` u64 bitmasks up to 64 subformulas).
#[derive(Debug, Clone)]
pub struct PtLtlMonitor {
    nodes: Vec<PtNode>,
    root: usize,
    prev_mask: u64,
    now_mask: u64,
    initialized: bool,
}

impl PtLtlMonitor {
    pub fn compile(formula: &LtlFormula) -> Result<Self, &'static str> {
        let (nodes, root) = flatten_ptltl(formula)?;
        if nodes.len() > 64 {
            return Err("ptLTL formula exceeds 64 subformulas");
        }
        Ok(Self {
            nodes,
            root,
            prev_mask: 0,
            now_mask: 0,
            initialized: false,
        })
    }

    pub fn step(&mut self, ctx: &EvalContext<'_>, state: u32, fired_trans: Option<TransId>) -> bool {
        let mut mask = 0u64;
        for (i, node) in self.nodes.iter().enumerate() {
            let val = match node {
                PtNode::Atom(a) => ctx.eval_atom_at_step(a, state, fired_trans),
                PtNode::Not(x) => ((mask >> x) & 1) == 0,
                PtNode::And(a, b) => ((mask >> a) & 1) == 1 && ((mask >> b) & 1) == 1,
                PtNode::Or(a, b) => ((mask >> a) & 1) == 1 || ((mask >> b) & 1) == 1,
                PtNode::Implies(a, b) => ((mask >> a) & 1) == 0 || ((mask >> b) & 1) == 1,
                PtNode::Yesterday(x) => self.initialized && ((self.prev_mask >> x) & 1) == 1,
                PtNode::Once(x) => {
                    let cur = ((mask >> x) & 1) == 1;
                    let prev_once = self.initialized && ((self.prev_mask >> i) & 1) == 1;
                    cur || prev_once
                }
                PtNode::Historically(x) => {
                    let cur = ((mask >> x) & 1) == 1;
                    let prev_hist = !self.initialized || ((self.prev_mask >> i) & 1) == 1;
                    cur && prev_hist
                }
                PtNode::Since(a, b) => {
                    let va = ((mask >> a) & 1) == 1;
                    let vb = ((mask >> b) & 1) == 1;
                    let prev_s = self.initialized && ((self.prev_mask >> i) & 1) == 1;
                    vb || (va && prev_s)
                }
            };
            if val {
                mask |= 1u64 << i;
            }
        }
        self.prev_mask = mask;
        self.now_mask = mask;
        self.initialized = true;
        ((mask >> self.root) & 1) == 1
    }
}

/// Evaluates `G(past_formula)` exhaustively across all reachable `(state, pt_monitor_mask)` pairs
/// in `CsrStateGraph`. Useful when the formula is `G(pt_body)` or a pure past formula checked on traces.
pub fn check_globally_past(
    ctx: &EvalContext<'_>,
    past_body: &LtlFormula,
) -> Result<Option<crate::ast::WitnessTrace>, &'static str> {
    let template = PtLtlMonitor::compile(past_body)?;
    if ctx.num_states == 0 {
        return Ok(None);
    }

    // BFS over product (state, prev_mask)
    use rustc_hash::FxHashSet;
    use std::collections::VecDeque;

    let mut visited: FxHashSet<(u32, u64)> = FxHashSet::default();
    let mut parent: rustc_hash::FxHashMap<(u32, u64), ((u32, u64), TransId)> =
        rustc_hash::FxHashMap::default();
    let mut q = VecDeque::new();

    // Step initial state 0 with None transition
    let mut m0 = template.clone();
    if !m0.step(ctx, ctx.graph.initial, None) {
        return Ok(Some(crate::ast::WitnessTrace::finite(
            Vec::new(),
            ctx.graph.initial,
            "past-time invariant violated at initial state",
        )));
    }
    let start_key = (ctx.graph.initial, m0.now_mask);
    visited.insert(start_key);
    q.push_back(start_key);

    while let Some((s, prev_mask)) = q.pop_front() {
        for (d, tid) in ctx.graph.out_edges(s) {
            let mut m = template.clone();
            m.prev_mask = prev_mask;
            m.initialized = true;
            if !m.step(ctx, d, Some(tid)) {
                // Reconstruct shortest trace to (s, prev_mask) + (s, tid, d)
                let mut steps = Vec::new();
                steps.push(TraceStep {
                    from_state: s,
                    trans: tid,
                    to_state: d,
                });
                let mut cur = (s, prev_mask);
                while let Some(&(prev_key, ptid)) = parent.get(&cur) {
                    steps.push(TraceStep {
                        from_state: prev_key.0,
                        trans: ptid,
                        to_state: cur.0,
                    });
                    cur = prev_key;
                }
                steps.reverse();
                return Ok(Some(crate::ast::WitnessTrace::finite(
                    steps,
                    d,
                    "past-time invariant G(...) violated",
                )));
            }
            let nk = (d, m.now_mask);
            if visited.insert(nk) {
                parent.insert(nk, ((s, prev_mask), tid));
                q.push_back(nk);
            }
        }
    }
    Ok(None)
}

#[cfg(test)]
mod tests {
    use super::*;
    use pn_engine::{ExploreConfig, explore};
    use pn_ir::{DiagnosticDb, ExecUnitKind, NetBuilder, PlaceRoleKind, SemanticAction, SourceAnchorId};

    #[test]
    fn ptltl_unlock_requires_once_lock_catches_violation() {
        let mut db = DiagnosticDb::new();
        let s0 = db.intern("t0");
        let u0 = db.add_exec_unit(ExecUnitKind::OsThread, "t0".into(), s0, SourceAnchorId::NONE);
        let res = db.add_resource("mtx".into(), None, pn_ir::ResourceKind::SyncMutex, SourceAnchorId::NONE, 1, 1);
        let mut b = NetBuilder::new();
        let p0 = b.add_place("p0".into(), PlaceRoleKind::Control(u0), 1, None, SourceAnchorId::NONE);
        let p1 = b.add_place("p1".into(), PlaceRoleKind::FuncEnd(u0), 0, None, SourceAnchorId::NONE);
        let p_mtx = b.add_place("mtx".into(), PlaceRoleKind::ResourcePool(res), 1, Some(1), SourceAnchorId::NONE);
        let t_unlock = b.add_transition(
            "t_unlock".into(),
            Some(u0),
            SemanticAction::Release {
                unit: u0,
                res,
                is_write: true,
                is_cleanup: false,
            },
            SourceAnchorId::NONE,
        );
        b.add_input(p0, t_unlock, 1);
        b.add_output(t_unlock, p1, 1);
        b.add_output(t_unlock, p_mtx, 1);

        let net = b.build();
        let graph = explore(&net, &ExploreConfig::default(), &[]);
        let ctx = EvalContext::new(&net, &db, &graph);

        let prop = LtlFormula::Implies(
            Box::new(LtlFormula::Atom(crate::ast::AtomPred::Fired(
                crate::ast::TransFilter::Verb("unlock".into()),
            ))),
            Box::new(LtlFormula::O(Box::new(LtlFormula::Atom(
                crate::ast::AtomPred::Fired(crate::ast::TransFilter::Verb("lock".into())),
            )))),
        );
        let witness = check_globally_past(&ctx, &prop).unwrap();
        assert!(witness.is_some());
    }
}
