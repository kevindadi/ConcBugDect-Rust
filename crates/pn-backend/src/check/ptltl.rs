//! Bit-packed past-time Linear Temporal Logic (ptLTL) monitor and `G(past_body)` checker.
//!
//! # SE-LTL Step Alignment
//! [`check_globally_past`] serves both direct past-time invariant verification (such as
//! `PN030` `unlock -> O(lock)`) and the fairness-free `G(past_only)` fast path inside
//! [`crate::check::ltl::check_ltl`]. To guarantee 100% semantic equivalence with the Generalized
//! Büchi Automaton (GBA) checker on all state+edge formulas:
//! - Every step evaluates `(pre_state, outgoing_trans)` — pairing the source state `s` with
//!   the outgoing transition `Some(tid)` leaving `s`.
//! - Non-truncated sink states (`out_degree(s) == 0 && !is_truncated_frontier(s)`) take an
//!   implicit stuttering step `(s, None)` so infinite-trace past operators (`Y`, `O`, `H`,
//!   `S`) and edge predicates (`fired`, `stepped`) behave identically to `ltl::check_ltl`.
//! - Truncated frontier states with `out_degree(s) == 0` do **not** invent a fake `(s, None)`
//!   stutter step.

use std::collections::VecDeque;

use crate::ir::TransId;
use rustc_hash::{FxHashMap, FxHashSet};

use crate::check::ast::{LtlFormula, TraceStep, WitnessTrace};
use crate::check::eval_ctx::EvalContext;

/// Collects all subformulas in topological bottom-up order (post-order), returning `(nodes, root_idx)`.
pub fn flatten_ptltl(formula: &LtlFormula) -> Result<(Vec<PtNode>, usize), &'static str> {
    let mut nodes = Vec::new();
    let root = build_rec(formula, &mut nodes)?;
    Ok((nodes, root))
}

#[derive(Debug, Clone)]
pub enum PtNode {
    Atom(crate::check::ast::AtomPred),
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

/// Evaluates `G(past_formula)` exhaustively across all reachable `(state, prev_monitor_mask)`
/// product states in `CsrStateGraph` using SE-LTL `(pre_state, outgoing_trans)` step
/// semantics with non-truncated sink stuttering `(s, None)`.
pub fn check_globally_past(
    ctx: &EvalContext<'_>,
    past_body: &LtlFormula,
) -> Result<Option<WitnessTrace>, &'static str> {
    let template = PtLtlMonitor::compile(past_body)?;
    if ctx.num_states == 0 {
        return Ok(None);
    }

    // Product BFS state: `(state, prev_mask)`, where `None` denotes step 0 (before any step
    // has updated the monitor) and `Some(mask)` holds the monitor bitmask from the preceding step.
    type Key = (u32, Option<u64>);
    let mut visited: FxHashSet<Key> = FxHashSet::default();
    let mut parent: FxHashMap<Key, (Key, Option<TransId>)> = FxHashMap::default();
    let mut q: VecDeque<Key> = VecDeque::new();

    let start_key: Key = (ctx.graph.initial, None);
    visited.insert(start_key);
    q.push_back(start_key);

    while let Some(key) = q.pop_front() {
        let (s, prev_mask) = key;
        let mut model_steps: Vec<(u32, Option<TransId>)> = ctx
            .graph
            .out_edges(s)
            .map(|(d, tid)| (d, Some(tid)))
            .collect();
        if model_steps.is_empty() && !ctx.graph.is_truncated_frontier(s) {
            model_steps.push((s, None));
        }

        for (d, opt_tid) in model_steps {
            let mut m = template.clone();
            if let Some(pm) = prev_mask {
                m.prev_mask = pm;
                m.initialized = true;
            }
            // Evaluate at `(pre_state, outgoing_trans)` — matching `ltl::check_ltl`.
            if !m.step(ctx, s, opt_tid) {
                let mut steps = Vec::new();
                if let Some(tid) = opt_tid {
                    steps.push(TraceStep {
                        from_state: s,
                        trans: tid,
                        to_state: d,
                    });
                }
                let mut cur = key;
                while let Some(&(prev_key, ptid)) = parent.get(&cur) {
                    if let Some(t) = ptid {
                        steps.push(TraceStep {
                            from_state: prev_key.0,
                            trans: t,
                            to_state: cur.0,
                        });
                    }
                    cur = prev_key;
                }
                steps.reverse();
                let terminal = if opt_tid.is_some() { d } else { s };
                let note = if prev_mask.is_none() && steps.is_empty() {
                    "past-time invariant violated at initial state"
                } else {
                    "past-time invariant G(...) violated"
                };
                return Ok(Some(WitnessTrace::finite(steps, terminal, note)));
            }

            let nk: Key = (d, Some(m.now_mask));
            if visited.insert(nk) {
                parent.insert(nk, (key, opt_tid));
                q.push_back(nk);
            }
        }
    }
    Ok(None)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::check::ast::{AtomPred, CmpOp, PlaceRef, TransFilter};
    use crate::check::ltl::check_ltl;
    use crate::engine::{ExploreConfig, explore};
    use crate::ir::{DiagnosticDb, ExecUnitKind, NetBuilder, PlaceRoleKind, SemanticAction, SourceAnchorId};

    #[test]
    fn ptltl_unlock_requires_once_lock_catches_violation() {
        let mut db = DiagnosticDb::new();
        let s0 = db.intern("t0");
        let u0 = db.add_exec_unit(ExecUnitKind::OsThread, "t0".into(), s0, SourceAnchorId::NONE);
        let res = db.add_resource("mtx".into(), None, crate::ir::ResourceKind::SyncMutex, SourceAnchorId::NONE, 1, 1);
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
            Box::new(LtlFormula::Atom(AtomPred::Fired(
                TransFilter::Verb("unlock".into()),
            ))),
            Box::new(LtlFormula::O(Box::new(LtlFormula::Atom(
                AtomPred::Fired(TransFilter::Verb("lock".into())),
            )))),
        );
        let witness = check_globally_past(&ctx, &prop).unwrap().expect("expected violation");
        assert_eq!(witness.steps.len(), 1);
        assert_eq!(witness.steps[0].trans, t_unlock);
    }

    #[test]
    fn ptltl_aligns_with_gba_ltl_on_mixed_state_edge_and_sink_stuttering() {
        let mut db = DiagnosticDb::new();
        let s0 = db.intern("t0");
        let u0 = db.add_exec_unit(ExecUnitKind::OsThread, "t0".into(), s0, SourceAnchorId::NONE);

        // Linear net: p0 --t0--> p1 (non-truncated sink).
        let mut b = NetBuilder::new();
        let p0 = b.add_place("p0".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let p1 = b.add_place("p1".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);
        let t0 = b.add_transition("step0".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p0, t0, 1);
        b.add_output(t0, p1, 1);
        let net = b.build();
        let graph = explore(&net, &ExploreConfig::default(), &[]);
        let ctx = EvalContext::new(&net, &db, &graph);

        // Helper comparing `check_globally_past(body)` with GBA `check_ltl(G(body) && true)`
        // (wrapping in `And(G(body), True)` bypasses the ptLTL fast path in `check_ltl` so GBA runs!).
        let assert_agrees = |body: &LtlFormula, expected_holds: bool, label: &str| {
            let pt_holds = check_globally_past(&ctx, body).unwrap().is_none();
            let gba_formula = LtlFormula::And(
                Box::new(LtlFormula::G(Box::new(body.clone()))),
                Box::new(LtlFormula::Atom(AtomPred::True)),
            );
            let gba_holds = check_ltl(&ctx, &gba_formula, &[]).unwrap().holds;
            assert_eq!(pt_holds, expected_holds, "{label}: ptltl mismatch");
            assert_eq!(pt_holds, gba_holds, "{label}: ptltl vs GBA disagreement");
        };

        // 1. Pre-state + outgoing transition: `fired(t0) -> M[p0] == 1` holds!
        let pre_state_implies = LtlFormula::Implies(
            Box::new(LtlFormula::Atom(AtomPred::Fired(TransFilter::TransId(t0.0)))),
            Box::new(LtlFormula::Atom(AtomPred::PlaceCard {
                place: PlaceRef::Name("p0".into()),
                op: CmpOp::Eq,
                value: 1,
            })),
        );
        assert_agrees(&pre_state_implies, true, "fired(t0) -> pre-state p0==1");

        // 2. Post-state at same step: `fired(t0) -> M[p1] == 1` fails on step 0 `(s0, Some(t0))`!
        let post_state_implies = LtlFormula::Implies(
            Box::new(LtlFormula::Atom(AtomPred::Fired(TransFilter::TransId(t0.0)))),
            Box::new(LtlFormula::Atom(AtomPred::PlaceCard {
                place: PlaceRef::Name("p1".into()),
                op: CmpOp::Eq,
                value: 1,
            })),
        );
        assert_agrees(&post_state_implies, false, "fired(t0) -> M[p1]==1");

        // 3. Sink stutter violates `G(M[p1] == 0)` at `(s1, None)`!
        let p1_zero = LtlFormula::Atom(AtomPred::PlaceCard {
            place: PlaceRef::Name("p1".into()),
            op: CmpOp::Eq,
            value: 0,
        });
        assert_agrees(&p1_zero, false, "G(M[p1]==0) fails at sink s1");

        // 4. Past-time `Y(fired(t0)) -> M[p1] == 1` holds on `(s0, t0)` then `(s1, None)`!
        let yesterday_post = LtlFormula::Implies(
            Box::new(LtlFormula::Y(Box::new(LtlFormula::Atom(AtomPred::Fired(
                TransFilter::TransId(t0.0),
            ))))),
            Box::new(LtlFormula::Atom(AtomPred::PlaceCard {
                place: PlaceRef::Name("p1".into()),
                op: CmpOp::Eq,
                value: 1,
            })),
        );
        assert!(
            check_globally_past(&ctx, &yesterday_post).unwrap().is_none(),
            "G(Y(fired(t0)) -> M[p1]==1) must hold when evaluated on (pre_state, outgoing_trans)"
        );

        // 5. Pure cycle `s0 --t_loop--> s0`: `G(fired(any))` holds in BOTH ptLTL and GBA!
        let mut b_cyc = NetBuilder::new();
        let pc = b_cyc.add_place("pc".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let t_cyc = b_cyc.add_transition("loop".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b_cyc.add_input(pc, t_cyc, 1);
        b_cyc.add_output(t_cyc, pc, 1);
        let net_cyc = b_cyc.build();
        let g_cyc = explore(&net_cyc, &ExploreConfig::default(), &[]);
        let ctx_cyc = EvalContext::new(&net_cyc, &db, &g_cyc);
        let fired_any = LtlFormula::Atom(AtomPred::Fired(TransFilter::Any));
        let pt_cyc = check_globally_past(&ctx_cyc, &fired_any).unwrap().is_none();
        let gba_cyc = check_ltl(
            &ctx_cyc,
            &LtlFormula::And(
                Box::new(LtlFormula::G(Box::new(fired_any))),
                Box::new(LtlFormula::Atom(AtomPred::True)),
            ),
            &[],
        )
        .unwrap()
        .holds;
        assert!(pt_cyc && gba_cyc, "G(fired(any)) must hold on pure cycle in both ptLTL and GBA");
    }
}
