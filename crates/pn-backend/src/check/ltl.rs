//! State-Event Linear Temporal Logic (SE-LTL) model checker with weak/strong fairness.
//!
//! # Algorithm Overview
//! 1. **Past-time fast path**: Fairness-free `G(past_only)` specifications delegate directly
//!    to [`crate::check::ptltl::check_globally_past`], which shares the exact `(pre_state, outgoing_trans)`
//!    and non-truncated sink-stuttering step semantics of the GBA product.
//! 2. **GPWV Generalized Büchi Automaton (GBA)**: General future-time LTL formulas are
//!    negated, converted to Negation Normal Form (NNF), and compiled via the
//!    Gerth–Peled–Vardi–Wolper tableau into an edge-labeled GBA with one acceptance bit per
//!    `U` subformula plus one bit per Justice (`GF(p)`) constraint (up to 64 total bits;
//!    exceeding 64 acceptance bits or 64 Compassion constraints returns `Err`).
//! 3. **Edge-level Compassion SCC Pruning**: In the synchronous product `(state, gba_node)`,
//!    each product edge carries `(acc_mask, trig_mask, resp_mask, active)`. Whenever an SCC
//!    satisfies all `required_acc_mask` bits yet triggers a Compassion bit without any
//!    internal responding edge, ONLY the specific triggering internal edges `(u -> v)` are
//!    deactivated (`edge.active = false`), preserving vertex `u` and any non-triggering
//!    outgoing edges that may still form a fair sub-cycle.
//! 4. **Fair Accepting Lasso Reconstruction**: [`reconstruct_lasso`] constructs an actual
//!    closed cycle over active internal SCC edges that traverses at least one edge for every
//!    required acceptance bit in `req_acc` and every triggered Compassion response.

use std::collections::{BTreeSet, VecDeque};

use crate::ir::TransId;
use rustc_hash::{FxHashMap, FxHashSet};

use crate::check::ast::{AtomPred, FairnessConstraint, LtlFormula, TraceStep, WitnessTrace};
use crate::check::eval_ctx::EvalContext;
use crate::check::ptltl;

/// Result of State-Event Fair-LTL model checking (`graph |= formula` under fairness).
#[derive(Debug, Clone)]
pub struct LtlCheckResult {
    pub holds: bool,
    pub counterexample: Option<WitnessTrace>,
}

/// Directed edge in the synchronous `(model_state, gba_node)` product graph.
#[derive(Debug, Clone, Copy)]
struct ProdEdge {
    to: usize,
    trans: Option<TransId>,
    acc_mask: u64,
    trig_mask: u64,
    resp_mask: u64,
    /// Cleared only by edge-level Compassion pruning when `(trig_mask & missing_resp) != 0`
    /// inside an SCC lacking a response edge; never drops the source vertex itself.
    active: bool,
}

/// Checks a State-Event LTL formula with optional weak/strong fairness constraints.
pub fn check_ltl(
    ctx: &EvalContext<'_>,
    formula: &LtlFormula,
    fairness: &[FairnessConstraint],
) -> Result<LtlCheckResult, String> {
    // Reject temporal or past operators inside FAIR(...) constraints up front so they are
    // never silently treated as unconditionally `true` during step evaluation.
    for fc in fairness {
        match fc {
            FairnessConstraint::Justice(f) => {
                if contains_temporal_or_past_op(f) {
                    return Err(
                        "LTL fairness constraints FAIR(...) must be propositional state/edge expressions without temporal or past operators"
                            .to_string(),
                    );
                }
            }
            FairnessConstraint::Compassion { trigger, response } => {
                if contains_temporal_or_past_op(trigger) || contains_temporal_or_past_op(response) {
                    return Err(
                        "LTL fairness constraints FAIR(...) must be propositional state/edge expressions without temporal or past operators"
                            .to_string(),
                    );
                }
            }
        }
    }

    if ctx.num_states == 0 {
        return Ok(LtlCheckResult {
            holds: true,
            counterexample: None,
        });
    }

    // Fast path for `G(past_only_body)` when no fairness constraints alter reachability.
    if fairness.is_empty()
        && let LtlFormula::G(inner) = formula
        && is_past_only(inner)
    {
        let cex = ptltl::check_globally_past(ctx, inner).map_err(|e| e.to_string())?;
        return Ok(LtlCheckResult {
            holds: cex.is_none(),
            counterexample: cex,
        });
    }

    if contains_past_op(formula) {
        return Err(
            "general mixed future+past LTL is restricted to `G(past_formula)`; wrap past invariants in G(...)"
                .to_string(),
        );
    }

    // Negate formula and compile to a Generalized Buchi Automaton (GBA).
    let neg = LtlFormula::Not(Box::new(formula.clone()));
    let nnf = to_nnf(&neg);
    let gba = build_gba(&nnf)?;

    // Collect propositional state+edge fairness monitors on product edges.
    let mut justice_preds: Vec<Nnf> = Vec::new();
    let mut compassion_preds: Vec<(Nnf, Nnf)> = Vec::new();
    for fc in fairness {
        match fc {
            FairnessConstraint::Justice(f) => {
                justice_preds.push(to_nnf(f));
            }
            FairnessConstraint::Compassion { trigger, response } => {
                compassion_preds.push((to_nnf(trigger), to_nnf(response)));
            }
        }
    }

    let total_acc_bits = gba.num_until_sets + justice_preds.len();
    if total_acc_bits > 64 {
        return Err(format!(
            "LTL verification requires {total_acc_bits} Büchi/justice acceptance sets, exceeding the 64-bit mask limit"
        ));
    }
    if compassion_preds.len() > 64 {
        return Err(format!(
            "LTL verification has {} compassion constraints, exceeding the 64-bit mask limit",
            compassion_preds.len()
        ));
    }

    // Synchronous product graph nodes: `(model_state: u32, gba_node: u16)`.
    // Initial states: `(graph.initial, init_q)` for each `init_q in gba.initials`.
    let gba_count = gba.nodes.len();
    let total_nodes = ctx.num_states * gba_count;
    if total_nodes == 0 {
        return Ok(LtlCheckResult {
            holds: true,
            counterexample: None,
        });
    }

    let prod_id = |s: u32, q: usize| -> usize { s as usize * gba_count + q };

    // Build reachable product subgraph edges with acceptance masks.
    // An edge in product corresponds to a transition `(s, tid, d)` (or stutter `(s, None, s)`
    // when `out_degree(s) == 0` and not truncated) paired with a GBA transition `(q -> q')`
    // whose literals hold on `(s, tid)`.
    let mut adj: FxHashMap<usize, Vec<ProdEdge>> = FxHashMap::default();
    let mut parent: FxHashMap<usize, (usize, Option<TransId>)> = FxHashMap::default();
    let mut initials = Vec::new();
    let mut bfs = VecDeque::new();
    let mut visited = FxHashSet::default();

    for &iq in &gba.initials {
        let p = prod_id(ctx.graph.initial, iq);
        if visited.insert(p) {
            initials.push(p);
            bfs.push_back(p);
        }
    }

    while let Some(pid) = bfs.pop_front() {
        let s = (pid / gba_count) as u32;
        let q = pid % gba_count;

        let mut model_steps: Vec<(u32, Option<TransId>)> = ctx
            .graph
            .out_edges(s)
            .map(|(d, tid)| (d, Some(tid)))
            .collect();
        if model_steps.is_empty() && !ctx.graph.is_truncated_frontier(s) {
            model_steps.push((s, None));
        }

        let mut out_list = Vec::new();
        for (d, opt_tid) in model_steps {
            // Check all GBA edges from q whose literals hold on `(s, opt_tid)`.
            for edge in &gba.edges_from[q] {
                if eval_literals(ctx, &edge.literals, s, opt_tid) {
                    let next_pid = prod_id(d, edge.to);
                    let mut acc_mask = edge.acc_mask;
                    let mut next_bit = gba.num_until_sets;
                    for jp in &justice_preds {
                        if eval_nnf_step(ctx, jp, s, opt_tid) {
                            acc_mask |= 1u64 << next_bit;
                        }
                        next_bit += 1;
                    }

                    let mut trig_mask = 0u64;
                    let mut resp_mask = 0u64;
                    for (ci, (tp, rp)) in compassion_preds.iter().enumerate() {
                        if eval_nnf_step(ctx, tp, s, opt_tid) {
                            trig_mask |= 1u64 << ci;
                        }
                        if eval_nnf_step(ctx, rp, s, opt_tid) {
                            resp_mask |= 1u64 << ci;
                        }
                    }

                    out_list.push(ProdEdge {
                        to: next_pid,
                        trans: opt_tid,
                        acc_mask,
                        trig_mask,
                        resp_mask,
                        active: true,
                    });
                    if visited.insert(next_pid) {
                        parent.insert(next_pid, (pid, opt_tid));
                        bfs.push_back(next_pid);
                    }
                }
            }
        }
        adj.insert(pid, out_list);
    }

    let required_acc_mask = if total_acc_bits == 0 {
        0
    } else {
        u64::MAX >> (64 - total_acc_bits)
    };

    // Find a fair accepting SCC in the reachable product graph, pruning only the specific
    // internal edges `(u -> v)` that trigger an unresponded Compassion constraint.
    let active_nodes: FxHashSet<usize> = visited.iter().copied().collect();
    let accepting_scc = loop {
        let sccs = tarjan_product(&active_nodes, &adj);
        let mut found: Option<Vec<usize>> = None;
        let mut pruned_compassion = false;

        for scc in sccs {
            let scc_set: FxHashSet<usize> = scc.iter().copied().collect();
            let mut has_edge = false;
            let mut acc_union = 0u64;
            let mut trig_union = 0u64;
            let mut resp_union = 0u64;

            for &u in &scc {
                if let Some(edges) = adj.get(&u) {
                    for e in edges {
                        if e.active && scc_set.contains(&e.to) {
                            has_edge = true;
                            acc_union |= e.acc_mask;
                            trig_union |= e.trig_mask;
                            resp_union |= e.resp_mask;
                        }
                    }
                }
            }
            if !has_edge {
                continue;
            }
            if (acc_union & required_acc_mask) != required_acc_mask {
                continue;
            }
            // Edge-level Compassion pruning: deactivate ONLY the specific internal edges
            // `(u -> v)` where `(e.trig_mask & missing_resp) != 0` so non-triggering edges
            // leaving `u` remain available for fair sub-cycles.
            let missing_resp = trig_union & !resp_union;
            if missing_resp != 0 {
                for &u in &scc {
                    if let Some(edges) = adj.get_mut(&u) {
                        for e in edges.iter_mut() {
                            if e.active
                                && scc_set.contains(&e.to)
                                && (e.trig_mask & missing_resp) != 0
                            {
                                e.active = false;
                                pruned_compassion = true;
                            }
                        }
                    }
                }
                continue;
            }
            found = Some(scc);
            break;
        }

        if let Some(scc) = found {
            break Some(scc);
        }
        if !pruned_compassion {
            break None;
        }
    };

    let Some(scc) = accepting_scc else {
        return Ok(LtlCheckResult {
            holds: true,
            counterexample: None,
        });
    };

    // Reconstruct a genuine fair accepting lasso covering all required acceptance bits.
    let cex = reconstruct_lasso(&scc, &initials, &parent, &adj, gba_count, required_acc_mask);
    Ok(LtlCheckResult {
        holds: false,
        counterexample: Some(cex),
    })
}

fn contains_temporal_or_past_op(f: &LtlFormula) -> bool {
    match f {
        LtlFormula::Atom(_) => false,
        LtlFormula::Not(x) => contains_temporal_or_past_op(x),
        LtlFormula::And(a, b) | LtlFormula::Or(a, b) | LtlFormula::Implies(a, b) => {
            contains_temporal_or_past_op(a) || contains_temporal_or_past_op(b)
        }
        LtlFormula::X(_)
        | LtlFormula::F(_)
        | LtlFormula::G(_)
        | LtlFormula::U(_, _)
        | LtlFormula::R(_, _)
        | LtlFormula::W(_, _)
        | LtlFormula::Y(_)
        | LtlFormula::O(_)
        | LtlFormula::H(_)
        | LtlFormula::S(_, _) => true,
    }
}

fn is_past_only(f: &LtlFormula) -> bool {
    match f {
        LtlFormula::Atom(_) => true,
        LtlFormula::Not(x) | LtlFormula::Y(x) | LtlFormula::O(x) | LtlFormula::H(x) => {
            is_past_only(x)
        }
        LtlFormula::And(a, b)
        | LtlFormula::Or(a, b)
        | LtlFormula::Implies(a, b)
        | LtlFormula::S(a, b) => is_past_only(a) && is_past_only(b),
        _ => false,
    }
}

fn contains_past_op(f: &LtlFormula) -> bool {
    match f {
        LtlFormula::Atom(_) => false,
        LtlFormula::Not(x) | LtlFormula::X(x) | LtlFormula::F(x) | LtlFormula::G(x) => {
            contains_past_op(x)
        }
        LtlFormula::And(a, b)
        | LtlFormula::Or(a, b)
        | LtlFormula::Implies(a, b)
        | LtlFormula::U(a, b)
        | LtlFormula::R(a, b)
        | LtlFormula::W(a, b) => contains_past_op(a) || contains_past_op(b),
        LtlFormula::Y(_) | LtlFormula::O(_) | LtlFormula::H(_) | LtlFormula::S(_, _) => true,
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Nnf {
    True,
    False,
    Pos(NnfAtom),
    Neg(NnfAtom),
    And(Box<Nnf>, Box<Nnf>),
    Or(Box<Nnf>, Box<Nnf>),
    X(Box<Nnf>),
    U(Box<Nnf>, Box<Nnf>),
    R(Box<Nnf>, Box<Nnf>),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct NnfAtom(AtomPredWrapper);

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct AtomPredWrapper(AtomPred);

impl PartialOrd for AtomPredWrapper {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for AtomPredWrapper {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        format!("{:?}", self.0).cmp(&format!("{:?}", other.0))
    }
}

fn to_nnf(f: &LtlFormula) -> Nnf {
    match f {
        LtlFormula::Atom(AtomPred::True) => Nnf::True,
        LtlFormula::Atom(AtomPred::False) => Nnf::False,
        LtlFormula::Atom(a) => Nnf::Pos(NnfAtom(AtomPredWrapper(a.clone()))),
        LtlFormula::Not(x) => to_nnf_neg(x),
        LtlFormula::And(a, b) => Nnf::And(Box::new(to_nnf(a)), Box::new(to_nnf(b))),
        LtlFormula::Or(a, b) => Nnf::Or(Box::new(to_nnf(a)), Box::new(to_nnf(b))),
        LtlFormula::Implies(a, b) => Nnf::Or(Box::new(to_nnf_neg(a)), Box::new(to_nnf(b))),
        LtlFormula::X(x) => Nnf::X(Box::new(to_nnf(x))),
        LtlFormula::F(x) => Nnf::U(Box::new(Nnf::True), Box::new(to_nnf(x))),
        LtlFormula::G(x) => Nnf::R(Box::new(Nnf::False), Box::new(to_nnf(x))),
        LtlFormula::U(a, b) => Nnf::U(Box::new(to_nnf(a)), Box::new(to_nnf(b))),
        LtlFormula::R(a, b) => Nnf::R(Box::new(to_nnf(a)), Box::new(to_nnf(b))),
        LtlFormula::W(a, b) => {
            // a W b == (a U b) | G a
            let ua = to_nnf(a);
            let ub = to_nnf(b);
            Nnf::Or(
                Box::new(Nnf::U(Box::new(ua.clone()), Box::new(ub))),
                Box::new(Nnf::R(Box::new(Nnf::False), Box::new(ua))),
            )
        }
        _ => Nnf::True,
    }
}

fn to_nnf_neg(f: &LtlFormula) -> Nnf {
    match f {
        LtlFormula::Atom(AtomPred::True) => Nnf::False,
        LtlFormula::Atom(AtomPred::False) => Nnf::True,
        LtlFormula::Atom(a) => Nnf::Neg(NnfAtom(AtomPredWrapper(a.clone()))),
        LtlFormula::Not(x) => to_nnf(x),
        LtlFormula::And(a, b) => Nnf::Or(Box::new(to_nnf_neg(a)), Box::new(to_nnf_neg(b))),
        LtlFormula::Or(a, b) => Nnf::And(Box::new(to_nnf_neg(a)), Box::new(to_nnf_neg(b))),
        LtlFormula::Implies(a, b) => Nnf::And(Box::new(to_nnf(a)), Box::new(to_nnf_neg(b))),
        LtlFormula::X(x) => Nnf::X(Box::new(to_nnf_neg(x))),
        LtlFormula::F(x) => Nnf::R(Box::new(Nnf::False), Box::new(to_nnf_neg(x))),
        LtlFormula::G(x) => Nnf::U(Box::new(Nnf::True), Box::new(to_nnf_neg(x))),
        LtlFormula::U(a, b) => Nnf::R(Box::new(to_nnf_neg(a)), Box::new(to_nnf_neg(b))),
        LtlFormula::R(a, b) => Nnf::U(Box::new(to_nnf_neg(a)), Box::new(to_nnf_neg(b))),
        LtlFormula::W(a, b) => {
            // !(a W b) = !b U (!a & !b)
            let na = to_nnf_neg(a);
            let nb = to_nnf_neg(b);
            Nnf::U(
                Box::new(nb.clone()),
                Box::new(Nnf::And(Box::new(na), Box::new(nb))),
            )
        }
        _ => Nnf::False,
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Literal {
    Pos(AtomPredWrapper),
    Neg(AtomPredWrapper),
}

#[derive(Debug, Clone)]
struct GbaEdge {
    to: usize,
    literals: Vec<Literal>,
    acc_mask: u64,
}

struct Gba {
    nodes: Vec<usize>,
    initials: Vec<usize>,
    edges_from: Vec<Vec<GbaEdge>>,
    num_until_sets: usize,
}

fn collect_untils(nnf: &Nnf, out: &mut Vec<Nnf>) {
    match nnf {
        Nnf::U(a, b) => {
            if !out.contains(nnf) {
                out.push(nnf.clone());
            }
            collect_untils(a, out);
            collect_untils(b, out);
        }
        Nnf::R(a, b) | Nnf::And(a, b) | Nnf::Or(a, b) => {
            collect_untils(a, out);
            collect_untils(b, out);
        }
        Nnf::X(x) => collect_untils(x, out),
        _ => {}
    }
}

/// Gerth-Peled-Vardi-Wolper (GPWV) tableau construction generating an edge-labeled GBA.
fn build_gba(nnf: &Nnf) -> Result<Gba, String> {
    const MAX_GBA_STATES: usize = 512;
    let mut untils = Vec::new();
    collect_untils(nnf, &mut untils);
    if untils.len() > 48 {
        return Err("LTL formula has too many temporal U/F operators".to_string());
    }

    #[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
    struct TableauNode {
        incoming: Vec<usize>,
        now: BTreeSet<Literal>,
        old: BTreeSet<Nnf>,
        next: BTreeSet<Nnf>,
    }

    let mut nodes: Vec<TableauNode> = Vec::new();
    // Dummy init node 0 points to all initial expanded nodes.
    fn expand(
        mut new: Vec<Nnf>,
        mut old: BTreeSet<Nnf>,
        mut next: BTreeSet<Nnf>,
        mut lits: BTreeSet<Literal>,
        incoming_from: usize,
        nodes: &mut Vec<TableauNode>,
        limit: usize,
    ) -> Result<(), String> {
        if nodes.len() > limit {
            return Err("LTL GBA state space limit exceeded".to_string());
        }
        while let Some(f) = new.pop() {
            match f {
                Nnf::True => {}
                Nnf::False => return Ok(()),
                Nnf::Pos(a) => {
                    let neg = Literal::Neg(a.0.clone());
                    if lits.contains(&neg) {
                        return Ok(());
                    }
                    lits.insert(Literal::Pos(a.0));
                }
                Nnf::Neg(a) => {
                    let pos = Literal::Pos(a.0.clone());
                    if lits.contains(&pos) {
                        return Ok(());
                    }
                    lits.insert(Literal::Neg(a.0));
                }
                Nnf::And(a, b) => {
                    new.push(*a);
                    new.push(*b);
                }
                Nnf::Or(a, b) => {
                    old.insert(Nnf::Or(a.clone(), b.clone()));
                    let mut n1 = new.clone();
                    n1.push(*a);
                    expand(n1, old.clone(), next.clone(), lits.clone(), incoming_from, nodes, limit)?;
                    let mut n2 = new;
                    n2.push(*b);
                    expand(n2, old, next, lits, incoming_from, nodes, limit)?;
                    return Ok(());
                }
                Nnf::X(x) => {
                    old.insert(Nnf::X(x.clone()));
                    next.insert(*x);
                }
                Nnf::U(a, b) => {
                    let orig = Nnf::U(a.clone(), b.clone());
                    old.insert(orig.clone());
                    // Branch 1: `a` now and `U(a,b)` in `next`
                    let mut n1 = new.clone();
                    n1.push(*a);
                    let mut nx1 = next.clone();
                    nx1.insert(orig);
                    expand(n1, old.clone(), nx1, lits.clone(), incoming_from, nodes, limit)?;
                    // Branch 2: `b` now
                    let mut n2 = new;
                    n2.push(*b);
                    expand(n2, old, next, lits, incoming_from, nodes, limit)?;
                    return Ok(());
                }
                Nnf::R(a, b) => {
                    let orig = Nnf::R(a.clone(), b.clone());
                    old.insert(orig.clone());
                    // Branch 1: `b` now AND (`a` now OR `R(a,b)` next)
                    let mut n1 = new.clone();
                    n1.push(*b.clone());
                    let mut nx1 = next.clone();
                    nx1.insert(orig);
                    expand(n1, old.clone(), nx1, lits.clone(), incoming_from, nodes, limit)?;
                    // Branch 2: `a` and `b` now
                    let mut n2 = new;
                    n2.push(*a);
                    n2.push(*b);
                    expand(n2, old, next, lits, incoming_from, nodes, limit)?;
                    return Ok(());
                }
            }
        }

        // All current obligations expanded; merge into existing node with same `(now, old, next)`
        if let Some(existing) = nodes
            .iter_mut()
            .find(|n| n.now == lits && n.old == old && n.next == next)
        {
            if !existing.incoming.contains(&incoming_from) {
                existing.incoming.push(incoming_from);
            }
        } else {
            let new_idx = nodes.len();
            let next_list: Vec<Nnf> = next.iter().cloned().collect();
            nodes.push(TableauNode {
                incoming: vec![incoming_from],
                now: lits,
                old,
                next,
            });
            expand(
                next_list,
                BTreeSet::new(),
                BTreeSet::new(),
                BTreeSet::new(),
                new_idx + 1,
                nodes,
                limit,
            )?;
        }
        Ok(())
    }

    expand(
        vec![nnf.clone()],
        BTreeSet::new(),
        BTreeSet::new(),
        BTreeSet::new(),
        0, // sentinel for initial
        &mut nodes,
        MAX_GBA_STATES,
    )?;

    let count = nodes.len();
    let mut initials = Vec::new();
    let mut edges_from = vec![Vec::new(); count];

    for (to_idx, node) in nodes.iter().enumerate() {
        let mut acc_mask = 0u64;
        for (ui, uform) in untils.iter().enumerate() {
            // An accepting transition from `node` is allowed to fulfill `a U b` if either
            // `node.old` does NOT keep the deferred obligation, OR `b` was realized!
            if !node.old.contains(uform) {
                acc_mask |= 1u64 << ui;
            } else if let Nnf::U(_, b) = uform
                && satisfies_trivial(&node.now, &node.old, b)
            {
                acc_mask |= 1u64 << ui;
            }
        }
        let lits: Vec<Literal> = node.now.iter().cloned().collect();
        for &src_tag in &node.incoming {
            if src_tag == 0 {
                initials.push(to_idx);
            } else {
                let from_idx = src_tag - 1;
                edges_from[from_idx].push(GbaEdge {
                    to: to_idx,
                    literals: lits.clone(),
                    acc_mask,
                });
            }
        }
    }

    // Move literal conditions onto `from_idx`'s own outgoing edges so `(s_i, q) --(e_i)--> (s_{i+1}, q')`
    // evaluates `q`'s literals against `(s_i, e_i)`!
    let mut state_edges_from = vec![Vec::new(); count];
    for (from_idx, node) in nodes.iter().enumerate() {
        let mut acc_mask = 0u64;
        for (ui, uform) in untils.iter().enumerate() {
            if !node.old.contains(uform) {
                acc_mask |= 1u64 << ui;
            } else if let Nnf::U(_, b) = uform
                && satisfies_trivial(&node.now, &node.old, b)
            {
                acc_mask |= 1u64 << ui;
            }
        }
        let lits: Vec<Literal> = node.now.iter().cloned().collect();
        let succs = &edges_from[from_idx];
        if succs.is_empty() {
            continue;
        }
        for e in succs {
            state_edges_from[from_idx].push(GbaEdge {
                to: e.to,
                literals: lits.clone(),
                acc_mask,
            });
        }
    }

    Ok(Gba {
        nodes: (0..count).collect(),
        initials,
        edges_from: state_edges_from,
        num_until_sets: untils.len(),
    })
}

fn satisfies_trivial(now: &BTreeSet<Literal>, old: &BTreeSet<Nnf>, f: &Nnf) -> bool {
    match f {
        Nnf::True => true,
        Nnf::False => false,
        Nnf::Pos(a) => now.contains(&Literal::Pos(a.0.clone())),
        Nnf::Neg(a) => now.contains(&Literal::Neg(a.0.clone())),
        Nnf::And(a, b) => satisfies_trivial(now, old, a) && satisfies_trivial(now, old, b),
        Nnf::Or(a, b) => satisfies_trivial(now, old, a) || satisfies_trivial(now, old, b),
        _ => old.contains(f),
    }
}

fn eval_literals(
    ctx: &EvalContext<'_>,
    lits: &[Literal],
    state: u32,
    trans: Option<TransId>,
) -> bool {
    for lit in lits {
        match lit {
            Literal::Pos(a) => {
                if !ctx.eval_atom_at_step(&a.0, state, trans) {
                    return false;
                }
            }
            Literal::Neg(a) => {
                if ctx.eval_atom_at_step(&a.0, state, trans) {
                    return false;
                }
            }
        }
    }
    true
}

fn eval_nnf_step(ctx: &EvalContext<'_>, nnf: &Nnf, state: u32, trans: Option<TransId>) -> bool {
    match nnf {
        Nnf::True => true,
        Nnf::False => false,
        Nnf::Pos(a) => ctx.eval_atom_at_step(&a.0.0, state, trans),
        Nnf::Neg(a) => !ctx.eval_atom_at_step(&a.0.0, state, trans),
        Nnf::And(a, b) => eval_nnf_step(ctx, a, state, trans) && eval_nnf_step(ctx, b, state, trans),
        Nnf::Or(a, b) => eval_nnf_step(ctx, a, state, trans) || eval_nnf_step(ctx, b, state, trans),
        _ => true,
    }
}

fn tarjan_product(
    active: &FxHashSet<usize>,
    adj: &FxHashMap<usize, Vec<ProdEdge>>,
) -> Vec<Vec<usize>> {
    let mut index_map: FxHashMap<usize, u32> = FxHashMap::default();
    let mut low_map: FxHashMap<usize, u32> = FxHashMap::default();
    let mut on_stack: FxHashSet<usize> = FxHashSet::default();
    let mut stack: Vec<usize> = Vec::new();
    let mut next_idx = 0u32;
    let mut sccs = Vec::new();

    struct Frame {
        v: usize,
        pos: usize,
        succs: Vec<usize>,
    }

    let mut ordered_nodes: Vec<usize> = active.iter().copied().collect();
    ordered_nodes.sort_unstable();

    for start in ordered_nodes {
        if index_map.contains_key(&start) {
            continue;
        }
        let mut call_stack = Vec::new();
        index_map.insert(start, next_idx);
        low_map.insert(start, next_idx);
        next_idx += 1;
        stack.push(start);
        on_stack.insert(start);
        let succs = adj
            .get(&start)
            .map(|es| {
                es.iter()
                    .filter(|e| e.active && active.contains(&e.to))
                    .map(|e| e.to)
                    .collect()
            })
            .unwrap_or_default();
        call_stack.push(Frame {
            v: start,
            pos: 0,
            succs,
        });

        while let Some(frame) = call_stack.last_mut() {
            if frame.pos < frame.succs.len() {
                let w = frame.succs[frame.pos];
                frame.pos += 1;
                if !index_map.contains_key(&w) {
                    index_map.insert(w, next_idx);
                    low_map.insert(w, next_idx);
                    next_idx += 1;
                    stack.push(w);
                    on_stack.insert(w);
                    let w_succs = adj
                        .get(&w)
                        .map(|es| {
                            es.iter()
                                .filter(|e| e.active && active.contains(&e.to))
                                .map(|e| e.to)
                                .collect()
                        })
                        .unwrap_or_default();
                    call_stack.push(Frame {
                        v: w,
                        pos: 0,
                        succs: w_succs,
                    });
                } else if on_stack.contains(&w) {
                    let iw = index_map[&w];
                    let lv = low_map[&frame.v];
                    if iw < lv {
                        low_map.insert(frame.v, iw);
                    }
                }
            } else {
                let v = frame.v;
                call_stack.pop();
                if let Some(par) = call_stack.last() {
                    let lv = low_map[&v];
                    let lp = low_map[&par.v];
                    if lv < lp {
                        low_map.insert(par.v, lv);
                    }
                }
                if low_map[&v] == index_map[&v] {
                    let mut comp = Vec::new();
                    while let Some(w) = stack.pop() {
                        on_stack.remove(&w);
                        comp.push(w);
                        if w == v {
                            break;
                        }
                    }
                    sccs.push(comp);
                }
            }
        }
    }
    sccs
}

/// Shortest path of active internal SCC edges from `start` ending with an edge whose
/// `acc_mask` (if `!match_resp`) or `resp_mask` (if `match_resp`) intersects `target_mask`.
fn shortest_edge_path_to_bit(
    start: usize,
    target_mask: u64,
    match_resp: bool,
    scc_set: &FxHashSet<usize>,
    adj: &FxHashMap<usize, Vec<ProdEdge>>,
) -> Option<(Vec<(usize, ProdEdge)>, usize)> {
    let mut q = VecDeque::new();
    let mut seen = FxHashSet::default();
    let mut bfs_parent: FxHashMap<usize, (usize, ProdEdge)> = FxHashMap::default();
    seen.insert(start);
    q.push_back(start);

    while let Some(u) = q.pop_front() {
        let Some(edges) = adj.get(&u) else {
            continue;
        };
        for &e in edges {
            if !e.active || !scc_set.contains(&e.to) {
                continue;
            }
            let mask = if match_resp { e.resp_mask } else { e.acc_mask };
            if (mask & target_mask) != 0 {
                let mut path = vec![(u, e)];
                let mut cur = u;
                while cur != start {
                    let &(p, pe) = bfs_parent.get(&cur)?;
                    path.push((p, pe));
                    cur = p;
                }
                path.reverse();
                return Some((path, e.to));
            }
            if seen.insert(e.to) {
                bfs_parent.insert(e.to, (u, e));
                q.push_back(e.to);
            }
        }
    }
    None
}

/// Shortest path of active internal SCC edges from `start` to `goal`
/// (strictly non-empty when `require_nonempty` is true).
fn shortest_path_in_scc(
    start: usize,
    goal: usize,
    require_nonempty: bool,
    scc_set: &FxHashSet<usize>,
    adj: &FxHashMap<usize, Vec<ProdEdge>>,
) -> Option<Vec<(usize, ProdEdge)>> {
    if !require_nonempty && start == goal {
        return Some(Vec::new());
    }
    let mut q = VecDeque::new();
    let mut seen = FxHashSet::default();
    let mut bfs_parent: FxHashMap<usize, (usize, ProdEdge)> = FxHashMap::default();
    if !require_nonempty {
        seen.insert(start);
    }
    q.push_back(start);

    while let Some(u) = q.pop_front() {
        let Some(edges) = adj.get(&u) else {
            continue;
        };
        for &e in edges {
            if !e.active || !scc_set.contains(&e.to) {
                continue;
            }
            if e.to == goal {
                let mut path = vec![(u, e)];
                let mut cur = u;
                while cur != start {
                    let &(p, pe) = bfs_parent.get(&cur)?;
                    path.push((p, pe));
                    cur = p;
                }
                path.reverse();
                return Some(path);
            }
            if seen.insert(e.to) {
                bfs_parent.insert(e.to, (u, e));
                q.push_back(e.to);
            }
        }
    }
    None
}

/// Reconstructs a fair accepting lasso trace: shortest BFS stem from `initials` into `scc`,
/// followed by a closed cycle of active internal SCC edges that covers every bit in `req_acc`
/// and responds to every Compassion trigger encountered along the cycle.
fn reconstruct_lasso(
    scc: &[usize],
    initials: &[usize],
    parent: &FxHashMap<usize, (usize, Option<TransId>)>,
    adj: &FxHashMap<usize, Vec<ProdEdge>>,
    gba_count: usize,
    req_acc: u64,
) -> WitnessTrace {
    let scc_set: FxHashSet<usize> = scc.iter().copied().collect();
    // Pick the shallowest node in `scc` reachable from `initials`.
    let mut entry = scc[0];
    let mut best_stem = Vec::new();
    let mut best_len = usize::MAX;
    for &node in scc {
        let mut chain = Vec::new();
        let mut cur = node;
        let mut ok = false;
        while let Some(&(p, tid)) = parent.get(&cur) {
            if let Some(t) = tid {
                chain.push(TraceStep {
                    from_state: (p / gba_count) as u32,
                    trans: t,
                    to_state: (cur / gba_count) as u32,
                });
            }
            if initials.contains(&p) {
                ok = true;
                break;
            }
            cur = p;
        }
        if initials.contains(&node) {
            ok = true;
        }
        if ok && chain.len() < best_len {
            best_len = chain.len();
            chain.reverse();
            best_stem = chain;
            entry = node;
        }
    }

    let stem_len = best_stem.len();
    let mut covered_acc = 0u64;
    let mut seen_trig = 0u64;
    let mut seen_resp = 0u64;
    let mut cycle_edges: Vec<(usize, ProdEdge)> = Vec::new();
    let mut cur = entry;

    // Phase 1: visit active internal edges covering every required acceptance bit in `req_acc`.
    while (covered_acc & req_acc) != req_acc {
        let missing = req_acc & !covered_acc;
        let Some((seg, next_cur)) =
            shortest_edge_path_to_bit(cur, missing, false, &scc_set, adj)
        else {
            break;
        };
        for &(from, e) in &seg {
            covered_acc |= e.acc_mask;
            seen_trig |= e.trig_mask;
            seen_resp |= e.resp_mask;
            cycle_edges.push((from, e));
        }
        cur = next_cur;
    }

    // If `req_acc == 0` (no Büchi/Justice bits required), take the shortest non-empty active cycle.
    if cycle_edges.is_empty()
        && let Some(seg) = shortest_path_in_scc(entry, entry, true, &scc_set, adj)
    {
        for &(from, e) in &seg {
            seen_trig |= e.trig_mask;
            seen_resp |= e.resp_mask;
            cycle_edges.push((from, e));
        }
        cur = entry;
    }

    // Phase 2: satisfy every triggered Compassion constraint along the cycle and close back to `entry`.
    loop {
        let mut progress = false;
        while (seen_trig & !seen_resp) != 0 {
            let missing_resp = seen_trig & !seen_resp;
            let Some((seg, next_cur)) =
                shortest_edge_path_to_bit(cur, missing_resp, true, &scc_set, adj)
            else {
                break;
            };
            progress = true;
            for &(from, e) in &seg {
                seen_trig |= e.trig_mask;
                seen_resp |= e.resp_mask;
                cycle_edges.push((from, e));
            }
            cur = next_cur;
        }

        if cur != entry {
            if let Some(seg) = shortest_path_in_scc(cur, entry, false, &scc_set, adj) {
                for &(from, e) in &seg {
                    seen_trig |= e.trig_mask;
                    seen_resp |= e.resp_mask;
                    cycle_edges.push((from, e));
                }
            }
            cur = entry;
        }

        if (seen_trig & !seen_resp) == 0 || !progress {
            break;
        }
    }

    for (from, e) in cycle_edges {
        if let Some(t) = e.trans {
            best_stem.push(TraceStep {
                from_state: (from / gba_count) as u32,
                trans: t,
                to_state: (e.to / gba_count) as u32,
            });
        }
    }

    WitnessTrace::lasso(
        best_stem,
        stem_len,
        (entry / gba_count) as u32,
        "LTL counterexample lasso",
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::check::ast::{AtomPred, ResRef, TransFilter, UnitRef};
    use crate::engine::{ExploreConfig, explore};
    use crate::ir::{DiagnosticDb, NetBuilder, PlaceRoleKind, SemanticAction, SourceAnchorId};

    #[test]
    fn fair_ltl_holds_when_unfair_starvation_ruled_out() {
        let mut db = DiagnosticDb::new();
        let s0 = db.intern("t0");
        let s1 = db.intern("t1");
        let u0 = db.add_exec_unit(crate::ir::ExecUnitKind::OsThread, "t0".into(), s0, SourceAnchorId::NONE);
        let u1 = db.add_exec_unit(crate::ir::ExecUnitKind::OsThread, "t1".into(), s1, SourceAnchorId::NONE);
        let res = db.add_resource("mtx".into(), None, crate::ir::ResourceKind::SyncMutex, SourceAnchorId::NONE, 1, 1);

        let mut b = NetBuilder::new();
        let p0_idle = b.add_place("p0_idle".into(), PlaceRoleKind::Control(u0), 1, None, SourceAnchorId::NONE);
        let p0_wait = b.add_place("p0_wait".into(), PlaceRoleKind::ContendWait { unit: u0, res }, 0, None, SourceAnchorId::NONE);
        let p0_end = b.add_place("p0_end".into(), PlaceRoleKind::FuncEnd(u0), 0, None, SourceAnchorId::NONE);
        let p1_loop = b.add_place("p1_loop".into(), PlaceRoleKind::Control(u1), 1, None, SourceAnchorId::NONE);
        let p1_hold = b.add_place("p1_hold".into(), PlaceRoleKind::Control(u1), 0, None, SourceAnchorId::NONE);
        let p_mtx = b.add_place("mtx".into(), PlaceRoleKind::ResourcePool(res), 1, Some(1), SourceAnchorId::NONE);

        let t1_lock = b.add_transition("t1_lock".into(), Some(u1), SemanticAction::AcquireEnter { unit: u1, res, is_write: true }, SourceAnchorId::NONE);
        b.add_input(p1_loop, t1_lock, 1);
        b.add_input(p_mtx, t1_lock, 1);
        b.add_output(t1_lock, p1_hold, 1);

        let t1_unlock = b.add_transition("t1_unlock".into(), Some(u1), SemanticAction::Release { unit: u1, res, is_write: true, is_cleanup: false }, SourceAnchorId::NONE);
        b.add_input(p1_hold, t1_unlock, 1);
        b.add_output(t1_unlock, p1_loop, 1);
        b.add_output(t1_unlock, p_mtx, 1);

        let t0_try = b.add_transition("t0_try".into(), Some(u0), SemanticAction::AcquireTry { unit: u0, res, is_write: true }, SourceAnchorId::NONE);
        b.add_input(p0_idle, t0_try, 1);
        b.add_output(t0_try, p0_wait, 1);

        let t0_enter = b.add_transition("t0_enter".into(), Some(u0), SemanticAction::AcquireEnter { unit: u0, res, is_write: true }, SourceAnchorId::NONE);
        b.add_input(p0_wait, t0_enter, 1);
        b.add_input(p_mtx, t0_enter, 1);
        b.add_output(t0_enter, p0_end, 1);
        b.add_output(t0_enter, p_mtx, 1);

        let net = b.build();
        let graph = explore(&net, &ExploreConfig::default(), &[]);
        let ctx = EvalContext::new(&net, &db, &graph);

        let prop = LtlFormula::G(Box::new(LtlFormula::Implies(
            Box::new(LtlFormula::Atom(AtomPred::Contends {
                unit: UnitRef::Id(0),
                res: ResRef::Id(0),
            })),
            Box::new(LtlFormula::F(Box::new(LtlFormula::Atom(AtomPred::Fired(
                TransFilter::Unit(UnitRef::Id(0)),
            ))))),
        )));

        let r_unfair = check_ltl(&ctx, &prop, &[]).unwrap();
        assert!(!r_unfair.holds);
        assert!(r_unfair.counterexample.is_some());

        let fairness = vec![FairnessConstraint::Compassion {
            trigger: LtlFormula::Atom(AtomPred::Enabled(TransFilter::TransId(t0_enter.0))),
            response: LtlFormula::Atom(AtomPred::Fired(TransFilter::TransId(t0_enter.0))),
        }];
        let r_fair = check_ltl(&ctx, &prop, &fairness).unwrap();
        assert!(r_fair.holds);
    }

    #[test]
    fn ltl_handles_until_next_formula() {
        let mut db = DiagnosticDb::new();
        let s0 = db.intern("t0");
        let u0 = db.add_exec_unit(crate::ir::ExecUnitKind::OsThread, "t0".into(), s0, SourceAnchorId::NONE);

        let mut b = NetBuilder::new();
        let pa = b.add_place("pa".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let pb = b.add_place("pb".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let t01 = b.add_transition("t01".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        let t11 = b.add_transition("t11".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(pa, t01, 1);
        b.add_output(t01, pb, 1);
        b.add_input(pb, t11, 1);
        b.add_output(t11, pb, 1);
        let net = b.build();

        let graph = explore(&net, &ExploreConfig::default(), &[]);
        let ctx = EvalContext::new(&net, &db, &graph);

        let a = LtlFormula::Atom(AtomPred::PlaceCard {
            place: crate::check::ast::PlaceRef::Name("pa".into()),
            op: crate::check::ast::CmpOp::Eq,
            value: 1,
        });
        let b_atom = LtlFormula::Atom(AtomPred::PlaceCard {
            place: crate::check::ast::PlaceRef::Name("pb".into()),
            op: crate::check::ast::CmpOp::Eq,
            value: 1,
        });
        let prop = LtlFormula::G(Box::new(LtlFormula::Or(
            Box::new(b_atom.clone()),
            Box::new(LtlFormula::U(
                Box::new(a),
                Box::new(LtlFormula::X(Box::new(b_atom))),
            )),
        )));
        let res = check_ltl(&ctx, &prop, &[]).unwrap();
        assert!(res.holds, "G(pb || (pa U X(pb))) must hold on S0->S1->S1");
    }

    #[test]
    fn compassion_prunes_only_triggering_edges_preserving_fair_sibling_cycle() {
        let mut db = DiagnosticDb::new();
        let s0 = db.intern("t0");
        let u0 = db.add_exec_unit(crate::ir::ExecUnitKind::OsThread, "t0".into(), s0, SourceAnchorId::NONE);

        // Single state with two self-loops `t_a` and `t_b` (and dead transition `t_never`).
        let mut b = NetBuilder::new();
        let p0 = b.add_place("p0".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let p_dead = b.add_place("p_dead".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let t_a = b.add_transition("t_a".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        let t_b = b.add_transition("t_b".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        let t_never = b.add_transition("t_never".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p0, t_a, 1);
        b.add_output(t_a, p0, 1);
        b.add_input(p0, t_b, 1);
        b.add_output(t_b, p0, 1);
        b.add_input(p_dead, t_never, 1);
        b.add_output(t_never, p0, 1);
        let net = b.build();

        let graph = explore(&net, &ExploreConfig::default(), &[]);
        let ctx = EvalContext::new(&net, &db, &graph);

        // Compassion `C(fired(t_a), fired(t_never))` rules out repeating `t_a`,
        // but repeating `t_b` forever NEVER triggers `t_a` and is therefore FAIR!
        // Thus `G(!fired(t_b))` MUST FAIL with a lasso cycling on `t_b` (never `t_a`).
        let prop = LtlFormula::G(Box::new(LtlFormula::Not(Box::new(LtlFormula::Atom(
            AtomPred::Fired(TransFilter::TransId(t_b.0)),
        )))));
        let fairness = [FairnessConstraint::Compassion {
            trigger: LtlFormula::Atom(AtomPred::Fired(TransFilter::TransId(t_a.0))),
            response: LtlFormula::Atom(AtomPred::Fired(TransFilter::TransId(t_never.0))),
        }];

        let res = check_ltl(&ctx, &prop, &fairness).unwrap();
        assert!(
            !res.holds,
            "edge-level Compassion pruning must preserve the fair `t_b` self-loop on the same vertex"
        );
        let cex = res.counterexample.expect("expected lasso counterexample");
        let crate::check::ast::TraceKind::Lasso { stem_len } = cex.kind else {
            panic!("expected lasso trace, got {:?}", cex.kind);
        };
        let loop_steps = &cex.steps[stem_len..];
        assert!(!loop_steps.is_empty());
        assert!(
            loop_steps.iter().all(|st| st.trans == t_b),
            "fair lasso cycle must use only active edge t_b, got {loop_steps:?}"
        );
    }

    #[test]
    fn reconstruct_lasso_covers_all_required_acceptance_bits() {
        let mut db = DiagnosticDb::new();
        let s0 = db.intern("t0");
        let u0 = db.add_exec_unit(crate::ir::ExecUnitKind::OsThread, "t0".into(), s0, SourceAnchorId::NONE);

        // s0 has a short non-accepting self-loop `t_noop`, PLUS a 2-step cycle `s0 --t_a--> s1 --t_b--> s0`.
        let mut b = NetBuilder::new();
        let p0 = b.add_place("p0".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let p1 = b.add_place("p1".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let t_noop = b.add_transition("t_noop".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        let t_a = b.add_transition("t_a".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        let t_b = b.add_transition("t_b".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p0, t_noop, 1);
        b.add_output(t_noop, p0, 1);
        b.add_input(p0, t_a, 1);
        b.add_output(t_a, p1, 1);
        b.add_input(p1, t_b, 1);
        b.add_output(t_b, p0, 1);
        let net = b.build();

        let graph = explore(&net, &ExploreConfig::default(), &[]);
        let ctx = EvalContext::new(&net, &db, &graph);

        // Require BOTH `GF(fired(t_a))` and `GF(fired(t_b))` on any fair counterexample to `F(false)`.
        let prop = LtlFormula::F(Box::new(LtlFormula::Atom(AtomPred::False)));
        let fairness = [
            FairnessConstraint::Justice(LtlFormula::Atom(AtomPred::Fired(TransFilter::TransId(
                t_a.0,
            )))),
            FairnessConstraint::Justice(LtlFormula::Atom(AtomPred::Fired(TransFilter::TransId(
                t_b.0,
            )))),
        ];
        let res = check_ltl(&ctx, &prop, &fairness).unwrap();
        assert!(!res.holds);
        let cex = res.counterexample.expect("expected fair lasso");
        let crate::check::ast::TraceKind::Lasso { stem_len } = cex.kind else {
            panic!("expected lasso trace");
        };
        let loop_steps = &cex.steps[stem_len..];
        assert!(
            loop_steps.iter().any(|st| st.trans == t_a)
                && loop_steps.iter().any(|st| st.trans == t_b),
            "reconstructed lasso cycle must cover EVERY acceptance bit (both t_a and t_b), not take short non-accepting t_noop: {loop_steps:?}"
        );
    }

    #[test]
    fn rejects_temporal_fairness_and_handles_64_bit_acceptance_boundary() {
        let mut db = DiagnosticDb::new();
        let s0 = db.intern("t0");
        let u0 = db.add_exec_unit(crate::ir::ExecUnitKind::OsThread, "t0".into(), s0, SourceAnchorId::NONE);
        let mut b = NetBuilder::new();
        let p0 = b.add_place("p0".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let t0 = b.add_transition("t0".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p0, t0, 1);
        b.add_output(t0, p0, 1);
        let net = b.build();
        let graph = explore(&net, &ExploreConfig::default(), &[]);
        let ctx = EvalContext::new(&net, &db, &graph);

        let prop = LtlFormula::Atom(AtomPred::False);

        // 1. Reject temporal and past operators inside FAIR(...).
        assert!(check_ltl(
            &ctx,
            &prop,
            &[FairnessConstraint::Justice(LtlFormula::F(Box::new(
                LtlFormula::Atom(AtomPred::True),
            )))],
        )
        .is_err());
        assert!(check_ltl(
            &ctx,
            &prop,
            &[FairnessConstraint::Compassion {
                trigger: LtlFormula::O(Box::new(LtlFormula::Atom(AtomPred::True))),
                response: LtlFormula::Atom(AtomPred::True),
            }],
        )
        .is_err());

        // 2. Exactly 64 justice bits (0 U-sets in `!false == true`): bit 63 is `false`,
        //    so NO fair path exists and `prop` (`false`) holds vacuously.
        //    Previously `.min(63)` silently dropped bit 63 and reported a spurious counterexample!
        let mut fair64: Vec<FairnessConstraint> = (0..63)
            .map(|_| FairnessConstraint::Justice(LtlFormula::Atom(AtomPred::True)))
            .collect();
        fair64.push(FairnessConstraint::Justice(LtlFormula::Atom(
            AtomPred::False,
        )));
        let res64 = check_ltl(&ctx, &prop, &fair64).unwrap();
        assert!(
            res64.holds,
            "64th acceptance bit (bit 63) must NOT be silently dropped"
        );

        // 3. >64 acceptance bits or >64 compassion bits must return Err rather than silently dropping.
        let mut fair65 = fair64;
        fair65.push(FairnessConstraint::Justice(LtlFormula::Atom(AtomPred::True)));
        assert!(check_ltl(&ctx, &prop, &fair65).is_err());

        let comp65: Vec<FairnessConstraint> = (0..65)
            .map(|_| FairnessConstraint::Compassion {
                trigger: LtlFormula::Atom(AtomPred::False),
                response: LtlFormula::Atom(AtomPred::True),
            })
            .collect();
        assert!(check_ltl(&ctx, &prop, &comp65).is_err());
    }
}
