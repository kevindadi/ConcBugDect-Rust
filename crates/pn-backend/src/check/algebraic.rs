//! Structural Petri-net linear algebra: Farkas P/T-semiflows, token-pump LP, and
//! relaxed state-equation reachability pruning.
//!
//! # Algorithms & Soundness Invariants
//! - **P-semiflows ([`p_semiflows`])**: Computes minimal-support nonnegative integer
//!   vectors `y >= 0` satisfying `y^T C = 0` via Farkas / Fourier-Motzkin elimination over
//!   conservative places (places never mutated by `Reset` or `BroadcastTo` arcs), while
//!   retaining every transition's linear `Input`/`Output` column on those places. Candidates
//!   are further filtered by `y^T M_0 <= y[p] * cap(p)` so saturating place capacities can
//!   never invalidate `y^T M = y^T M_0`.
//! - **Relaxed State-Equation Pruner ([`StateEquationPruner`])**: Checks feasibility of
//!   `M_0 + C x - drain = M >= target` (`x >= 0`, `drain >= 0` for capped places) over
//!   conservative places. Omitting non-conservative place rows is a sound over-approximation
//!   for unreachability proofs ([`PruneVerdict::VerifiedUnreachable`]).
//! - **T-semiflows ([`t_semiflows`]) & Token Pumps ([`detect_token_pumps`])**: Dual
//!   existential analyses claiming that a reproducible cycle (`C x = 0`) or unbounded
//!   accumulation (`C x >= 0, (C x)_p >= 1`) exists. Because omitting a non-conservative
//!   place row relaxes the incidence system, any transition with `Input`/`Output` arcs
//!   incident to a non-conservative place (as well as any transition directly carrying
//!   `Reset` or `BroadcastTo`) MUST be excluded via [`linear_transitions`] so every retained
//!   transition has ALL of its `Input`/`Output` balance rows strictly enforced.

use microlp::{ComparisonOp, OptimizationDirection, Problem, Variable};
use crate::ir::{CompiledNet, NetArcKind, PlaceId, PlaceRoleKind, TransId};
use rustc_hash::FxHashMap;
use unipn::analysis::invariants::{FarkasLimits, InvariantStatus, p_invariant_status};
use unipn::{
    LinearConstraint, LinearOptDir, LinearProgram, LinearSense, LinearSolution, LinearSolver,
    LinearVarSpec, StateEquationVerdict, check_net_state_equation_reachability,
};

use crate::check::unipn_traits::MicroLpSolver;

/// A minimal-support nonnegative integer vector $y \ge 0$ satisfying $y^T C = 0$
/// over conservative transitions. Every reachable marking preserves $\sum_p y[p] M[p] = \text{const}$.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PSemiflow {
    /// Non-zero `(place, weight)` entries sorted by `PlaceId`.
    pub weights: Vec<(PlaceId, i128)>,
    /// Constant invariant value evaluated at the initial marking $M_0$.
    pub invariant_value: i128,
}

impl PSemiflow {
    /// Evaluates $\sum_p y[p] M[p]$ for an unpacked marking slice.
    pub fn eval(&self, marking: &[u16]) -> i128 {
        self.weights
            .iter()
            .map(|&(p, w)| w * i128::from(marking[p.index()]))
            .sum()
    }

    /// Returns the weight `y[p]` (or `0` if `p` is outside the support of this P-semiflow).
    pub fn weight_of(&self, p: PlaceId) -> i128 {
        self.weights
            .binary_search_by_key(&p, |&(pid, _)| pid)
            .ok()
            .map_or(0, |idx| self.weights[idx].1)
    }

    /// Structural upper bound $\lfloor y^T M_0 / y[p] \rfloor$ on place `p`, if `p` is in support.
    pub fn upper_bound(&self, p: PlaceId) -> Option<i128> {
        let w = self.weight_of(p);
        (w > 0).then(|| self.invariant_value / w)
    }

    /// Returns `true` iff this P-semiflow algebraically proves $M(p_1) \ge 1 \land M(p_2) \ge 1$
    /// is unreachable (i.e., $y[p_1] > 0 \land y[p_2] > 0 \land y[p_1] + y[p_2] > y^T M_0$).
    pub fn proves_mutually_exclusive(&self, p1: PlaceId, p2: PlaceId) -> bool {
        if p1 == p2 {
            return false;
        }
        let w1 = self.weight_of(p1);
        let w2 = self.weight_of(p2);
        w1 > 0 && w2 > 0 && w1.saturating_add(w2) > self.invariant_value
    }
}

/// Returns `true` iff any P-semiflow algebraically proves `p1` and `p2` can never be co-marked.
pub fn are_places_mutually_exclusive(semiflows: &[PSemiflow], p1: PlaceId, p2: PlaceId) -> bool {
    semiflows.iter().any(|inv| inv.proves_mutually_exclusive(p1, p2))
}

/// Attempts to prove that `p1` and `p2` cannot be simultaneously marked (`M[p1]>=1 && M[p2]>=1`)
/// using P-semiflows first, falling back to the LP state-equation relaxation if available.
pub fn prove_pair_unreachable(
    semiflows: &[PSemiflow],
    pruner: Option<&StateEquationPruner<'_>>,
    p1: PlaceId,
    p2: PlaceId,
) -> bool {
    if are_places_mutually_exclusive(semiflows, p1, p2) {
        return true;
    }
    pruner.is_some_and(|p| {
        matches!(
            p.check_places_ge(&[(p1, 1), (p2, 1)]),
            PruneVerdict::VerifiedUnreachable { .. }
        )
    })
}

/// A minimal-support nonnegative integer firing vector $x \ge 0$ satisfying $C x = 0$
/// over linear transitions (reproducible cyclic firing sequence).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TSemiflow {
    /// Non-zero `(transition, firing_count)` entries sorted by `TransId`.
    pub weights: Vec<(TransId, i128)>,
}

/// Structural token-pumping witness $x \ge 0$ with $C x \ge 0$ on all conservative places
/// and $(C x)_{\text{place}} \ge 1$, proving potential unbounded accumulation on `place`.
#[derive(Debug, Clone)]
pub struct TokenPump {
    pub place: PlaceId,
    pub cycle_trans: Vec<(TransId, f64)>,
}

/// Result of querying whether a target place constraint can possibly satisfy the Petri net
/// state equation $M = M_0 + C^T x, x \ge 0, M \ge 0$.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PruneVerdict {
    /// LP relaxation proved no nonnegative firing count vector exists (and net/support is
    /// purely conservative with no Reset, BroadcastTo, or clamping capacity issues).
    VerifiedUnreachable { reason: String },
    /// State equation has a real relaxation solution (candidate may still be spurious or real).
    ReachableRelaxation,
    /// Net uses non-linear features (`Reset`, `BroadcastTo`, capacity clamping) on affected places,
    /// so linear state-equation pruning was skipped for soundness.
    SkippedNonConservative { reason: String },
}

fn net_place_conservatism(net: &CompiledNet) -> Vec<bool> {
    let mut conservative = vec![true; net.num_places()];
    for arc in net.all_arcs() {
        match arc.kind {
            NetArcKind::Reset => {
                if let Some(slot) = conservative.get_mut(arc.place.index()) {
                    *slot = false;
                }
            }
            NetArcKind::BroadcastTo(target) => {
                if let Some(slot) = conservative.get_mut(arc.place.index()) {
                    *slot = false;
                }
                if let Some(slot) = conservative.get_mut(target.index()) {
                    *slot = false;
                }
            }
            _ => {}
        }
    }
    conservative
}

/// Identifies transitions whose entire `Input`/`Output` incidence lies strictly inside
/// conservative places and that carry neither `Reset` nor `BroadcastTo` arcs.
///
/// Excluding transitions incident to `!conservative_place[p]` is required for soundness of
/// existential linear analyses (`t_semiflows`, `detect_token_pumps`): dropping a
/// non-conservative place row would otherwise leave one-shot transitions consuming from
/// that place (e.g., `select!` branch control places) unconstrained in `C x = 0` / `C x >= 0`,
/// creating spurious singleton cycles or false token pumps.
fn linear_transitions(net: &CompiledNet, conservative_place: &[bool]) -> Vec<bool> {
    let mut linear = vec![true; net.num_transitions()];
    for arc in net.all_arcs() {
        let non_linear = match arc.kind {
            NetArcKind::Reset | NetArcKind::BroadcastTo(_) => true,
            NetArcKind::Input(_) | NetArcKind::Output(_) => !conservative_place
                .get(arc.place.index())
                .copied()
                .unwrap_or(false),
            NetArcKind::Read(_) | NetArcKind::Inhibitor(_) => false,
        };
        if non_linear
            && let Some(slot) = linear.get_mut(arc.trans.index())
        {
            *slot = false;
        }
    }
    linear
}

fn net_trans_effects(net: &CompiledNet) -> Vec<Vec<(usize, i64)>> {
    let mut effects = vec![Vec::new(); net.num_transitions()];
    for (ti, t) in net.transitions().iter().enumerate() {
        let mut delta_by_place: FxHashMap<usize, i64> = FxHashMap::default();
        for arc in net.arcs_of_trans(TransId(t.id.index() as u32)) {
            match arc.kind {
                NetArcKind::Input(w) => {
                    *delta_by_place.entry(arc.place.index()).or_default() -= i64::from(w);
                }
                NetArcKind::Output(w) => {
                    *delta_by_place.entry(arc.place.index()).or_default() += i64::from(w);
                }
                NetArcKind::Read(_) | NetArcKind::Inhibitor(_) => {}
                NetArcKind::Reset | NetArcKind::BroadcastTo(_) => {
                    // Non-linear arcs are excluded at the *place* level by
                    // `net_place_conservatism`. Do NOT drop the entire transition
                    // column, because its linear `Input`/`Output` deltas on
                    // conservative places remain active when it fires.
                }
            }
        }
        let mut entries: Vec<(usize, i64)> = delta_by_place
            .into_iter()
            .filter(|&(_, d)| d != 0)
            .collect();
        entries.sort_unstable_by_key(|&(p, _)| p);
        effects[ti] = entries;
    }
    effects
}

/// Computes minimal-support P-semiflows by delegating to UniPN's
/// [`unipn::analysis::invariants::p_semiflows_within`] over conservative places
/// and filtering by [`unipn::analysis::invariants::p_invariant_status`].
pub fn p_semiflows(net: &CompiledNet) -> Vec<PSemiflow> {
    let n_places = net.num_places();
    if n_places == 0 || net.num_transitions() == 0 {
        return Vec::new();
    }

    const MAX_ROWS: usize = 2048;
    const MAX_PLACES_FARKAS: usize = 256;
    if n_places > MAX_PLACES_FARKAS {
        return Vec::new();
    }

    let conservative_place = net_place_conservatism(net);
    let Ok(flows) = unipn::analysis::invariants::p_semiflows_within(
        &net.net,
        |p| conservative_place.get(p.id.index()).copied().unwrap_or(false),
        FarkasLimits { max_rows: MAX_ROWS },
    ) else {
        return Vec::new();
    };

    let m0 = net.initial_marking_vec();
    let mut out = Vec::with_capacity(flows.len());
    for flow in flows {
        if p_invariant_status(&net.net, &flow, &net.initial) != InvariantStatus::Holds {
            continue;
        }
        let mut weights = Vec::with_capacity(flow.len());
        let mut inv_val = 0i128;
        for &(pid, y) in flow.entries() {
            let w = i128::from(y);
            let p = PlaceId(pid.index() as u32);
            weights.push((p, w));
            inv_val += w * i128::from(m0[p.index()]);
        }
        if !weights.is_empty() {
            out.push(PSemiflow {
                weights,
                invariant_value: inv_val,
            });
        }
    }
    out
}

/// Computes minimal-support T-semiflows ($C x = 0, x \ge 0$) by delegating to
/// UniPN's [`unipn::analysis::invariants::t_semiflows`] and retaining only
/// non-trivial flows supported strictly on [`linear_transitions`].
pub fn t_semiflows(net: &CompiledNet) -> Vec<TSemiflow> {
    let n_places = net.num_places();
    let n_trans = net.num_transitions();
    if n_places == 0 || n_trans == 0 {
        return Vec::new();
    }

    const MAX_ROWS: usize = 2048;
    const MAX_TRANS_FARKAS: usize = 256;
    if n_trans > MAX_TRANS_FARKAS {
        return Vec::new();
    }

    let conservative_place = net_place_conservatism(net);
    let linear_trans = linear_transitions(net, &conservative_place);
    let trans_effects = net_trans_effects(net);

    let Ok(flows) = unipn::analysis::invariants::t_semiflows(
        &net.net,
        FarkasLimits { max_rows: MAX_ROWS },
    ) else {
        return Vec::new();
    };

    flows
        .into_iter()
        .filter_map(|flow| {
            let all_linear_and_active = flow.entries().iter().all(|&(tid, _)| {
                let idx = tid.index();
                linear_trans.get(idx).copied().unwrap_or(false)
                    && trans_effects.get(idx).is_some_and(|e| !e.is_empty())
            });
            if !all_linear_and_active {
                return None;
            }
            let weights: Vec<(TransId, i128)> = flow
                .entries()
                .iter()
                .map(|&(tid, w)| (TransId(tid.index() as u32), i128::from(w)))
                .collect();
            (!weights.is_empty()).then_some(TSemiflow { weights })
        })
        .collect()
}

/// Structurally checks whether any conservative resource/channel pool admits a positive
/// token-pumping firing vector $x \ge 0$ supported strictly on [`linear_transitions`] with
/// $(Cx)_q \ge 0$ on all conservative places and $(Cx)_p \ge 1$ (structural unboundedness /
/// backlog growth witness).
pub fn detect_token_pumps(net: &CompiledNet) -> Vec<TokenPump> {
    let n_places = net.num_places();
    let n_trans = net.num_transitions();
    if n_places == 0 || n_trans == 0 {
        return Vec::new();
    }

    let conservative_place = net_place_conservatism(net);
    let linear_trans = linear_transitions(net, &conservative_place);
    let trans_effects = net_trans_effects(net);

    let mut place_terms_idx: Vec<Vec<(usize, f64)>> = vec![Vec::new(); n_places];
    for (ti, eff) in trans_effects.iter().enumerate() {
        if !linear_trans[ti] {
            continue;
        }
        for &(p, delta) in eff {
            if conservative_place[p] {
                place_terms_idx[p].push((ti, delta as f64));
            }
        }
    }

    let mut pumps = Vec::new();
    for (pi, place) in net.places().iter().enumerate() {
        if !conservative_place[pi]
            || !matches!(
                place.label.role,
                PlaceRoleKind::ResourcePool(_) | PlaceRoleKind::ChannelLiveSenders(_)
            )
            || !place_terms_idx[pi].iter().any(|&(_, d)| d > 0.0)
        {
            continue;
        }

        let mut problem = Problem::new(OptimizationDirection::Minimize);
        let mut vars: Vec<Option<Variable>> = vec![None; n_trans];
        for (ti, eff) in trans_effects.iter().enumerate() {
            if linear_trans[ti] && !eff.is_empty() {
                vars[ti] = Some(problem.add_var(1.0, (0.0, f64::INFINITY)));
            }
        }

        for q in 0..n_places {
            if !conservative_place[q] || place_terms_idx[q].is_empty() {
                continue;
            }
            let terms: Vec<(Variable, f64)> = place_terms_idx[q]
                .iter()
                .filter_map(|&(ti, d)| vars[ti].map(|v| (v, d)))
                .collect();
            if terms.is_empty() {
                continue;
            }
            let rhs = if q == pi { 1.0 } else { 0.0 };
            problem.add_constraint(&terms, ComparisonOp::Ge, rhs);
        }

        if let Ok(sol) = problem.solve() {
            let cycle_trans: Vec<(TransId, f64)> = vars
                .iter()
                .enumerate()
                .filter_map(|(ti, opt_v)| {
                    let val = sol[(*opt_v)?];
                    (val > 1e-6).then_some((TransId(ti as u32), val))
                })
                .collect();
            if !cycle_trans.is_empty() {
                pumps.push(TokenPump {
                    place: PlaceId(place.id.index() as u32),
                    cycle_trans,
                });
            }
        }
    }
    pumps
}

/// Threshold above which [`StateEquationPruner`] builds a sparse `unipn::LinearProgram`
/// (`O(|arcs|)`) instead of calling `unipn::check_net_state_equation_reachability`'s dense
/// `O(P * T)` incidence scan.
const MAX_PLACES_UNIPN_DENSE_SE: usize = 256;

/// LP-based Petri net state-equation pruner (`M = M_0 + C^T x`, `x >= 0`, `M >= 0`),
/// delegating LP formulation and relaxation soundness to UniPN's
/// [`check_net_state_equation_reachability`] on nets up to `MAX_PLACES_UNIPN_DENSE_SE`
/// places and using an equivalent sparse [`LinearProgram`] above that threshold.
pub struct StateEquationPruner<'a> {
    net: &'a CompiledNet,
    conservative_place: Vec<bool>,
    sparse_num_vars: usize,
    sparse_place_rows: Vec<Vec<(usize, f64)>>,
}

impl<'a> StateEquationPruner<'a> {
    pub fn new(net: &'a CompiledNet) -> Self {
        let conservative_place = net_place_conservatism(net);
        let (sparse_num_vars, sparse_place_rows) = if net.num_places() > MAX_PLACES_UNIPN_DENSE_SE {
            let n_places = net.num_places();
            let trans_effects = net_trans_effects(net);
            let mut rows: Vec<Vec<(usize, f64)>> = vec![Vec::new(); n_places];
            let mut next_var = 0usize;
            for eff in &trans_effects {
                let mut touched_conservative = false;
                for &(p, delta) in eff {
                    if delta != 0 && conservative_place.get(p).copied().unwrap_or(false) {
                        rows[p].push((next_var, delta as f64));
                        touched_conservative = true;
                    }
                }
                if touched_conservative {
                    next_var += 1;
                }
            }
            (next_var, rows)
        } else {
            (0, Vec::new())
        };
        Self {
            net,
            conservative_place,
            sparse_num_vars,
            sparse_place_rows,
        }
    }

    /// Checks whether a conjunctive target marking constraint `M[p] >= min_tokens` for every
    /// `(p, min_tokens)` pair is feasible under the relaxed state equation
    /// `M_0[p] + C[p,.] x >= req` over conservative places (`x >= 0`).
    pub fn check_places_ge(&self, targets: &[(PlaceId, u16)]) -> PruneVerdict {
        if targets.is_empty() {
            return PruneVerdict::ReachableRelaxation;
        }
        let any_conservative_target = targets.iter().any(|&(p, req)| {
            req > 0
                && self
                    .conservative_place
                    .get(p.index())
                    .copied()
                    .unwrap_or(false)
        });
        if !any_conservative_target {
            return PruneVerdict::SkippedNonConservative {
                reason: "all target places are directly mutated by Reset or BroadcastTo arcs"
                    .to_string(),
            };
        }

        if self.net.num_places() <= MAX_PLACES_UNIPN_DENSE_SE {
            let u_targets: Vec<(unipn::PlaceId, usize)> = targets
                .iter()
                .filter(|&&(p, _)| {
                    self.conservative_place
                        .get(p.index())
                        .copied()
                        .unwrap_or(false)
                })
                .map(|&(p, req)| (unipn::PlaceId(p.index()), usize::from(req)))
                .collect();

            return match check_net_state_equation_reachability(
                &self.net.net,
                &self.net.initial,
                &u_targets,
                &MicroLpSolver,
            ) {
                StateEquationVerdict::ProvenUnreachable => PruneVerdict::VerifiedUnreachable {
                    reason: "Petri-net state equation LP relaxation is infeasible".to_string(),
                },
                StateEquationVerdict::LinearlyFeasible
                | StateEquationVerdict::SkippedUnsupportedProfile { .. }
                | StateEquationVerdict::SolverError(_) => PruneVerdict::ReachableRelaxation,
            };
        }

        let mut min_required: FxHashMap<usize, f64> = FxHashMap::default();
        for &(p, req) in targets {
            let idx = p.index();
            if self.conservative_place.get(idx).copied().unwrap_or(false) {
                let entry = min_required.entry(idx).or_insert(0.0);
                *entry = (*entry).max(f64::from(req));
            }
        }

        let mut constraints = Vec::with_capacity(self.net.num_places());
        for p in 0..self.net.num_places() {
            if !self.conservative_place.get(p).copied().unwrap_or(false) {
                continue;
            }
            let req = min_required.get(&p).copied().unwrap_or(0.0);
            let init_val = self.net.initial.tokens(unipn::PlaceId(p)) as f64;
            let rhs = req - init_val;
            if self.sparse_place_rows[p].is_empty() {
                if rhs > 1e-9 {
                    return PruneVerdict::VerifiedUnreachable {
                        reason: "constant conservative place cannot satisfy target marking"
                            .to_string(),
                    };
                }
                continue;
            }
            constraints.push(LinearConstraint {
                terms: self.sparse_place_rows[p].clone(),
                sense: LinearSense::Ge,
                rhs,
            });
        }

        let lp = LinearProgram {
            direction: LinearOptDir::Minimize,
            vars: vec![
                LinearVarSpec {
                    lower: 0.0,
                    upper: None,
                    obj: 1.0,
                };
                self.sparse_num_vars
            ],
            constraints,
        };
        match MicroLpSolver.solve(&lp) {
            LinearSolution::Infeasible => PruneVerdict::VerifiedUnreachable {
                reason: "Petri-net sparse state equation LP relaxation is infeasible".to_string(),
            },
            LinearSolution::Optimal { .. }
            | LinearSolution::Unbounded
            | LinearSolution::Error(_) => PruneVerdict::ReachableRelaxation,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::{NetBuilder, PlaceRoleKind, SemanticAction, SourceAnchorId};

    fn make_mutex_sample() -> (CompiledNet, PlaceId, PlaceId) {
        let mut b = NetBuilder::new();
        let p_ready = b.add_place("t0_ready".into(), PlaceRoleKind::Control(crate::ir::ExecUnitId(0)), 1, Some(1), SourceAnchorId::NONE);
        let p_crit = b.add_place("t0_crit".into(), PlaceRoleKind::Control(crate::ir::ExecUnitId(0)), 0, Some(1), SourceAnchorId::NONE);
        let p_done = b.add_place("t0_done".into(), PlaceRoleKind::Control(crate::ir::ExecUnitId(0)), 0, Some(1), SourceAnchorId::NONE);
        let p_mtx = b.add_place("mtx".into(), PlaceRoleKind::ResourcePool(crate::ir::ResourceId(0)), 1, Some(1), SourceAnchorId::NONE);
        let p_impossible = b.add_place("impossible".into(), PlaceRoleKind::Control(crate::ir::ExecUnitId(0)), 0, Some(1), SourceAnchorId::NONE);

        let t_lock = b.add_transition("lock".into(), Some(crate::ir::ExecUnitId(0)), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p_ready, t_lock, 1);
        b.add_input(p_mtx, t_lock, 1);
        b.add_output(t_lock, p_crit, 1);

        let t_unlock = b.add_transition("unlock".into(), Some(crate::ir::ExecUnitId(0)), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p_crit, t_unlock, 1);
        b.add_output(t_unlock, p_mtx, 1);
        b.add_output(t_unlock, p_done, 1);

        // Transition requiring two tokens from a 1-token invariant!
        let t_bad = b.add_transition("bad".into(), Some(crate::ir::ExecUnitId(0)), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p_ready, t_bad, 1);
        b.add_input(p_crit, t_bad, 1);
        b.add_output(t_bad, p_impossible, 1);

        (b.build(), p_done, p_impossible)
    }

    #[test]
    fn farkas_finds_conservation_invariants_and_lp_prunes_unreachable() {
        let (net, p_done, p_impossible) = make_mutex_sample();
        let invs = p_semiflows(&net);
        assert!(
            !invs.is_empty(),
            "expected at least one P-semiflow invariant"
        );
        // Check initial marking invariants hold and include control sum p_ready + p_crit + p_done == 1.
        let m0 = net.initial_marking_vec();
        for inv in &invs {
            assert_eq!(inv.eval(&m0), inv.invariant_value);
        }

        let pruner = StateEquationPruner::new(&net);
        assert_eq!(
            pruner.check_places_ge(&[(p_done, 1)]),
            PruneVerdict::ReachableRelaxation
        );
        assert!(matches!(
            pruner.check_places_ge(&[(p_impossible, 1)]),
            PruneVerdict::VerifiedUnreachable { .. }
        ));
    }

    #[test]
    fn farkas_p_semiflows_preserve_incidence_with_weighted_arcs() {
        let mut b = NetBuilder::new();
        let u = crate::ir::ExecUnitId(0);
        let p0 = b.add_place("p0".into(), PlaceRoleKind::Control(u), 6, None, SourceAnchorId::NONE);
        let p1 = b.add_place("p1".into(), PlaceRoleKind::Control(u), 0, None, SourceAnchorId::NONE);
        let p2 = b.add_place("p2".into(), PlaceRoleKind::Control(u), 0, None, SourceAnchorId::NONE);
        let p3 = b.add_place("p3".into(), PlaceRoleKind::Control(u), 0, None, SourceAnchorId::NONE);

        // t0: 2*p0 -> 2*p1 + 3*p2  (delta: p0=-2, p1=+2, p2=+3)
        // Eliminating col t0 combines rows with gcd(ny)=2 that does not divide nd(p2)=3.
        let t0 = b.add_transition("t0".into(), Some(u), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p0, t0, 2);
        b.add_output(t0, p1, 2);
        b.add_output(t0, p2, 3);

        // t1: 2*p1 + 3*p2 -> 2*p0 + 1*p3
        let t1 = b.add_transition("t1".into(), Some(u), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p1, t1, 2);
        b.add_input(p2, t1, 3);
        b.add_output(t1, p0, 2);
        b.add_output(t1, p3, 1);

        // t2: 1*p3 -> 1*p2 (makes p3 non-trivial while keeping weighted incidence)
        let t2 = b.add_transition("t2".into(), Some(u), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p3, t2, 1);
        b.add_output(t2, p2, 1);

        // t3: 2*p2 -> 2*p0
        let t3 = b.add_transition("t3".into(), Some(u), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p2, t3, 2);
        b.add_output(t3, p0, 2);

        let net = b.build();
        let invs = p_semiflows(&net);
        let effs = net_trans_effects(&net);
        for inv in &invs {
            for (ti, eff) in effs.iter().enumerate() {
                let mut dot = 0i128;
                for &(p, w) in &inv.weights {
                    if let Some(&(_, d)) = eff.iter().find(|&&(ep, _)| ep == p.index()) {
                        dot += w * i128::from(d);
                    }
                }
                assert_eq!(
                    dot, 0,
                    "P-semiflow {inv:?} violates y^T C == 0 at transition {ti}: dot={dot}"
                );
            }
        }
    }

    #[test]
    fn p_semiflows_retain_linear_deltas_of_reset_transitions_and_reject_clamped_invariants() {
        // 1. Transition `t_move` moves a token from conservative `p_a` to `p_b` while
        //    also resetting non-conservative `p_eff`. `p_a` alone must NOT be emitted
        //    as a constant P-invariant; only `p_a + p_b == 1` is sound.
        let mut b = NetBuilder::new();
        let u = crate::ir::ExecUnitId(0);
        let p_a = b.add_place("p_a".into(), PlaceRoleKind::Control(u), 1, Some(1), SourceAnchorId::NONE);
        let p_b = b.add_place("p_b".into(), PlaceRoleKind::Control(u), 0, Some(1), SourceAnchorId::NONE);
        let p_eff = b.add_place(
            "p_eff".into(),
            PlaceRoleKind::UncommittedEffect {
                unit: u,
                site: 1,
                kind: crate::ir::UncommittedEffectKind::HeuristicSideEffect,
            },
            1,
            Some(1),
            SourceAnchorId::NONE,
        );
        let t_move = b.add_transition("t_move".into(), Some(u), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p_a, t_move, 1);
        b.add_output(t_move, p_b, 1);
        b.add_arc(p_eff, t_move, NetArcKind::Reset);

        let net = b.build();
        let invs = p_semiflows(&net);
        assert!(
            !invs.iter().any(|inv| inv.weights == vec![(p_a, 1)] || inv.weights == vec![(p_b, 1)]),
            "Reset arc on p_eff must not drop t_move's linear column and emit false singleton P-invariants: {invs:?}"
        );
        assert!(
            invs.iter().any(|inv| inv.weights == vec![(p_a, 1), (p_b, 1)] && inv.invariant_value == 1),
            "expected true invariant p_a + p_b == 1, got {invs:?}"
        );
        // Verify invariant holds after firing t_move (`M1 = [0, 1, 0]`).
        for inv in &invs {
            assert_eq!(inv.eval(&[0, 1, 0]), inv.invariant_value);
        }

        // 2. Capacity clamping: p0(init=1, cap=1) -> p1(init=1, cap=1) can clamp p1
        //    from 2 to 1, decreasing p0 + p1 from 2 to 1; `p_semiflows` must reject it.
        let mut b2 = NetBuilder::new();
        let q0 = b2.add_place("q0".into(), PlaceRoleKind::Control(u), 1, Some(1), SourceAnchorId::NONE);
        let q1 = b2.add_place("q1".into(), PlaceRoleKind::Control(u), 1, Some(1), SourceAnchorId::NONE);
        let t_clamp = b2.add_transition("t_clamp".into(), Some(u), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b2.add_input(q0, t_clamp, 1);
        b2.add_output(t_clamp, q1, 1);
        let net2 = b2.build();
        let invs2 = p_semiflows(&net2);
        assert!(
            invs2.is_empty(),
            "semiflow y=(1,1) with inv_val=2 > cap=1 can violate conservation via clamping and must be rejected: {invs2:?}"
        );
    }

    #[test]
    fn t_semiflows_token_pumps_relaxed_lp_and_p_invariant_mutex_proof() {
        // 1. Two threads sharing a 1-token mutex + unrelated Reset place:
        //    - P-semiflow proves crit0 and crit1 are mutually exclusive.
        //    - Relaxed StateEquationPruner still proves (crit0, crit1) unreachable despite Reset elsewhere.
        let mut b = NetBuilder::new();
        let u0 = crate::ir::ExecUnitId(0);
        let u1 = crate::ir::ExecUnitId(1);
        let r0 = crate::ir::ResourceId(0);
        let mtx = b.add_place("mtx".into(), PlaceRoleKind::ResourcePool(r0), 1, Some(1), SourceAnchorId::NONE);
        let c0_ready = b.add_place("u0_ready".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let c0_crit = b.add_place("u0_crit".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let c1_ready = b.add_place("u1_ready".into(), PlaceRoleKind::Control(u1), 1, Some(1), SourceAnchorId::NONE);
        let c1_crit = b.add_place("u1_crit".into(), PlaceRoleKind::Control(u1), 0, Some(1), SourceAnchorId::NONE);
        let p_aux_reset = b.add_place("aux".into(), PlaceRoleKind::TimerEpoch(u0), 1, Some(1), SourceAnchorId::NONE);

        let t0_acq = b.add_transition("t0_acq".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(c0_ready, t0_acq, 1);
        b.add_input(mtx, t0_acq, 1);
        b.add_output(t0_acq, c0_crit, 1);
        b.add_arc(p_aux_reset, t0_acq, NetArcKind::Reset);

        let t0_rel = b.add_transition("t0_rel".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(c0_crit, t0_rel, 1);
        b.add_output(t0_rel, mtx, 1);
        b.add_output(t0_rel, c0_ready, 1);

        let t1_acq = b.add_transition("t1_acq".into(), Some(u1), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(c1_ready, t1_acq, 1);
        b.add_input(mtx, t1_acq, 1);
        b.add_output(t1_acq, c1_crit, 1);

        let t1_rel = b.add_transition("t1_rel".into(), Some(u1), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(c1_crit, t1_rel, 1);
        b.add_output(t1_rel, mtx, 1);
        b.add_output(t1_rel, c1_ready, 1);

        let net = b.build();
        let p_invs = p_semiflows(&net);
        assert!(
            are_places_mutually_exclusive(&p_invs, c0_crit, c1_crit),
            "P-semiflow mtx + u0_crit + u1_crit == 1 must prove mutual exclusion: {p_invs:?}"
        );
        let pruner = StateEquationPruner::new(&net);
        assert!(
            matches!(
                pruner.check_places_ge(&[(c0_crit, 1), (c1_crit, 1)]),
                PruneVerdict::VerifiedUnreachable { .. }
            ),
            "per-place relaxed LP must still prune conservative pair despite unrelated Reset arc"
        );

        let t_invs = t_semiflows(&net);
        assert!(
            t_invs.iter().any(|ti| ti.weights == vec![(t1_acq, 1), (t1_rel, 1)]),
            "expected minimal T-semiflow (t1_acq=1, t1_rel=1), got {t_invs:?}"
        );

        // 2. Unbounded producer loop pumping tokens into an unbounded channel pool.
        let mut b2 = NetBuilder::new();
        let p_loop = b2.add_place("loop".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let p_chan = b2.add_place("chan".into(), PlaceRoleKind::ResourcePool(r0), 0, Some(16), SourceAnchorId::NONE);
        let t_send = b2.add_transition("send_loop".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b2.add_input(p_loop, t_send, 1);
        b2.add_output(t_send, p_loop, 1);
        b2.add_output(t_send, p_chan, 1);
        let net2 = b2.build();
        let pumps = detect_token_pumps(&net2);
        assert!(
            pumps.iter().any(|p| p.place == p_chan),
            "expected token pump on channel pool, got {pumps:?}"
        );
    }

    #[test]
    fn reset_and_broadcast_subnets_do_not_yield_spurious_t_semiflows_or_token_pumps() {
        let mut b = NetBuilder::new();
        let u0 = crate::ir::ExecUnitId(0);
        let u1 = crate::ir::ExecUnitId(1);
        let r_chan = crate::ir::ResourceId(0);
        let r_cv = crate::ir::ResourceId(1);

        // One-shot select! branch control places mutated by a Reset cancellation arc.
        let p_sel_0 = b.add_place("sel_0".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let p_sel_1 = b.add_place("sel_1".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let p_sel_end = b.add_place("sel_end".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);
        let p_chan = b.add_place("chan".into(), PlaceRoleKind::ResourcePool(r_chan), 0, Some(16), SourceAnchorId::NONE);

        // One-shot step between two resettable places (previously yielded spurious singleton T-semiflow).
        let t_oneshot_step = b.add_transition("oneshot_step".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p_sel_0, t_oneshot_step, 1);
        b.add_output(t_oneshot_step, p_sel_1, 1);

        // One-shot send from a resettable place into conservative p_chan (previously yielded false TokenPump).
        let t_oneshot_send = b.add_transition("oneshot_send".into(), Some(u0), SemanticAction::ChannelSend { unit: u0, res: r_chan }, SourceAnchorId::NONE);
        b.add_input(p_sel_1, t_oneshot_send, 1);
        b.add_output(t_oneshot_send, p_sel_end, 1);
        b.add_output(t_oneshot_send, p_chan, 1);

        // Cancellation transition resetting p_sel_0 and p_sel_1.
        let p_cancel = b.add_place("cancel_trig".into(), PlaceRoleKind::Control(u1), 1, Some(1), SourceAnchorId::NONE);
        let p_cancel_done = b.add_place("cancel_done".into(), PlaceRoleKind::FuncEnd(u1), 0, Some(1), SourceAnchorId::NONE);
        let t_cancel = b.add_transition("cancel".into(), Some(u1), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p_cancel, t_cancel, 1);
        b.add_arc(p_sel_0, t_cancel, NetArcKind::Reset);
        b.add_arc(p_sel_1, t_cancel, NetArcKind::Reset);
        b.add_output(t_cancel, p_cancel_done, 1);

        // Also test a BroadcastTo target place feeding a one-shot transition.
        let p_park = b.add_place("park".into(), PlaceRoleKind::ParkWait { unit: u1, res: r_cv }, 0, Some(1), SourceAnchorId::NONE);
        let p_woke = b.add_place("woke".into(), PlaceRoleKind::Control(u1), 0, Some(1), SourceAnchorId::NONE);
        let t_bcast = b.add_transition("bcast".into(), Some(u1), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p_cancel_done, t_bcast, 1);
        b.add_arc(p_park, t_bcast, NetArcKind::BroadcastTo(p_woke));
        b.add_output(t_bcast, p_cancel_done, 1);

        let t_after_wake = b.add_transition("after_wake".into(), Some(u1), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p_woke, t_after_wake, 1);
        b.add_output(t_after_wake, p_chan, 1);

        let net = b.build();
        let t_invs = t_semiflows(&net);
        assert!(
            t_invs.is_empty(),
            "one-shot transitions touching Reset/BroadcastTo places must NOT produce spurious T-semiflows: {t_invs:?}"
        );
        let pumps = detect_token_pumps(&net);
        assert!(
            pumps.is_empty(),
            "one-shot sends from Reset/BroadcastTo places must NOT produce false TokenPumps: {pumps:?}"
        );
    }

    #[test]
    fn sparse_state_equation_pruner_handles_large_nets() {
        let mut b = NetBuilder::new();
        let u0 = crate::ir::ExecUnitId(0);
        let u1 = crate::ir::ExecUnitId(1);
        let r0 = crate::ir::ResourceId(0);
        let mtx = b.add_place(
            "mtx".into(),
            PlaceRoleKind::ResourcePool(r0),
            1,
            Some(1),
            SourceAnchorId::NONE,
        );
        let c0_ready = b.add_place(
            "u0_ready".into(),
            PlaceRoleKind::Control(u0),
            1,
            Some(1),
            SourceAnchorId::NONE,
        );
        let c0_crit = b.add_place(
            "u0_crit".into(),
            PlaceRoleKind::Control(u0),
            0,
            Some(1),
            SourceAnchorId::NONE,
        );
        let c1_ready = b.add_place(
            "u1_ready".into(),
            PlaceRoleKind::Control(u1),
            1,
            Some(1),
            SourceAnchorId::NONE,
        );
        let c1_crit = b.add_place(
            "u1_crit".into(),
            PlaceRoleKind::Control(u1),
            0,
            Some(1),
            SourceAnchorId::NONE,
        );
        // Pad net beyond MAX_PLACES_UNIPN_DENSE_SE (256) to exercise the sparse LP path.
        for i in 0..255u32 {
            b.add_place(
                format!("pad_{i}"),
                PlaceRoleKind::Control(u0),
                0,
                Some(1),
                SourceAnchorId::NONE,
            );
        }

        let t0_acq = b.add_transition(
            "t0_acq".into(),
            Some(u0),
            SemanticAction::NoopControl,
            SourceAnchorId::NONE,
        );
        b.add_input(c0_ready, t0_acq, 1);
        b.add_input(mtx, t0_acq, 1);
        b.add_output(t0_acq, c0_crit, 1);

        let t1_acq = b.add_transition(
            "t1_acq".into(),
            Some(u1),
            SemanticAction::NoopControl,
            SourceAnchorId::NONE,
        );
        b.add_input(c1_ready, t1_acq, 1);
        b.add_input(mtx, t1_acq, 1);
        b.add_output(t1_acq, c1_crit, 1);

        let net = b.build();
        assert!(net.num_places() > MAX_PLACES_UNIPN_DENSE_SE);
        let pruner = StateEquationPruner::new(&net);
        assert_eq!(
            pruner.check_places_ge(&[(c0_crit, 1)]),
            PruneVerdict::ReachableRelaxation
        );
        assert!(matches!(
            pruner.check_places_ge(&[(c0_crit, 1), (c1_crit, 1)]),
            PruneVerdict::VerifiedUnreachable { .. }
        ));
    }
}
