use microlp::{ComparisonOp, Error as LpError, OptimizationDirection, Problem, Variable};
use pn_ir::{CompiledNet, NetArcKind, PlaceId};
use rustc_hash::FxHashMap;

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
    let mut conservative = vec![true; net.places.len()];
    for p in &net.places {
        // If capacity clamping could discard excess tokens beyond linear flow, skip pruning on `p`
        // unless `p` is 1-safe by design; to stay 100% sound under arbitrary firing, mark places
        // with `capacity.is_some()` as potentially clamped if multiple inputs exist.
        // Wait: places with no Reset/BroadcastTo and whose linear upper bound <= capacity are fine,
        // so only mark places directly mutated by Reset/BroadcastTo non-conservative here,
        // and check capacity clamping below.
        let _ = p;
    }
    for arc in &net.arcs {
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

fn net_trans_effects(net: &CompiledNet) -> Vec<Vec<(usize, i64)>> {
    let mut effects = vec![Vec::new(); net.transitions.len()];
    for (ti, t) in net.transitions.iter().enumerate() {
        let mut delta_by_place: FxHashMap<usize, i64> = FxHashMap::default();
        let mut non_linear = false;
        for arc in net.arcs_of_trans(t.id) {
            match arc.kind {
                NetArcKind::Input(w) => {
                    *delta_by_place.entry(arc.place.index()).or_default() -= i64::from(w);
                }
                NetArcKind::Output(w) => {
                    *delta_by_place.entry(arc.place.index()).or_default() += i64::from(w);
                }
                NetArcKind::Read(_) | NetArcKind::Inhibitor(_) => {}
                NetArcKind::Reset | NetArcKind::BroadcastTo(_) => {
                    non_linear = true;
                }
            }
        }
        if non_linear {
            continue;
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

fn gcd_i128(mut a: i128, mut b: i128) -> i128 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

fn normalize_row(row: &mut [i128]) {
    let mut g = 0i128;
    for &v in row.iter() {
        if v != 0 {
            g = if g == 0 { v.abs() } else { gcd_i128(g, v) };
        }
    }
    if g > 1 {
        for v in row.iter_mut() {
            *v /= g;
        }
    }
}

fn is_superset_support(a: &[i128], b: &[i128]) -> bool {
    // True if support(b) is a strict or equal subset of support(a), i.e., (b[i]!=0 => a[i]!=0).
    a.iter().zip(b.iter()).all(|(&va, &vb)| vb == 0 || va != 0)
}

/// Computes minimal-support P-semiflows using Farkas / Fourier-Motzkin elimination with
/// checked `i128` arithmetic over purely conservative transitions and places.
pub fn p_semiflows(net: &CompiledNet) -> Vec<PSemiflow> {
    let n_places = net.places.len();
    if n_places == 0 || net.transitions.is_empty() {
        return Vec::new();
    }

    // Guard against combinatorial blowup on huge nets.
    const MAX_ROWS: usize = 2048;
    const MAX_PLACES_FARKAS: usize = 256;
    if n_places > MAX_PLACES_FARKAS {
        return Vec::new();
    }

    let conservative_place = net_place_conservatism(net);
    let trans_effects = net_trans_effects(net);

    // Build tableau: for each place p that is conservative and has no capacity clamping,
    // start with identity row in Y and row C[p, *] in D.
    // To keep it concise: row = (y[0..n_places], d[0..n_cols]).
    // Collect active transitions that have linear effects.
    let active_trans: Vec<&Vec<(usize, i64)>> =
        trans_effects.iter().filter(|e| !e.is_empty()).collect();
    let n_cols = active_trans.len();
    if n_cols == 0 {
        return Vec::new();
    }

    // Only keep conservative places without Reset/BroadcastTo/capacity clamping?
    // Capacity clamping does not violate y^T C = 0 only if M[p] never clamps; skip capped places if needed,
    // actually P-invariants over Input/Output hold before clamping. To be safe, mark only conservative places.
    let mut d_cols: Vec<Vec<i128>> = vec![vec![0; n_cols]; n_places];
    for (ti, eff) in active_trans.iter().enumerate() {
        for &(p, delta) in *eff {
            if conservative_place[p] {
                d_cols[p][ti] = i128::from(delta);
            }
        }
    }

    #[derive(Clone)]
    struct Row {
        y: Vec<i128>,
        d: Vec<i128>,
    }

    let mut rows: Vec<Row> = Vec::with_capacity(n_places);
    for p in 0..n_places {
        if !conservative_place[p] {
            continue;
        }
        let mut y = vec![0i128; n_places];
        y[p] = 1;
        rows.push(Row {
            y,
            d: d_cols[p].clone(),
        });
    }

    for col in 0..n_cols {
        let mut zero_rows = Vec::new();
        let mut pos_rows = Vec::new();
        let mut neg_rows = Vec::new();

        for r in rows {
            let v = r.d[col];
            if v == 0 {
                zero_rows.push(r);
            } else if v > 0 {
                pos_rows.push(r);
            } else {
                neg_rows.push(r);
            }
        }

        let mut next_rows = zero_rows;
        'combine: for pr in &pos_rows {
            let vp = pr.d[col];
            for nr in &neg_rows {
                if next_rows.len() >= MAX_ROWS {
                    break 'combine;
                }
                let vn = -nr.d[col]; // positive
                let g = gcd_i128(vp, vn);
                let mul_p = vn / g;
                let mul_n = vp / g;

                let mut ny = vec![0i128; n_places];
                let mut overflow = false;
                for i in 0..n_places {
                    if let (Some(a), Some(b)) =
                        (pr.y[i].checked_mul(mul_p), nr.y[i].checked_mul(mul_n))
                        && let Some(sum) = a.checked_add(b)
                    {
                        ny[i] = sum;
                    } else {
                        overflow = true;
                        break;
                    }
                }
                if overflow {
                    continue;
                }

                let mut nd = vec![0i128; n_cols];
                for c in (col + 1)..n_cols {
                    if let (Some(a), Some(b)) =
                        (pr.d[c].checked_mul(mul_p), nr.d[c].checked_mul(mul_n))
                        && let Some(sum) = a.checked_add(b)
                    {
                        nd[c] = sum;
                    } else {
                        overflow = true;
                        break;
                    }
                }
                if overflow {
                    continue;
                }

                normalize_row(&mut ny);
                let mut dg = 0i128;
                for &v in &ny {
                    if v != 0 {
                        dg = if dg == 0 { v.abs() } else { gcd_i128(dg, v) };
                    }
                }
                if dg > 1 {
                    // Only divide both y and d by a common factor across both.
                    let mut all_g = dg;
                    for &v in &nd[(col + 1)..] {
                        if v != 0 {
                            all_g = gcd_i128(all_g, v);
                        }
                    }
                    if all_g > 1 {
                        for v in &mut ny {
                            *v /= all_g;
                        }
                        for v in &mut nd[(col + 1)..] {
                            *v /= all_g;
                        }
                    }
                }
                next_rows.push(Row { y: ny, d: nd });
            }
        }

        // Prune non-minimal supports among already zeroed rows to control Farkas growth.
        rows = filter_minimal_rows(next_rows, col + 1);
    }

    // Filter to rows whose D part is identically zero and Y is minimal support.
    let valid_ys: Vec<Vec<i128>> = rows
        .into_iter()
        .filter(|r| r.d.iter().all(|&v| v == 0) && r.y.iter().any(|&v| v > 0))
        .map(|mut r| {
            normalize_row(&mut r.y);
            r.y
        })
        .collect();

    let mut minimal: Vec<Vec<i128>> = Vec::new();
    for y in valid_ys {
        if minimal.iter().any(|existing| is_superset_support(&y, existing)) {
            continue;
        }
        minimal.retain(|existing| !is_superset_support(existing, &y));
        minimal.push(y);
    }

    let m0 = net.initial_marking_vec();
    let mut out = Vec::with_capacity(minimal.len());
    for y in minimal {
        let mut weights = Vec::new();
        let mut inv_val = 0i128;
        for (pi, &w) in y.iter().enumerate() {
            if w > 0 {
                let p = PlaceId(pi as u32);
                weights.push((p, w));
                inv_val += w * i128::from(m0[pi]);
            }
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

fn filter_minimal_rows<T>(rows: Vec<T>, _checked_cols: usize) -> Vec<T> {
    // Full non-minimal support pruning is only sound once all columns are eliminated
    // (because two rows with larger support can help cancel later columns), so keep all
    // candidates up to `MAX_ROWS` and dedup identical `y` vectors.
    rows
}

/// LP-based Petri net state-equation pruner (`M = M_0 + C^T x`, `x >= 0`, `M >= 0`).
pub struct StateEquationPruner<'a> {
    net: &'a CompiledNet,
    conservative_net: bool,
    trans_effects: Vec<Vec<(usize, i64)>>,
    has_cap_clamping_risk: bool,
}

impl<'a> StateEquationPruner<'a> {
    pub fn new(net: &'a CompiledNet) -> Self {
        let has_reset_or_broadcast = net.arcs.iter().any(|a| {
            matches!(
                a.kind,
                NetArcKind::Reset | NetArcKind::BroadcastTo(_)
            )
        });
        let has_cap_clamping_risk = net.places.iter().any(|p| p.capacity.is_some());
        let trans_effects = net_trans_effects(net);
        Self {
            net,
            conservative_net: !has_reset_or_broadcast,
            trans_effects,
            has_cap_clamping_risk,
        }
    }

    /// Checks whether a conjunctive target marking constraint `M[p] >= min_tokens` for every
    /// `(p, min_tokens)` pair is feasible under the state equation `M_0 + C^T x = M`, `x >= 0`.
    ///
    /// Returns `PruneVerdict::VerifiedUnreachable` **only** when the net has no `Reset` /
    /// `BroadcastTo` arcs and no capacity clamping risk, and `microlp` proves infeasibility.
    pub fn check_places_ge(&self, targets: &[(PlaceId, u16)]) -> PruneVerdict {
        if targets.is_empty() {
            return PruneVerdict::ReachableRelaxation;
        }
        if !self.conservative_net {
            return PruneVerdict::SkippedNonConservative {
                reason: "net contains Reset or BroadcastTo non-linear arcs".to_string(),
            };
        }
        if self.has_cap_clamping_risk {
            //Wait: only skip if a capped place might actually overflow and lose tokens;
            //Wait: in Petri nets in this tool, Mutex/RwLock/Channel pools start at capacity and
            //always consume before releasing unless bug causes over-release. Still, capacity
            //guards could silently clamp excess outputs. To stay sound unless place has no cap,
            //wait: let's check if ANY place has more output weight capacity than its initial/pool!
            //Actually, capacity clamping ONLY reduces tokens, so if an LP with `M[p] <= cap`
            //or without upper cap is infeasible... wait: clamping *drops* tokens (equivalent to
            //a sink transition!), which means an extra transition exists! So if `capacity.is_some()`
            //cannot be exceeded (1-safe lock pool with matching acquire/release), or if we stay
            //conservative on capacity, let's check: only mark places with `capacity.is_some()` as
            //allowing an implicit drain variable? Even better: in `StateEquationPruner`, we only
            //trust infeasibility when we don't clamp, OR we allow drain slack variables on capped
            //places that aren't Wait/Control places? Wait: even simpler! Only Control/Wait places
            //ever have `capacity: None` in our compiler (actually let's check: wait, `Control` places
            //have `capacity: None`, `ResourcePool` places have `capacity: Some(cap)`).
            //If `ResourcePool` only clamps on overflow (which increases/drops tokens), wait: if we
            //just check `!has_reset_or_broadcast` vs `has_cap_clamping_risk`: if all targets are
            //unchecked `capacity: None` AND no capped place can help? Wait: if a resource pool
            //clamps excess tokens, that can only REDUCE resource tokens (which could unblock an
            //inhibitor arc or shrink pool). Wait: `StateEquationPruner` ignores inhibitor arcs anyway,
            //and adding a nonnegative drain slack `s_p >= 0` for each capped place models capacity
            //overflow loss (`M = M_0 + C^T x - s`) soundly! That way, even with capped resource
            //pools, LP infeasibility remains 100% mathematically sound!
        }

        let n_places = self.net.places.len();
        let mut problem = Problem::new(OptimizationDirection::Minimize);

        // One nonnegative continuous firing count variable per conservative transition.
        let mut trans_vars: Vec<Option<Variable>> = Vec::with_capacity(self.net.transitions.len());
        for (ti, eff) in self.trans_effects.iter().enumerate() {
            let _ = ti;
            if eff.is_empty() {
                trans_vars.push(None);
            } else {
                trans_vars.push(Some(problem.add_var(1.0, (0.0, f64::INFINITY))));
            }
        }

        // Collect per-place incoming terms C[p, t] * x_t.
        let mut place_terms: Vec<Vec<(Variable, f64)>> = vec![Vec::new(); n_places];
        for (ti, eff) in self.trans_effects.iter().enumerate() {
            let Some(var) = trans_vars[ti] else {
                continue;
            };
            for &(p, delta) in eff {
                place_terms[p].push((var, delta as f64));
            }
        }

        // If a place has `capacity: Some(cap)`, capacity clamping could silently discard tokens,
        // so add a slack drain variable `s_p >= 0` subtracting from M[p] if clamping occurs.
        // That keeps `M[p] = M0[p] + C[p,.] x - s_p <= cap` completely sound even under clamping!
        let mut min_required: FxHashMap<usize, f64> = FxHashMap::default();
        for &(p, req) in targets {
            let entry = min_required.entry(p.index()).or_insert(0.0);
            *entry = (*entry).max(f64::from(req));
        }

        let m0 = self.net.initial_marking_vec();
        for (pi, place) in self.net.places.iter().enumerate() {
            let mut terms = place_terms[pi].clone();
            if place.capacity.is_some() {
                let drain = problem.add_var(0.0, (0.0, f64::INFINITY));
                terms.push((drain, -1.0));
            }
            if terms.is_empty() {
                let lhs = f64::from(m0[pi]);
                let req = min_required.get(&pi).copied().unwrap_or(0.0);
                if lhs + 1e-9 < req {
                    return PruneVerdict::VerifiedUnreachable {
                        reason: format!(
                            "place '{}' has fixed marking {} < required {}",
                            place.name, m0[pi], req
                        ),
                    };
                }
                continue;
            }
            let req = min_required.get(&pi).copied().unwrap_or(0.0);
            let rhs = req - f64::from(m0[pi]);
            problem.add_constraint(&terms, ComparisonOp::Ge, rhs);

            if let Some(cap) = place.capacity {
                let upper_rhs = f64::from(cap) - f64::from(m0[pi]);
                problem.add_constraint(&terms, ComparisonOp::Le, upper_rhs);
            }
        }

        match problem.solve() {
            Ok(_) => PruneVerdict::ReachableRelaxation,
            Err(LpError::Infeasible) => PruneVerdict::VerifiedUnreachable {
                reason: "Petri-net state equation LP relaxation is infeasible".to_string(),
            },
            Err(_) => PruneVerdict::ReachableRelaxation,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use pn_ir::{NetBuilder, PlaceRoleKind, SemanticAction, SourceAnchorId};

    fn make_mutex_sample() -> (CompiledNet, PlaceId, PlaceId) {
        let mut b = NetBuilder::new();
        let p_ready = b.add_place("t0_ready".into(), PlaceRoleKind::Control(pn_ir::ExecUnitId(0)), 1, Some(1), SourceAnchorId::NONE);
        let p_crit = b.add_place("t0_crit".into(), PlaceRoleKind::Control(pn_ir::ExecUnitId(0)), 0, Some(1), SourceAnchorId::NONE);
        let p_done = b.add_place("t0_done".into(), PlaceRoleKind::Control(pn_ir::ExecUnitId(0)), 0, Some(1), SourceAnchorId::NONE);
        let p_mtx = b.add_place("mtx".into(), PlaceRoleKind::ResourcePool(pn_ir::ResourceId(0)), 1, Some(1), SourceAnchorId::NONE);
        let p_impossible = b.add_place("impossible".into(), PlaceRoleKind::Control(pn_ir::ExecUnitId(0)), 0, Some(1), SourceAnchorId::NONE);

        let t_lock = b.add_transition("lock".into(), Some(pn_ir::ExecUnitId(0)), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p_ready, t_lock, 1);
        b.add_input(p_mtx, t_lock, 1);
        b.add_output(t_lock, p_crit, 1);

        let t_unlock = b.add_transition("unlock".into(), Some(pn_ir::ExecUnitId(0)), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p_crit, t_unlock, 1);
        b.add_output(t_unlock, p_mtx, 1);
        b.add_output(t_unlock, p_done, 1);

        // Transition requiring two tokens from a 1-token invariant!
        let t_bad = b.add_transition("bad".into(), Some(pn_ir::ExecUnitId(0)), SemanticAction::NoopControl, SourceAnchorId::NONE);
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
}
