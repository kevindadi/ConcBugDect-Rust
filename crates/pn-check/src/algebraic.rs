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

use microlp::{ComparisonOp, Error as LpError, OptimizationDirection, Problem, Variable};
use pn_ir::{CompiledNet, NetArcKind, PlaceId, PlaceRoleKind, TransId};
use rustc_hash::{FxHashMap, FxHashSet};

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

/// Identifies transitions whose entire `Input`/`Output` incidence lies strictly inside
/// conservative places and that carry neither `Reset` nor `BroadcastTo` arcs.
///
/// Excluding transitions incident to `!conservative_place[p]` is required for soundness of
/// existential linear analyses (`t_semiflows`, `detect_token_pumps`): dropping a
/// non-conservative place row would otherwise leave one-shot transitions consuming from
/// that place (e.g., `select!` branch control places) unconstrained in `C x = 0` / `C x >= 0`,
/// creating spurious singleton cycles or false token pumps.
fn linear_transitions(net: &CompiledNet, conservative_place: &[bool]) -> Vec<bool> {
    let mut linear = vec![true; net.transitions.len()];
    for arc in &net.arcs {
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
    let mut effects = vec![Vec::new(); net.transitions.len()];
    for (ti, t) in net.transitions.iter().enumerate() {
        let mut delta_by_place: FxHashMap<usize, i64> = FxHashMap::default();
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
                    // Non-linear arcs are excluded at the *place* level by
                    // `net_place_conservatism` (and at the *net* level by
                    // `StateEquationPruner::conservative_net`). Do NOT drop the
                    // entire transition column, because its linear `Input`/`Output`
                    // deltas on conservative places remain active when it fires.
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

        // Deduplicate identical `(y, d[col+1..])` rows to avoid wasting `MAX_ROWS` slots.
        let mut seen_rows: FxHashSet<(Vec<i128>, Vec<i128>)> =
            FxHashSet::with_capacity_and_hasher(next_rows.len(), Default::default());
        rows = next_rows
            .into_iter()
            .filter(|r| seen_rows.insert((r.y.clone(), r.d[(col + 1)..].to_vec())))
            .collect();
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
        if weights.is_empty() {
            continue;
        }
        // Soundness under saturating place capacities: if `y^T M_0 <= y[p] * cap[p]`
        // for every capped place in `support(y)`, then by induction `M[p]` can never
        // exceed `cap[p]` along any firing sequence, so clamping cannot discard tokens
        // and `y^T M = inv_val` holds strictly for all reachable markings.
        let clamp_safe = weights.iter().all(|&(p, w)| {
            net.places[p.index()]
                .capacity
                .is_none_or(|cap| inv_val <= w.saturating_mul(i128::from(cap)))
        });
        if clamp_safe {
            out.push(PSemiflow {
                weights,
                invariant_value: inv_val,
            });
        }
    }
    out
}

/// Computes minimal-support T-semiflows ($C x = 0, x \ge 0$) using dual Farkas /
/// Fourier-Motzkin elimination over strictly linear transitions (excluding transitions
/// carrying `Reset` / `BroadcastTo` arcs or having `Input`/`Output` arcs incident to any
/// non-conservative place). Each T-semiflow identifies a minimal reproducible cyclic firing
/// multiset whose balance rows are enforced across all places.
pub fn t_semiflows(net: &CompiledNet) -> Vec<TSemiflow> {
    let n_places = net.places.len();
    let n_trans = net.transitions.len();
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
    let active_places: Vec<usize> = (0..n_places)
        .filter(|&pi| {
            conservative_place[pi]
                && trans_effects
                    .iter()
                    .enumerate()
                    .any(|(ti, eff)| linear_trans[ti] && eff.iter().any(|&(p, _)| p == pi))
        })
        .collect();
    let n_cols = active_places.len();
    if n_cols == 0 {
        return Vec::new();
    }
    let mut place_to_col = vec![usize::MAX; n_places];
    for (col, &pi) in active_places.iter().enumerate() {
        place_to_col[pi] = col;
    }

    #[derive(Clone)]
    struct Row {
        x: Vec<i128>,
        d: Vec<i128>,
    }

    let mut rows: Vec<Row> = Vec::with_capacity(n_trans);
    for (ti, eff) in trans_effects.iter().enumerate() {
        if !linear_trans[ti] || eff.is_empty() {
            continue;
        }
        let mut x = vec![0i128; n_trans];
        x[ti] = 1;
        let mut d = vec![0i128; n_cols];
        for &(pi, delta) in eff {
            let col = place_to_col[pi];
            if col != usize::MAX {
                d[col] = i128::from(delta);
            }
        }
        rows.push(Row { x, d });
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
                let vn = -nr.d[col];
                let g = gcd_i128(vp, vn);
                let mul_p = vn / g;
                let mul_n = vp / g;

                let mut nx = vec![0i128; n_trans];
                let mut overflow = false;
                for i in 0..n_trans {
                    if let (Some(a), Some(b)) =
                        (pr.x[i].checked_mul(mul_p), nr.x[i].checked_mul(mul_n))
                        && let Some(sum) = a.checked_add(b)
                    {
                        nx[i] = sum;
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

                let mut all_g = 0i128;
                for &v in nx.iter().chain(nd[(col + 1)..].iter()) {
                    if v != 0 {
                        all_g = if all_g == 0 { v.abs() } else { gcd_i128(all_g, v) };
                    }
                }
                if all_g > 1 {
                    for v in &mut nx {
                        *v /= all_g;
                    }
                    for v in &mut nd {
                        *v /= all_g;
                    }
                }
                next_rows.push(Row { x: nx, d: nd });
            }
        }

        let mut seen_rows: FxHashSet<(Vec<i128>, Vec<i128>)> =
            FxHashSet::with_capacity_and_hasher(next_rows.len(), Default::default());
        rows = next_rows
            .into_iter()
            .filter(|r| seen_rows.insert((r.x.clone(), r.d[(col + 1)..].to_vec())))
            .collect();
    }

    let valid_xs: Vec<Vec<i128>> = rows
        .into_iter()
        .filter(|r| r.d.iter().all(|&v| v == 0) && r.x.iter().any(|&v| v > 0))
        .map(|mut r| {
            normalize_row(&mut r.x);
            r.x
        })
        .collect();

    let mut minimal: Vec<Vec<i128>> = Vec::new();
    for x in valid_xs {
        if minimal.iter().any(|existing| is_superset_support(&x, existing)) {
            continue;
        }
        minimal.retain(|existing| !is_superset_support(existing, &x));
        minimal.push(x);
    }

    minimal
        .into_iter()
        .filter_map(|x| {
            let weights: Vec<(TransId, i128)> = x
                .into_iter()
                .enumerate()
                .filter(|&(_, w)| w > 0)
                .map(|(ti, w)| (TransId(ti as u32), w))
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
    let n_places = net.places.len();
    let n_trans = net.transitions.len();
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
    for (pi, place) in net.places.iter().enumerate() {
        if !conservative_place[pi]
            || !matches!(
                place.role,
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
                    place: place.id,
                    cycle_trans,
                });
            }
        }
    }
    pumps
}

/// LP-based Petri net state-equation pruner (`M = M_0 + C^T x`, `x >= 0`, `M >= 0`).
///
/// Uses per-place conservatism: places touched by `Reset`/`BroadcastTo` arcs have their
/// balance rows omitted from the LP relaxation, which remains a 100% sound over-approximation
/// and preserves LP pruning across conservative subnets even when `select!`/`notify_all` exist.
pub struct StateEquationPruner<'a> {
    net: &'a CompiledNet,
    conservative_place: Vec<bool>,
    trans_effects: Vec<Vec<(usize, i64)>>,
}

impl<'a> StateEquationPruner<'a> {
    pub fn new(net: &'a CompiledNet) -> Self {
        let conservative_place = net_place_conservatism(net);
        let trans_effects = net_trans_effects(net);
        Self {
            net,
            conservative_place,
            trans_effects,
        }
    }

    /// Checks whether a conjunctive target marking constraint `M[p] >= min_tokens` for every
    /// `(p, min_tokens)` pair is feasible under the relaxed state equation
    /// `M_0[p] + C[p,.] x - drain_p = M[p]` over conservative places (`x >= 0`, `drain_p >= 0`).
    ///
    /// Bounded places (`capacity: Some(cap)`) include a nonnegative `drain` slack variable so
    /// capacity clamping remains soundly over-approximated. Non-conservative places touched by
    /// `Reset` or `BroadcastTo` arcs are dropped from the LP constraints (a sound relaxation).
    pub fn check_places_ge(&self, targets: &[(PlaceId, u16)]) -> PruneVerdict {
        if targets.is_empty() {
            return PruneVerdict::ReachableRelaxation;
        }
        let any_conservative_target = targets
            .iter()
            .any(|&(p, req)| req > 0 && self.conservative_place.get(p.index()).copied().unwrap_or(false));
        if !any_conservative_target {
            return PruneVerdict::SkippedNonConservative {
                reason: "all target places are directly mutated by Reset or BroadcastTo arcs".to_string(),
            };
        }

        let n_places = self.net.places.len();
        let mut problem = Problem::new(OptimizationDirection::Minimize);

        // One nonnegative continuous firing count variable per transition with linear effects.
        let mut trans_vars: Vec<Option<Variable>> = Vec::with_capacity(self.net.transitions.len());
        for eff in &self.trans_effects {
            if eff.is_empty() {
                trans_vars.push(None);
            } else {
                trans_vars.push(Some(problem.add_var(1.0, (0.0, f64::INFINITY))));
            }
        }

        // Collect per-place incoming terms C[p, t] * x_t for conservative places only.
        let mut place_terms: Vec<Vec<(Variable, f64)>> = vec![Vec::new(); n_places];
        for (ti, eff) in self.trans_effects.iter().enumerate() {
            let Some(var) = trans_vars[ti] else {
                continue;
            };
            for &(p, delta) in eff {
                if self.conservative_place[p] {
                    place_terms[p].push((var, delta as f64));
                }
            }
        }

        // Only enforce target constraints on conservative places (dropping non-conservative
        // targets is a sound over-approximation).
        let mut min_required: FxHashMap<usize, f64> = FxHashMap::default();
        for &(p, req) in targets {
            if self.conservative_place.get(p.index()).copied().unwrap_or(false) {
                let entry = min_required.entry(p.index()).or_insert(0.0);
                *entry = (*entry).max(f64::from(req));
            }
        }

        let m0 = self.net.initial_marking_vec();
        for (pi, place) in self.net.places.iter().enumerate() {
            if !self.conservative_place[pi] {
                continue;
            }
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

    #[test]
    fn farkas_p_semiflows_preserve_incidence_with_weighted_arcs() {
        let mut b = NetBuilder::new();
        let u = pn_ir::ExecUnitId(0);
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
        let u = pn_ir::ExecUnitId(0);
        let p_a = b.add_place("p_a".into(), PlaceRoleKind::Control(u), 1, Some(1), SourceAnchorId::NONE);
        let p_b = b.add_place("p_b".into(), PlaceRoleKind::Control(u), 0, Some(1), SourceAnchorId::NONE);
        let p_eff = b.add_place(
            "p_eff".into(),
            PlaceRoleKind::UncommittedEffect {
                unit: u,
                site: 1,
                kind: pn_ir::UncommittedEffectKind::HeuristicSideEffect,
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
        let u0 = pn_ir::ExecUnitId(0);
        let u1 = pn_ir::ExecUnitId(1);
        let r0 = pn_ir::ResourceId(0);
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
        let u0 = pn_ir::ExecUnitId(0);
        let u1 = pn_ir::ExecUnitId(1);
        let r_chan = pn_ir::ResourceId(0);
        let r_cv = pn_ir::ResourceId(1);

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
}
