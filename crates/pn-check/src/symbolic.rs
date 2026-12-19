use microlp::{ComparisonOp, Error as LpError, OptimizationDirection, Problem, Variable};
use pn_ir::{CompiledNet, DiagnosticDb, NetArcKind, PlaceId, PlaceRoleKind};
use serde::{Deserialize, Serialize};

use crate::algebraic::PruneVerdict;

const MAX_STRUCTURAL_PLACES: usize = 256;
const MAX_SIPHONS: usize = 512;
const MAX_SEARCH_NODES: usize = 20_000;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum SymbolicDeadlockVerdict {
    /// Every minimal siphon in the closed active net either contains a marked trap
    /// or cannot be emptied under the P/T state equation.
    ProvenDeadlockFree { siphons_checked: usize },
    /// Found a minimal siphon that lacks an initially marked trap and can be
    /// emptied under the P/T state equation.
    PotentialDeadlockSiphon {
        siphon_places: Vec<String>,
        detail: String,
    },
    /// Structural proof was skipped or bounded (unsupported arcs, >256 places, or search budget).
    Inconclusive { reason: String },
}

impl SymbolicDeadlockVerdict {
    pub fn short_label(&self) -> String {
        match self {
            SymbolicDeadlockVerdict::ProvenDeadlockFree { .. } => {
                "proven_deadlock_free".to_string()
            }
            SymbolicDeadlockVerdict::PotentialDeadlockSiphon { .. } => {
                "potential_deadlock_siphon".to_string()
            }
            SymbolicDeadlockVerdict::Inconclusive { .. } => "inconclusive".to_string(),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Default)]
struct BitSet256([u64; 4]);

impl BitSet256 {
    fn set(&mut self, idx: usize) {
        self.0[idx >> 6] |= 1u64 << (idx & 63);
    }

    fn clear(&mut self, idx: usize) {
        self.0[idx >> 6] &= !(1u64 << (idx & 63));
    }

    fn contains(&self, idx: usize) -> bool {
        (self.0[idx >> 6] & (1u64 << (idx & 63))) != 0
    }

    fn is_empty(&self) -> bool {
        self.0 == [0; 4]
    }

    fn intersects(&self, other: &Self) -> bool {
        (self.0[0] & other.0[0]) != 0
            || (self.0[1] & other.0[1]) != 0
            || (self.0[2] & other.0[2]) != 0
            || (self.0[3] & other.0[3]) != 0
    }

    fn is_subset_of(&self, other: &Self) -> bool {
        (self.0[0] & !other.0[0]) == 0
            && (self.0[1] & !other.0[1]) == 0
            && (self.0[2] & !other.0[2]) == 0
            && (self.0[3] & !other.0[3]) == 0
    }

    fn iter(&self) -> impl Iterator<Item = usize> + '_ {
        self.0.iter().enumerate().flat_map(|(word_idx, &word)| {
            let mut w = word;
            std::iter::from_fn(move || {
                if w == 0 {
                    None
                } else {
                    let bit = w.trailing_zeros() as usize;
                    w &= w - 1;
                    Some((word_idx << 6) + bit)
                }
            })
        })
    }
}

struct SiphonStructure {
    n_places: usize,
    in_trans: Vec<Vec<usize>>,
    out_trans: Vec<Vec<usize>>,
    pre_mask: Vec<BitSet256>,
    post_mask: Vec<BitSet256>,
    restart_transition: Option<(Vec<usize>, usize)>,
}

impl SiphonStructure {
    fn maximal_siphon(&self, allowed: BitSet256) -> BitSet256 {
        let mut s = allowed;
        loop {
            let mut removed = false;
            for p in 0..self.n_places {
                if !s.contains(p) {
                    continue;
                }
                let fed_outside = self.in_trans[p]
                    .iter()
                    .any(|&t| !self.pre_mask[t].intersects(&s));
                if fed_outside {
                    s.clear(p);
                    removed = true;
                }
            }
            if !removed {
                break;
            }
        }
        s
    }

    fn maximal_trap(&self, siphon: BitSet256) -> BitSet256 {
        let mut trap = siphon;
        loop {
            let mut removed = false;
            for p in 0..self.n_places {
                if !trap.contains(p) {
                    continue;
                }
                let leaks_outside = self.out_trans[p]
                    .iter()
                    .any(|&t| !self.post_mask[t].intersects(&trap));
                if leaks_outside {
                    trap.clear(p);
                    removed = true;
                }
            }
            if !removed {
                break;
            }
        }
        trap
    }
}

struct SearchState {
    found: Vec<BitSet256>,
    nodes: usize,
}

fn enumerate_minimal_siphons(
    st: &SiphonStructure,
    mut must_include: BitSet256,
    allowed: BitSet256,
    acc: &mut SearchState,
) -> Result<(), String> {
    acc.nodes += 1;
    if acc.nodes > MAX_SEARCH_NODES {
        return Err(format!(
            "minimal siphon search exceeded {MAX_SEARCH_NODES} nodes"
        ));
    }

    let s = st.maximal_siphon(allowed);
    if s.is_empty() || !must_include.is_subset_of(&s) {
        return Ok(());
    }
    if acc.found.iter().any(|f| f.is_subset_of(&must_include)) {
        return Ok(());
    }

    loop {
        let mut forced_any = false;
        let mut branch_p: Option<usize> = None;

        for p in s.iter() {
            if must_include.contains(p) {
                continue;
            }
            let mut minus_p = s;
            minus_p.clear(p);
            let sub = st.maximal_siphon(minus_p);
            if !must_include.is_subset_of(&sub) {
                must_include.set(p);
                forced_any = true;
                break;
            }
            if branch_p.is_none() {
                branch_p = Some(p);
            }
        }

        if forced_any {
            if acc.found.iter().any(|f| f.is_subset_of(&must_include)) {
                return Ok(());
            }
            continue;
        }

        if let Some(p) = branch_p {
            let mut without_p = s;
            without_p.clear(p);
            enumerate_minimal_siphons(st, must_include, without_p, acc)?;

            let mut with_p = must_include;
            with_p.set(p);
            return enumerate_minimal_siphons(st, with_p, s, acc);
        }

        // Leaf: `s == must_include`. Verify strict minimality before accepting.
        let is_minimal = s.iter().all(|q| {
            let mut sub = s;
            sub.clear(q);
            st.maximal_siphon(sub).is_empty()
        });
        if is_minimal && !acc.found.iter().any(|f| f.is_subset_of(&s)) {
            acc.found.push(s);
            if acc.found.len() > MAX_SIPHONS {
                return Err(format!("minimal siphon count exceeded {MAX_SIPHONS}"));
            }
        }
        return Ok(());
    }
}

fn can_empty_siphon_lp(net: &CompiledNet, st: &SiphonStructure, siphon: BitSet256) -> bool {
    let n_real_trans = net.transitions.len();
    let n_total_trans = n_real_trans + usize::from(st.restart_transition.is_some());

    let mut effects: Vec<Vec<(usize, f64)>> = vec![Vec::new(); n_total_trans];
    let mut place_effects: Vec<Vec<(usize, f64)>> = vec![Vec::new(); net.places.len()];
    let mut place_raw_outputs: Vec<Vec<(usize, f64)>> = vec![Vec::new(); net.places.len()];

    for ti in 0..n_real_trans {
        let mut delta_by_p: Vec<(usize, i32)> = Vec::new();
        let mut raw_out_by_p: Vec<(usize, u32)> = Vec::new();
        for arc in net.arcs_of_trans(pn_ir::TransId(ti as u32)) {
            let pi = arc.place.index();
            let d = match arc.kind {
                NetArcKind::Input(w) => -(w as i32),
                NetArcKind::Output(w) => {
                    if w > 0 {
                        if let Some(entry) = raw_out_by_p.iter_mut().find(|(p, _)| *p == pi) {
                            entry.1 += u32::from(w);
                        } else {
                            raw_out_by_p.push((pi, u32::from(w)));
                        }
                    }
                    w as i32
                }
                NetArcKind::Read(_) => 0,
                NetArcKind::Inhibitor(_) | NetArcKind::Reset | NetArcKind::BroadcastTo(_) => 0,
            };
            if d != 0 {
                if let Some(entry) = delta_by_p.iter_mut().find(|(p, _)| *p == pi) {
                    entry.1 += d;
                } else {
                    delta_by_p.push((pi, d));
                }
            }
        }
        for (pi, d) in delta_by_p {
            if d != 0 {
                effects[ti].push((pi, d as f64));
                place_effects[pi].push((ti, d as f64));
            }
        }
        for (pi, out_w) in raw_out_by_p {
            place_raw_outputs[pi].push((ti, out_w as f64));
        }
    }

    if let Some((ref inputs, es)) = st.restart_transition {
        let ti = n_real_trans;
        for &inp in inputs {
            if inp == es {
                continue;
            }
            effects[ti].push((inp, -1.0));
            place_effects[inp].push((ti, -1.0));
        }
        if !inputs.contains(&es) {
            effects[ti].push((es, 1.0));
            place_effects[es].push((ti, 1.0));
            place_raw_outputs[es].push((ti, 1.0));
        }
    }

    let mut problem = Problem::new(OptimizationDirection::Minimize);
    let mut x_vars: Vec<Option<Variable>> = Vec::with_capacity(n_total_trans);
    for eff in &effects {
        if eff.is_empty() {
            x_vars.push(None);
        } else {
            x_vars.push(Some(problem.add_var(1.0, (0.0, f64::INFINITY))));
        }
    }

    for (pi, place) in net.places.iter().enumerate() {
        let mut terms: Vec<(Variable, f64)> = place_effects[pi]
            .iter()
            .filter_map(|&(ti, coeff)| x_vars[ti].map(|v| (v, coeff)))
            .collect();
        let m0 = f64::from(place.initial);
        let in_siphon = siphon.contains(pi);

        // Model saturating capacity clamping soundly via a nonnegative drain slack.
        // Inside a siphon, clamping can only discard tokens when a producing transition
        // actually outputs into `pi`, so bound `drain <= sum_t raw_out(pi, t) * x_t`.
        if place.capacity.is_some() {
            if !in_siphon {
                let drain = problem.add_var(0.0, (0.0, f64::INFINITY));
                terms.push((drain, -1.0));
            } else {
                let out_terms: Vec<(Variable, f64)> = place_raw_outputs[pi]
                    .iter()
                    .filter_map(|&(ti, w)| x_vars[ti].map(|v| (v, -w)))
                    .collect();
                if !out_terms.is_empty() {
                    let drain = problem.add_var(0.0, (0.0, f64::INFINITY));
                    terms.push((drain, -1.0));
                    let mut bound_terms = out_terms;
                    bound_terms.push((drain, 1.0));
                    problem.add_constraint(&bound_terms, ComparisonOp::Le, 0.0);
                }
            }
        }

        if terms.is_empty() {
            if in_siphon && place.initial > 0 {
                return false;
            }
            continue;
        }

        if in_siphon {
            problem.add_constraint(&terms, ComparisonOp::Eq, -m0);
        } else {
            problem.add_constraint(&terms, ComparisonOp::Ge, -m0);
            if let Some(cap) = place.capacity {
                problem.add_constraint(&terms, ComparisonOp::Le, f64::from(cap) - m0);
            }
        }
    }

    !matches!(problem.solve(), Err(LpError::Infeasible))
}

/// Runs Siphon/Trap structural deadlock verification on an ordinary P/T net.
///
/// Ordinary acyclic fork-join programs are analyzed over their cyclic completion `N*`
/// where normal termination (`entry_end` and any unjoined `FuncEnd` places) loops back
/// to `entry_start` so normal termination does not induce a false empty siphon.
pub fn analyze_deadlock_structurally(
    net: &CompiledNet,
    _db: &DiagnosticDb,
) -> SymbolicDeadlockVerdict {
    if net.places.is_empty() || net.transitions.is_empty() {
        return SymbolicDeadlockVerdict::Inconclusive {
            reason: "net has no places or transitions".to_string(),
        };
    }
    if net.places.len() > MAX_STRUCTURAL_PLACES {
        return SymbolicDeadlockVerdict::Inconclusive {
            reason: format!(
                "place count {} exceeds structural limit {MAX_STRUCTURAL_PLACES}",
                net.places.len()
            ),
        };
    }

    for p in &net.places {
        if p.capacity == Some(0) {
            return SymbolicDeadlockVerdict::Inconclusive {
                reason: format!("place '{}' has zero capacity", p.name),
            };
        }
        if matches!(p.role, PlaceRoleKind::UnwindSink)
            && net
                .arcs_of_place(p.id)
                .any(|a| matches!(a.kind, NetArcKind::Output(_)))
        {
            return SymbolicDeadlockVerdict::Inconclusive {
                reason: "net contains unwind sink".to_string(),
            };
        }
    }

    for arc in &net.arcs {
        match arc.kind {
            NetArcKind::Input(w) | NetArcKind::Read(w) if w == 1 => {}
            NetArcKind::Output(0) => {
                return SymbolicDeadlockVerdict::Inconclusive {
                    reason: "zero-weight output arc".to_string(),
                };
            }
            NetArcKind::Output(_) => {}
            NetArcKind::Input(w) | NetArcKind::Read(w) => {
                return SymbolicDeadlockVerdict::Inconclusive {
                    reason: format!("non-ordinary input/read arc weight {w}"),
                };
            }
            NetArcKind::Inhibitor(_) => {
                return SymbolicDeadlockVerdict::Inconclusive {
                    reason: "net contains inhibitor arcs".to_string(),
                };
            }
            NetArcKind::Reset => {
                return SymbolicDeadlockVerdict::Inconclusive {
                    reason: "net contains reset arcs".to_string(),
                };
            }
            NetArcKind::BroadcastTo(_) => {
                return SymbolicDeadlockVerdict::Inconclusive {
                    reason: "net contains broadcast arcs".to_string(),
                };
            }
        }
    }

    let n_places = net.places.len();
    let n_real_trans = net.transitions.len();
    let mut in_trans = vec![Vec::new(); n_places];
    let mut out_trans = vec![Vec::new(); n_places];
    let mut pre_mask = vec![BitSet256::default(); n_real_trans];
    let mut post_mask = vec![BitSet256::default(); n_real_trans];

    for (ti, t) in net.transitions.iter().enumerate() {
        for arc in net.arcs_of_trans(t.id) {
            let pi = arc.place.index();
            match arc.kind {
                NetArcKind::Input(_) => {
                    pre_mask[ti].set(pi);
                    if !out_trans[pi].contains(&ti) {
                        out_trans[pi].push(ti);
                    }
                }
                NetArcKind::Output(_) => {
                    post_mask[ti].set(pi);
                    if !in_trans[pi].contains(&ti) {
                        in_trans[pi].push(ti);
                    }
                }
                NetArcKind::Read(_) => {
                    pre_mask[ti].set(pi);
                    post_mask[ti].set(pi);
                    if !out_trans[pi].contains(&ti) {
                        out_trans[pi].push(ti);
                    }
                    if !in_trans[pi].contains(&ti) {
                        in_trans[pi].push(ti);
                    }
                }
                NetArcKind::Inhibitor(_) | NetArcKind::Reset | NetArcKind::BroadcastTo(_) => {}
            }
        }
        if pre_mask[ti].is_empty() {
            return SymbolicDeadlockVerdict::Inconclusive {
                reason: format!("transition '{}' has zero input places", t.name),
            };
        }
    }

    // Cyclic completion closure N*: feed entry_end (and any unjoined FuncEnd) back into entry_start.
    let restart_transition = match (net.entry_start, net.entry_end) {
        (Some(es), Some(ee)) if net.places[es.index()].initial > 0 => {
            let mut inputs = vec![ee.index()];
            for (pi, p) in net.places.iter().enumerate() {
                if pi != ee.index()
                    && matches!(p.role, PlaceRoleKind::FuncEnd(_))
                    && out_trans[pi].is_empty()
                {
                    inputs.push(pi);
                }
            }
            let rt_idx = n_real_trans;
            let mut rt_pre = BitSet256::default();
            let mut rt_post = BitSet256::default();
            for &inp in &inputs {
                rt_pre.set(inp);
                out_trans[inp].push(rt_idx);
            }
            rt_post.set(es.index());
            in_trans[es.index()].push(rt_idx);
            pre_mask.push(rt_pre);
            post_mask.push(rt_post);
            Some((inputs, es.index()))
        }
        _ => None,
    };

    let mut active_places = BitSet256::default();
    for pi in 0..n_places {
        if !in_trans[pi].is_empty() || !out_trans[pi].is_empty() {
            active_places.set(pi);
        }
    }
    if active_places.is_empty() {
        return SymbolicDeadlockVerdict::Inconclusive {
            reason: "active subnet is empty".to_string(),
        };
    }

    let st = SiphonStructure {
        n_places,
        in_trans,
        out_trans,
        pre_mask,
        post_mask,
        restart_transition,
    };

    let mut acc = SearchState {
        found: Vec::new(),
        nodes: 0,
    };
    if let Err(reason) = enumerate_minimal_siphons(&st, BitSet256::default(), active_places, &mut acc)
    {
        return SymbolicDeadlockVerdict::Inconclusive { reason };
    }

    for &siphon in &acc.found {
        let trap = st.maximal_trap(siphon);
        let trap_marked = trap.iter().any(|pi| net.places[pi].initial > 0);
        if trap_marked {
            continue;
        }
        if can_empty_siphon_lp(net, &st, siphon) {
            let siphon_places: Vec<String> = siphon
                .iter()
                .map(|pi| net.places[pi].name.clone())
                .collect();
            let detail = format!(
                "minimal siphon [{}] has no initially marked trap and may be emptied",
                siphon_places.join(", ")
            );
            return SymbolicDeadlockVerdict::PotentialDeadlockSiphon {
                siphon_places,
                detail,
            };
        }
    }

    SymbolicDeadlockVerdict::ProvenDeadlockFree {
        siphons_checked: acc.found.len(),
    }
}

/// k-step LP-based bounded model checker verifying whether a target marking
/// `M[k, p] >= req` can be reached along an enabled firing sequence of length `k = max_k`.
pub struct SymbolicBmc;

impl SymbolicBmc {
    pub fn check_reachable_within_k(
        net: &CompiledNet,
        targets: &[(PlaceId, u16)],
        max_k: usize,
    ) -> PruneVerdict {
        if targets.is_empty() {
            return PruneVerdict::ReachableRelaxation;
        }
        if max_k == 0 {
            let reached = targets
                .iter()
                .all(|&(p, req)| net.places[p.index()].initial >= req);
            return if reached {
                PruneVerdict::ReachableRelaxation
            } else {
                PruneVerdict::VerifiedUnreachable {
                    reason: "target not satisfied at M0 (k=0)".to_string(),
                }
            };
        }
        if net
            .arcs
            .iter()
            .any(|a| matches!(a.kind, NetArcKind::Reset | NetArcKind::BroadcastTo(_)))
        {
            return PruneVerdict::ReachableRelaxation;
        }

        let n_places = net.places.len();
        let n_trans = net.transitions.len();

        let mut pre_of_place: Vec<Vec<(usize, f64)>> = vec![Vec::new(); n_places];
        let mut delta_of_place: Vec<Vec<(usize, f64)>> = vec![Vec::new(); n_places];

        for (ti, t) in net.transitions.iter().enumerate() {
            let mut input_acc: Vec<(usize, u16)> = Vec::new();
            let mut read_acc: Vec<(usize, u16)> = Vec::new();
            let mut delta_acc: Vec<(usize, i32)> = Vec::new();
            for arc in net.arcs_of_trans(t.id) {
                let pi = arc.place.index();
                match arc.kind {
                    NetArcKind::Input(w) => {
                        if let Some(e) = input_acc.iter_mut().find(|(p, _)| *p == pi) {
                            e.1 = e.1.saturating_add(w);
                        } else {
                            input_acc.push((pi, w));
                        }
                        if let Some(e) = delta_acc.iter_mut().find(|(p, _)| *p == pi) {
                            e.1 -= i32::from(w);
                        } else {
                            delta_acc.push((pi, -i32::from(w)));
                        }
                    }
                    NetArcKind::Read(w) => {
                        if let Some(e) = read_acc.iter_mut().find(|(p, _)| *p == pi) {
                            e.1 = e.1.max(w);
                        } else {
                            read_acc.push((pi, w));
                        }
                    }
                    NetArcKind::Output(w) => {
                        if let Some(e) = delta_acc.iter_mut().find(|(p, _)| *p == pi) {
                            e.1 += i32::from(w);
                        } else {
                            delta_acc.push((pi, i32::from(w)));
                        }
                    }
                    NetArcKind::Inhibitor(_) | NetArcKind::Reset | NetArcKind::BroadcastTo(_) => {}
                }
            }
            let mut pre_acc: Vec<(usize, u16)> = input_acc;
            for (pi, rw) in read_acc {
                if let Some(e) = pre_acc.iter_mut().find(|(p, _)| *p == pi) {
                    e.1 = e.1.max(rw);
                } else {
                    pre_acc.push((pi, rw));
                }
            }
            for (pi, w) in pre_acc {
                if w > 0 {
                    pre_of_place[pi].push((ti, f64::from(w)));
                }
            }
            for (pi, d) in delta_acc {
                if d != 0 {
                    delta_of_place[pi].push((ti, d as f64));
                }
            }
        }

        let mut problem = Problem::new(OptimizationDirection::Minimize);

        let mut m_vars: Vec<Vec<Variable>> = Vec::with_capacity(max_k + 1);
        for _ in 0..=max_k {
            let row = (0..n_places)
                .map(|_| problem.add_var(0.0, (0.0, f64::INFINITY)))
                .collect();
            m_vars.push(row);
        }

        for (pi, place) in net.places.iter().enumerate() {
            problem.add_constraint(
                &[(m_vars[0][pi], 1.0)],
                ComparisonOp::Eq,
                f64::from(place.initial),
            );
        }

        for s in 0..max_k {
            let x_row: Vec<Variable> = (0..n_trans)
                .map(|_| problem.add_var(0.0, (0.0, 1.0)))
                .collect();
            if !x_row.is_empty() {
                let sum_terms: Vec<(Variable, f64)> =
                    x_row.iter().map(|&v| (v, 1.0)).collect();
                problem.add_constraint(&sum_terms, ComparisonOp::Le, 1.0);
            }

            for (pi, place) in net.places.iter().enumerate() {
                // Enabling constraint: sum_t pre(p, t) * x[s, t] - m[s, p] <= 0.
                if !pre_of_place[pi].is_empty() {
                    let mut en_terms: Vec<(Variable, f64)> = pre_of_place[pi]
                        .iter()
                        .map(|&(ti, w)| (x_row[ti], w))
                        .collect();
                    en_terms.push((m_vars[s][pi], -1.0));
                    problem.add_constraint(&en_terms, ComparisonOp::Le, 0.0);
                }

                // State transition: m[s+1, p] - m[s, p] - sum_t delta(p, t)*x[s, t] (+ drain) == 0.
                let mut eq_terms: Vec<(Variable, f64)> = Vec::with_capacity(
                    delta_of_place[pi].len() + 3,
                );
                eq_terms.push((m_vars[s + 1][pi], 1.0));
                eq_terms.push((m_vars[s][pi], -1.0));
                for &(ti, d) in &delta_of_place[pi] {
                    eq_terms.push((x_row[ti], -d));
                }
                if let Some(cap) = place.capacity {
                    let drain = problem.add_var(0.0, (0.0, f64::INFINITY));
                    eq_terms.push((drain, 1.0));
                    problem.add_constraint(
                        &[(m_vars[s + 1][pi], 1.0)],
                        ComparisonOp::Le,
                        f64::from(cap),
                    );
                }
                problem.add_constraint(&eq_terms, ComparisonOp::Eq, 0.0);
            }
        }

        // Enforce target marking at step `max_k` (any shorter reachable path can pad x_t = 0).
        let mut req_by_place: rustc_hash::FxHashMap<usize, u16> = Default::default();
        for &(p, req) in targets {
            let e = req_by_place.entry(p.index()).or_insert(0);
            *e = (*e).max(req);
        }
        for (pi, req) in req_by_place {
            problem.add_constraint(
                &[(m_vars[max_k][pi], 1.0)],
                ComparisonOp::Ge,
                f64::from(req),
            );
        }

        match problem.solve() {
            Ok(_) => PruneVerdict::ReachableRelaxation,
            Err(LpError::Infeasible) => PruneVerdict::VerifiedUnreachable {
                reason: format!(
                    "target unreachable within k={max_k} step(s) under symbolic LP BMC"
                ),
            },
            Err(_) => PruneVerdict::ReachableRelaxation,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use pn_ir::{ExecUnitId, NetBuilder, ResourceId, SemanticAction, SourceAnchorId};

    fn build_two_mutex_fork_join_net(reversed_t2: bool) -> CompiledNet {
        let db = DiagnosticDb::new();
        let mut net = NetBuilder::new();
        let u0 = ExecUnitId(0);
        let u1 = ExecUnitId(1);
        let u2 = ExecUnitId(2);
        let r_a = ResourceId(0);
        let r_b = ResourceId(1);

        let a = net.add_place(
            "Mutex_A".into(),
            PlaceRoleKind::ResourcePool(r_a),
            1,
            Some(1),
            SourceAnchorId::NONE,
        );
        let b = net.add_place(
            "Mutex_B".into(),
            PlaceRoleKind::ResourcePool(r_b),
            1,
            Some(1),
            SourceAnchorId::NONE,
        );

        let main_start = net.add_place(
            "main_start".into(),
            PlaceRoleKind::FuncStart(u0),
            1,
            Some(1),
            SourceAnchorId::NONE,
        );
        let main_joined = net.add_place(
            "main_joined".into(),
            PlaceRoleKind::Control(u0),
            0,
            Some(1),
            SourceAnchorId::NONE,
        );
        let main_end = net.add_place(
            "main_end".into(),
            PlaceRoleKind::FuncEnd(u0),
            0,
            Some(1),
            SourceAnchorId::NONE,
        );
        net.entry_start = Some(main_start);
        net.entry_end = Some(main_end);

        let mut add_worker = |u: ExecUnitId, name: &str, first: PlaceId, second: PlaceId| {
            let s = net.add_place(
                format!("{name}_start"),
                PlaceRoleKind::FuncStart(u),
                0,
                Some(1),
                SourceAnchorId::NONE,
            );
            let h1 = net.add_place(
                format!("{name}_hold1"),
                PlaceRoleKind::Control(u),
                0,
                Some(1),
                SourceAnchorId::NONE,
            );
            let h2 = net.add_place(
                format!("{name}_hold2"),
                PlaceRoleKind::Control(u),
                0,
                Some(1),
                SourceAnchorId::NONE,
            );
            let r1 = net.add_place(
                format!("{name}_rel1"),
                PlaceRoleKind::Control(u),
                0,
                Some(1),
                SourceAnchorId::NONE,
            );
            let e = net.add_place(
                format!("{name}_end"),
                PlaceRoleKind::FuncEnd(u),
                0,
                Some(1),
                SourceAnchorId::NONE,
            );

            let acq1 = net.add_transition(
                format!("{name}_acq1"),
                Some(u),
                SemanticAction::NoopControl,
                SourceAnchorId::NONE,
            );
            net.add_input(s, acq1, 1);
            net.add_input(first, acq1, 1);
            net.add_output(acq1, h1, 1);

            let acq2 = net.add_transition(
                format!("{name}_acq2"),
                Some(u),
                SemanticAction::NoopControl,
                SourceAnchorId::NONE,
            );
            net.add_input(h1, acq2, 1);
            net.add_input(second, acq2, 1);
            net.add_output(acq2, h2, 1);

            let rel2 = net.add_transition(
                format!("{name}_rel2"),
                Some(u),
                SemanticAction::NoopControl,
                SourceAnchorId::NONE,
            );
            net.add_input(h2, rel2, 1);
            net.add_output(rel2, r1, 1);
            net.add_output(rel2, second, 1);

            let rel1 = net.add_transition(
                format!("{name}_rel1"),
                Some(u),
                SemanticAction::NoopControl,
                SourceAnchorId::NONE,
            );
            net.add_input(r1, rel1, 1);
            net.add_output(rel1, e, 1);
            net.add_output(rel1, first, 1);
            (s, e)
        };

        let (t1_s, t1_e) = add_worker(u1, "w1", a, b);
        let (t2_s, t2_e) = if reversed_t2 {
            add_worker(u2, "w2", b, a)
        } else {
            add_worker(u2, "w2", a, b)
        };

        let spawn = net.add_transition(
            "main_spawn".into(),
            Some(u0),
            SemanticAction::NoopControl,
            SourceAnchorId::NONE,
        );
        net.add_input(main_start, spawn, 1);
        net.add_output(spawn, main_joined, 1);
        net.add_output(spawn, t1_s, 1);
        net.add_output(spawn, t2_s, 1);

        let join = net.add_transition(
            "main_join".into(),
            Some(u0),
            SemanticAction::NoopControl,
            SourceAnchorId::NONE,
        );
        net.add_input(main_joined, join, 1);
        net.add_input(t1_e, join, 1);
        net.add_input(t2_e, join, 1);
        net.add_output(join, main_end, 1);

        let _ = db;
        net.build()
    }

    #[test]
    fn siphon_trap_proves_ordered_mutex_net_deadlock_free_and_flags_ab_ba_siphon() {
        let db = DiagnosticDb::new();
        let ordered = build_two_mutex_fork_join_net(false);
        let v_ord = analyze_deadlock_structurally(&ordered, &db);
        assert!(
            matches!(v_ord, SymbolicDeadlockVerdict::ProvenDeadlockFree { siphons_checked } if siphons_checked > 0),
            "expected ordered 2-mutex fork-join net to be proven deadlock-free, got {v_ord:?}"
        );

        let ab_ba = build_two_mutex_fork_join_net(true);
        let v_dl = analyze_deadlock_structurally(&ab_ba, &db);
        match v_dl {
            SymbolicDeadlockVerdict::PotentialDeadlockSiphon { siphon_places, .. } => {
                assert!(
                    siphon_places.iter().any(|n| n == "Mutex_A")
                        && siphon_places.iter().any(|n| n == "Mutex_B"),
                    "AB-BA bad siphon should include both mutexes: {siphon_places:?}"
                );
            }
            other => panic!("expected PotentialDeadlockSiphon on AB-BA net, got {other:?}"),
        }
    }

    #[test]
    fn symbolic_bmc_k_step_prunes_spurious_one_step_borrowing_cycle() {
        let build = |init_a: u16| {
            let mut net = NetBuilder::new();
            let p_a = net.add_place(
                "p_a".into(),
                PlaceRoleKind::Control(ExecUnitId(0)),
                init_a,
                Some(1),
                SourceAnchorId::NONE,
            );
            let p_b = net.add_place(
                "p_b".into(),
                PlaceRoleKind::Control(ExecUnitId(0)),
                0,
                Some(1),
                SourceAnchorId::NONE,
            );
            let p_goal = net.add_place(
                "p_goal".into(),
                PlaceRoleKind::Control(ExecUnitId(0)),
                0,
                Some(1),
                SourceAnchorId::NONE,
            );

            let t1 = net.add_transition(
                "t1".into(),
                Some(ExecUnitId(0)),
                SemanticAction::NoopControl,
                SourceAnchorId::NONE,
            );
            net.add_input(p_a, t1, 1);
            net.add_output(t1, p_b, 1);
            net.add_output(t1, p_goal, 1);

            let t2 = net.add_transition(
                "t2".into(),
                Some(ExecUnitId(0)),
                SemanticAction::NoopControl,
                SourceAnchorId::NONE,
            );
            net.add_input(p_b, t2, 1);
            net.add_output(t2, p_a, 1);

            (net.build(), p_goal)
        };

        let (net_unreach, goal_unreach) = build(0);
        assert_eq!(
            crate::algebraic::StateEquationPruner::new(&net_unreach)
                .check_places_ge(&[(goal_unreach, 1)]),
            PruneVerdict::ReachableRelaxation,
            "state-equation LP alone accepts borrowing cycle x1=1, x2=1"
        );
        assert!(
            matches!(
                SymbolicBmc::check_reachable_within_k(&net_unreach, &[(goal_unreach, 1)], 4),
                PruneVerdict::VerifiedUnreachable { .. }
            ),
            "k-step LP BMC must reject spurious borrowing cycle when p_a=0"
        );

        let (net_reach, goal_reach) = build(1);
        assert_eq!(
            SymbolicBmc::check_reachable_within_k(&net_reach, &[(goal_reach, 1)], 4),
            PruneVerdict::ReachableRelaxation,
            "genuinely reachable target (p_a=1) must remain ReachableRelaxation"
        );
    }

    #[test]
    fn siphon_trap_does_not_prove_deadlock_free_under_capacity_clamping() {
        let db = DiagnosticDb::new();
        let mut b = NetBuilder::new();
        let u0 = ExecUnitId(0);
        let es = b.add_place("es".into(), PlaceRoleKind::FuncStart(u0), 1, Some(1), SourceAnchorId::NONE);
        let p1 = b.add_place("p1".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let p2 = b.add_place("p2".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let r = b.add_place("r".into(), PlaceRoleKind::ResourcePool(ResourceId(0)), 1, Some(1), SourceAnchorId::NONE);
        let ee = b.add_place("ee".into(), PlaceRoleKind::FuncEnd(u0), 0, Some(1), SourceAnchorId::NONE);
        b.entry_start = Some(es);
        b.entry_end = Some(ee);

        // t1 clamps r: 1 + 1 -> 1.
        let t1 = b.add_transition("t1".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(es, t1, 1);
        b.add_output(t1, p1, 1);
        b.add_output(t1, r, 1);

        // t2 consumes r -> 0.
        let t2 = b.add_transition("t2".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p1, t2, 1);
        b.add_input(r, t2, 1);
        b.add_output(t2, p2, 1);

        // t3 deadlocks because r == 0.
        let t3 = b.add_transition("t3".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        b.add_input(p2, t3, 1);
        b.add_input(r, t3, 1);
        b.add_output(t3, ee, 1);
        b.add_output(t3, r, 1);

        let net = b.build();
        let verdict = analyze_deadlock_structurally(&net, &db);
        assert!(
            !matches!(verdict, SymbolicDeadlockVerdict::ProvenDeadlockFree { .. }),
            "deadlocking net with capacity clamping must NOT be proven deadlock-free, got {verdict:?}"
        );
    }

    #[test]
    fn symbolic_bmc_handles_read_plus_input_on_same_place() {
        let mut b = NetBuilder::new();
        let u0 = ExecUnitId(0);
        let p_in = b.add_place("p_in".into(), PlaceRoleKind::Control(u0), 1, Some(1), SourceAnchorId::NONE);
        let p_goal = b.add_place("p_goal".into(), PlaceRoleKind::Control(u0), 0, Some(1), SourceAnchorId::NONE);
        let t = b.add_transition("t".into(), Some(u0), SemanticAction::NoopControl, SourceAnchorId::NONE);
        // Place Read(1) before Input(1) to verify max(1, 1) == 1 (not 1 + 1 == 2).
        b.add_arc(p_in, t, NetArcKind::Read(1));
        b.add_input(p_in, t, 1);
        b.add_output(t, p_goal, 1);
        let net = b.build();
        assert_eq!(
            SymbolicBmc::check_reachable_within_k(&net, &[(p_goal, 1)], 1),
            PruneVerdict::ReachableRelaxation,
            "Read(1)+Input(1) on place with 1 token must remain enabled in SymbolicBmc"
        );
    }
}
