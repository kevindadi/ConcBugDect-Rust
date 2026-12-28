//! Non-transitive PTA `AllocId` resource unification and inverted alias lookup.
//!
//! This module resolves sets of concurrency-primitive [`AliasKey`]s into canonical abstract
//! resources ([`AllocResourcePlan`]) without transitive Union-Find collapse across may-alias
//! bridge keys:
//! 1. Collects raw object keys from [`PointsToIndex::points_to`] and
//!    [`PointsToIndex::type_param_groups`], linking overlapping projections non-transitively.
//! 2. Snapshots PTA-resolved objects before same-`(func_id, local)` inheritance so sibling
//!    field projections never cascade through a broader whole-object key, then constructs
//!    non-transitive `Fallback` links for remaining unknown-provenance keys (including
//!    broader overlapping inherited keys).
//! 3. Reduces the `(candidates <-> ObjectKey)` bipartite graph to its Sperner antichain of
//!    inclusion-maximal owner sets while preserving `is_summary` groups against non-summary
//!    supersets and retaining subsumed `AllocId`s for [`InvertedAliasLookup`].

use ena::unify::{InPlaceUnificationTable, UnifyKey};
use crate::ir::{AliasKey, AliasPath, PointsToIndex};
use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
struct UnknownKey(u32);

impl UnifyKey for UnknownKey {
    type Value = ();
    fn index(&self) -> u32 {
        self.0
    }
    fn from_index(u: u32) -> Self {
        Self(u)
    }
    fn tag() -> &'static str {
        "UnknownKey"
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum ObjectKey {
    Alloc(u32),
    TypeParam {
        group: u32,
        proj: AliasPath,
    },
    Fallback(u32),
}

/// A canonical abstract resource derived directly from PTA `AllocId`s (without
/// transitive Union-Find collapse across may-alias bridge keys).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedResource {
    /// Underlying canonical PTA `AllocId`s (from `PointsToIndex::points_to`) represented by
    /// this resource. Empty for pure type-param or unknown-provenance fallbacks.
    pub alloc_ids: Vec<u32>,
    /// Additional PTA `AllocId`s belonging to strictly-subsumed owner-set groups covered by
    /// this maximal resource (e.g., function-local wrapper `Var` allocations). Retained so
    /// [`InvertedAliasLookup`] queries matching only a subsumed `AllocId` still resolve cleanly.
    pub subsumed_alloc_ids: Vec<u32>,
    /// Candidate indices (in `0..candidates.len()`) whose points-to set maps to
    /// this resource, in ascending order.
    pub members: Vec<usize>,
    /// True iff any canonical `alloc_id` in `alloc_ids` is marked in `pts.summary_allocs`.
    pub is_summary: bool,
}

impl ResolvedResource {
    /// Returns all `AllocId`s (canonical plus strictly subsumed) that should resolve to this
    /// resource in [`InvertedAliasLookup`].
    pub fn lookup_alloc_ids(&self) -> Vec<u32> {
        let mut out = self.alloc_ids.clone();
        for &id in &self.subsumed_alloc_ids {
            if !out.contains(&id) {
                out.push(id);
            }
        }
        out
    }
}

/// Non-transitive resource allocation plan over a set of candidate `AliasKey`s.
#[derive(Debug, Clone)]
pub struct AllocResourcePlan {
    /// Canonical resources to instantiate in deterministic order.
    pub resources: Vec<ResolvedResource>,
    /// For each candidate `i`, the list of resource indices in `self.resources` that
    /// `candidates[i]` may refer to (`len() == 1` => single-target must-alias;
    /// `len() > 1` => multi-target may-alias).
    pub candidate_resources: Vec<Vec<usize>>,
    /// Number of cross-function unknown-provenance merges performed when
    /// `conservative_on_empty` is enabled.
    pub conservative_merges: usize,
}

/// Resolve `candidates` directly to canonical abstract resources keyed by PTA
/// `AllocId`s rather than running transitive Union-Find over receiver keys.
///
/// Properties:
/// - **Zero transitive collapse**: a bridge key with `pts = {A, B}` connects to
///   both `A` and `B` without merging disjoint allocations `A` and `B`, for ANY
///   number of keys and across ALL primitive kinds.
/// - **Wrapper-slot hygiene**: local-private wrapper `AllocId`s (such as a receiver
///   local's own `CiKey::Var` or a single-closure capture slot emitted alongside a
///   shared heap `AllocId`) are pruned when the candidate already shares a multi-owner
///   object; twin `AllocId`s owned by the exact same candidate subset collapse to one
///   canonical resource.
/// - **Per-allocation summary precision**: `is_summary` is evaluated per canonical
///   resource's own `alloc_ids`, so a bridge between a singleton lock and a loop
///   summary lock never inflates the singleton lock's capacity.
/// - **Unknown-provenance fallback**: keys with empty `points_to` and no
///   `type_param_groups` preserve same-`(func_id, local)` field/index disambiguation
///   and optional cross-function `conservative_on_empty` merging.
pub fn resolve_alloc_resources(
    candidates: &[AliasKey],
    pts: &PointsToIndex,
    conservative_on_empty: bool,
) -> AllocResourcePlan {
    let n = candidates.len();
    if n == 0 {
        return AllocResourcePlan {
            resources: Vec::new(),
            candidate_resources: Vec::new(),
            conservative_merges: 0,
        };
    }

    // 1. Collect raw ObjectKeys per candidate from PTA `points_to` and `type_param_groups`.
    let mut raw_objs: Vec<SmallVec<[ObjectKey; 4]>> = vec![SmallVec::new(); n];
    let mut by_tparam_group: FxHashMap<u32, SmallVec<[usize; 4]>> = FxHashMap::default();
    for (idx, ak) in candidates.iter().enumerate() {
        if let Some(bm) = pts.points_to.get(ak) {
            for alloc in bm.iter() {
                raw_objs[idx].push(ObjectKey::Alloc(alloc));
            }
        }
        if let Some(&tp) = pts.type_param_groups.get(ak) {
            raw_objs[idx].push(ObjectKey::TypeParam {
                group: tp,
                proj: ak.proj,
            });
            by_tparam_group.entry(tp).or_default().push(idx);
        }
    }

    // 1b. Non-transitive projection overlap within each `type_param_group`:
    //     attach broader/wildcard/truncated keys (e.g. `[]` or `[Index]`) to every
    //     overlapping more-specific `TypeParam` object (`[Field(0)]`, `[ConstIndex(0)]`)
    //     so whole-vs-field and wildcard-vs-const-index keys soundly alias without
    //     transitively merging disjoint sibling projections.
    for (&tp, group) in &by_tparam_group {
        for &i in group {
            let pi = candidates[i].proj;
            for &j in group {
                if i == j {
                    continue;
                }
                let pj = candidates[j].proj;
                if pi == pj || !pi.may_overlap(&pj) {
                    continue;
                }
                if pi.is_more_general_than(&pj) || !pj.is_more_general_than(&pi) {
                    let obj = ObjectKey::TypeParam { group: tp, proj: pj };
                    if !raw_objs[i].contains(&obj) {
                        raw_objs[i].push(obj);
                    }
                }
            }
        }
    }

    // 2. Propagate resolved objects across overlapping same-(func_id, local) keys
    //    when one candidate lacks PTA entries, and group remaining unknown-provenance keys
    //    non-transitively (exact-path Union-Find + broader-to-narrower Fallback links).
    //
    //    CRITICAL: Snapshot `raw_objs` BEFORE inheritance so an inherited object written to
    //    a broader key (e.g., `[]` inheriting from `[Field(1)]`) never cascades in-place to
    //    a disjoint sibling key (`[Field(0)]`).
    let mut by_local: FxHashMap<(u32, u32), SmallVec<[usize; 4]>> = FxHashMap::default();
    for (idx, ak) in candidates.iter().enumerate() {
        by_local.entry((ak.func_id, ak.local)).or_default().push(idx);
    }

    let pta_objs = raw_objs.clone();
    for group in by_local.values() {
        for &i in group {
            if !pta_objs[i].is_empty() {
                continue;
            }
            let mut inherited: SmallVec<[ObjectKey; 4]> = SmallVec::new();
            for &j in group {
                if i == j || pta_objs[j].is_empty() {
                    continue;
                }
                if candidates[i].proj.may_overlap(&candidates[j].proj) {
                    for &obj in &pta_objs[j] {
                        if !inherited.contains(&obj) {
                            inherited.push(obj);
                        }
                    }
                }
            }
            raw_objs[i] = inherited;
        }
    }

    let unknown_indices: Vec<usize> = (0..n).filter(|&i| raw_objs[i].is_empty()).collect();
    let mut conservative_merges = 0usize;
    if !unknown_indices.is_empty() {
        let mut uf: InPlaceUnificationTable<UnknownKey> = InPlaceUnificationTable::new();
        let ukeys: Vec<UnknownKey> = (0..unknown_indices.len())
            .map(|_| uf.new_key(()))
            .collect();
        let mut unk_pos: FxHashMap<usize, usize> = FxHashMap::default();
        for (pos, &ci) in unknown_indices.iter().enumerate() {
            unk_pos.insert(ci, pos);
        }

        // Exact-path same-(func_id, local) unknown keys unify into one equivalence class.
        for group in by_local.values() {
            for gi in 0..group.len() {
                let ci = group[gi];
                let Some(&pi) = unk_pos.get(&ci) else {
                    continue;
                };
                for &cj in &group[(gi + 1)..] {
                    let Some(&pj) = unk_pos.get(&cj) else {
                        continue;
                    };
                    if candidates[ci].proj == candidates[cj].proj {
                        uf.union(ukeys[pi], ukeys[pj]);
                    }
                }
            }
        }

        // Optional conservative cross-function merge for identical-path unknown keys.
        if conservative_on_empty {
            for p1 in 0..unknown_indices.len() {
                let c1 = unknown_indices[p1];
                let a = &candidates[c1];
                if a.has_coroutine_slot() {
                    continue;
                }
                for p2 in (p1 + 1)..unknown_indices.len() {
                    let c2 = unknown_indices[p2];
                    let b = &candidates[c2];
                    if a.func_id == b.func_id || b.has_coroutine_slot() {
                        continue;
                    }
                    if a.proj == b.proj && uf.find(ukeys[p1]) != uf.find(ukeys[p2]) {
                        uf.union(ukeys[p1], ukeys[p2]);
                        conservative_merges += 1;
                    }
                }
            }
        }

        let mut root_to_cid: FxHashMap<u32, u32> = FxHashMap::default();
        let mut next_cid = 0u32;
        let mut unk_cids: Vec<u32> = Vec::with_capacity(unknown_indices.len());
        for (pos, &ci) in unknown_indices.iter().enumerate() {
            let root = uf.find(ukeys[pos]).index();
            let cid = *root_to_cid.entry(root).or_insert_with(|| {
                let id = next_cid;
                next_cid += 1;
                id
            });
            unk_cids.push(cid);
            raw_objs[ci].push(ObjectKey::Fallback(cid));
        }

        // Non-transitive overlap links between distinct-projection unknown keys
        // (e.g. whole-object `[]` overlapping sibling `[Field(0)]` and `[Field(1)]`,
        // or `[Index]` overlapping `[ConstIndex(0)]` and `[ConstIndex(1)]`): attach
        // narrower sibling Fallback objects to the broader key without transitively
        // collapsing disjoint siblings.
        for p1 in 0..unknown_indices.len() {
            let c1 = unknown_indices[p1];
            let a = &candidates[c1];
            for p2 in 0..unknown_indices.len() {
                if p1 == p2 {
                    continue;
                }
                let c2 = unknown_indices[p2];
                let b = &candidates[c2];
                if a.proj == b.proj || !a.proj.may_overlap(&b.proj) {
                    continue;
                }
                let same_local = a.func_id == b.func_id && a.local == b.local;
                let cross_fn_allowed = conservative_on_empty
                    && a.func_id != b.func_id
                    && !a.has_coroutine_slot()
                    && !b.has_coroutine_slot();
                if !same_local && !cross_fn_allowed {
                    continue;
                }
                if a.proj.is_more_general_than(&b.proj) || !b.proj.is_more_general_than(&a.proj) {
                    let target = ObjectKey::Fallback(unk_cids[p2]);
                    if !raw_objs[c1].contains(&target) {
                        raw_objs[c1].push(target);
                        if cross_fn_allowed {
                            conservative_merges += 1;
                        }
                    }
                }
            }
        }

        // Also link broader same-(func_id, local) keys that exited `unknown_indices`
        // (e.g., whole-object `[]` that inherited a resolved alloc from `[Field(1)]`) to
        // narrower sibling unknown keys (`[Field(0)]` -> `Fallback`), so the broader key
        // aliases both siblings without collapsing `[Field(0)]` and `[Field(1)]`.
        for (p2, &c2) in unknown_indices.iter().enumerate() {
            let b = &candidates[c2];
            let target = ObjectKey::Fallback(unk_cids[p2]);
            let Some(group) = by_local.get(&(b.func_id, b.local)) else {
                continue;
            };
            for &c1 in group {
                if unk_pos.contains_key(&c1) {
                    continue;
                }
                let a = &candidates[c1];
                if a.proj == b.proj || !a.proj.may_overlap(&b.proj) {
                    continue;
                }
                if a.proj.is_more_general_than(&b.proj) || !b.proj.is_more_general_than(&a.proj) {
                    if !raw_objs[c1].contains(&target) {
                        raw_objs[c1].push(target);
                    }
                }
            }
        }
    }

    // 3. Canonical non-transitive bipartite reduction on (candidates <-> ObjectKeys).
    //
    //    First collapse twin ObjectKeys that share the exact same sorted candidate
    //    owner set. Then keep only *inclusion-maximal* owner sets (Sperner antichain):
    //    if `owners(A) ⊂ owners(B)` (strict subset), then every candidate touching `A`
    //    already touches `B` (this arises routinely when `collapsed_receiver_points_to`
    //    emits a function-local `Var(f, arc)` shared by multiple derefs inside `f`,
    //    whose owner set is a strict subset of the cross-thread `Heap(H_arc)`).
    //    Meanwhile, true may-alias bridge keys produce *incomparable* owner sets
    //    (`{k_a, k_bridge}` vs `{k_b, k_bridge}`), so neither subsumes the other and
    //    disjoint allocations are NEVER transitively collapsed.
    let mut owners: FxHashMap<ObjectKey, Vec<usize>> = FxHashMap::default();
    for (ci, objs) in raw_objs.iter().enumerate() {
        for &obj in objs {
            let list = owners.entry(obj).or_default();
            if list.last().copied() != Some(ci) {
                list.push(ci);
            }
        }
    }

    // Group twin ObjectKeys by identical owner set in deterministic encounter order.
    struct OwnerGroup {
        members: Vec<usize>,
        alloc_ids: Vec<u32>,
        is_summary: bool,
    }
    let mut groups: Vec<OwnerGroup> = Vec::new();
    let mut owner_set_to_group: FxHashMap<Vec<usize>, usize> = FxHashMap::default();
    let mut seen_objs: FxHashSet<ObjectKey> = FxHashSet::default();

    for objs in &raw_objs {
        for &obj in objs {
            if !seen_objs.insert(obj) {
                continue;
            }
            let members = owners[&obj].clone();
            let gidx = if let Some(&existing) = owner_set_to_group.get(&members) {
                existing
            } else {
                let idx = groups.len();
                owner_set_to_group.insert(members.clone(), idx);
                groups.push(OwnerGroup {
                    members,
                    alloc_ids: Vec::new(),
                    is_summary: false,
                });
                idx
            };
            if let ObjectKey::Alloc(alloc_id) = obj {
                let g = &mut groups[gidx];
                if !g.alloc_ids.contains(&alloc_id) {
                    g.alloc_ids.push(alloc_id);
                }
                if pts.summary_allocs.contains(alloc_id) {
                    g.is_summary = true;
                }
            }
        }
    }

    // Index groups by each candidate index so subset checks only visit groups
    // sharing the first member (fast even for large candidate counts).
    let mut groups_containing: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (gi, g) in groups.iter().enumerate() {
        for &m in &g.members {
            groups_containing[m].push(gi);
        }
    }

    let is_strict_subset = |sub: &[usize], sup: &[usize]| -> bool {
        if sub.len() >= sup.len() {
            return false;
        }
        let mut j = 0usize;
        for &x in sub {
            while j < sup.len() && sup[j] < x {
                j += 1;
            }
            if j == sup.len() || sup[j] != x {
                return false;
            }
            j += 1;
        }
        true
    };

    // Preserve any summary group (`g.is_summary == true`) unless a strict superset is
    // *also* a summary group: silently pruning a summary allocation underneath a singleton
    // non-summary superset would lose its summary status and capacity semantics.
    let mut is_maximal = vec![true; groups.len()];
    for (gi, g) in groups.iter().enumerate() {
        let first_m = g.members[0];
        if groups_containing[first_m].iter().any(|&other| {
            other != gi
                && is_strict_subset(&g.members, &groups[other].members)
                && (!g.is_summary || groups[other].is_summary)
        }) {
            is_maximal[gi] = false;
        }
    }

    // Retain `alloc_ids` of strictly-subsumed groups on their covering maximal supersets
    // so non-candidate `InvertedAliasLookup` queries hitting a subsumed `AllocId` still
    // resolve cleanly without mutating each maximal resource's canonical `alloc_ids`.
    let mut subsumed_for_group: Vec<Vec<u32>> = vec![Vec::new(); groups.len()];
    for (gi, g) in groups.iter().enumerate() {
        if is_maximal[gi] || g.alloc_ids.is_empty() {
            continue;
        }
        let first_m = g.members[0];
        for &other in &groups_containing[first_m] {
            if other != gi
                && is_maximal[other]
                && is_strict_subset(&g.members, &groups[other].members)
                && (!g.is_summary || groups[other].is_summary)
            {
                let slot = &mut subsumed_for_group[other];
                for &aid in &g.alloc_ids {
                    if !groups[other].alloc_ids.contains(&aid) && !slot.contains(&aid) {
                        slot.push(aid);
                    }
                }
            }
        }
    }

    let mut resources: Vec<ResolvedResource> = Vec::new();
    let mut candidate_resources: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (gi, g) in groups.into_iter().enumerate() {
        if !is_maximal[gi] {
            continue;
        }
        let res_idx = resources.len();
        for &m in &g.members {
            candidate_resources[m].push(res_idx);
        }
        resources.push(ResolvedResource {
            alloc_ids: g.alloc_ids,
            subsumed_alloc_ids: std::mem::take(&mut subsumed_for_group[gi]),
            members: g.members,
            is_summary: g.is_summary,
        });
    }

    AllocResourcePlan {
        resources,
        candidate_resources,
        conservative_merges,
    }
}

/// Inverted alias lookup index for querying "which registered resources may alias `query`?"
///
/// Supports multi-target keys cleanly:
/// - `exact` maps each registered `AliasKey` to ALL resources it aliases (not just one).
/// - `by_alloc` maps each canonical `AllocId` directly to the resource(s) representing it,
///   never polluting unrelated allocations from bridge keys.
pub struct InvertedAliasLookup<V: Clone> {
    by_alloc: FxHashMap<u32, SmallVec<[V; 2]>>,
    by_local: FxHashMap<(u32, u32), SmallVec<[(AliasKey, V); 2]>>,
    by_tparam: FxHashMap<u32, SmallVec<[(AliasKey, V); 2]>>,
    exact: FxHashMap<AliasKey, SmallVec<[V; 2]>>,
}

impl<V: Clone> Default for InvertedAliasLookup<V> {
    fn default() -> Self {
        Self {
            by_alloc: FxHashMap::default(),
            by_local: FxHashMap::default(),
            by_tparam: FxHashMap::default(),
            exact: FxHashMap::default(),
        }
    }
}

impl<V: Clone + PartialEq> InvertedAliasLookup<V> {
    /// Register a canonical resource identified by its own `alloc_ids` and `member_keys`.
    pub fn insert_resource(
        &mut self,
        alloc_ids: &[u32],
        member_keys: &[AliasKey],
        val: V,
        pts: &PointsToIndex,
    ) {
        for &alloc in alloc_ids {
            let slot = self.by_alloc.entry(alloc).or_default();
            if !slot.contains(&val) {
                slot.push(val.clone());
            }
        }
        for &key in member_keys {
            let ex = self.exact.entry(key).or_default();
            if !ex.contains(&val) {
                ex.push(val.clone());
            }
            let loc = self.by_local.entry((key.func_id, key.local)).or_default();
            if !loc.iter().any(|(k, v)| *k == key && *v == val) {
                loc.push((key, val.clone()));
            }
            if let Some(&tp) = pts.type_param_groups.get(&key) {
                let tslot = self.by_tparam.entry(tp).or_default();
                if !tslot.iter().any(|(k, v)| *k == key && *v == val) {
                    tslot.push((key, val.clone()));
                }
            }
        }
    }

    /// Register a [`ResolvedResource`], indexing both its canonical `alloc_ids` and any
    /// strictly-subsumed `subsumed_alloc_ids` so non-candidate queries still resolve cleanly.
    pub fn insert_resolved_resource(
        &mut self,
        resolved: &ResolvedResource,
        member_keys: &[AliasKey],
        val: V,
        pts: &PointsToIndex,
    ) {
        let lookup_allocs = resolved.lookup_alloc_ids();
        self.insert_resource(&lookup_allocs, member_keys, val, pts);
    }

    /// Register a single non-PTA-unified key (used by type-paired `ChannelModel`).
    pub fn insert(&mut self, key: AliasKey, val: V, pts: &PointsToIndex) {
        let allocs: Vec<u32> = pts
            .points_to
            .get(&key)
            .map(|bm| bm.iter().collect())
            .unwrap_or_default();
        self.insert_resource(&allocs, &[key], val, pts);
    }

    pub fn find_matches(&self, query: &AliasKey, pts: &PointsToIndex) -> Vec<V> {
        if let Some(vals) = self.exact.get(query)
            && !vals.is_empty()
        {
            return vals.to_vec();
        }
        let mut out = Vec::new();
        let mut push_unique = |val: &V| {
            if !out.contains(val) {
                out.push(val.clone());
            }
        };

        if let Some(bm) = pts.points_to.get(query) {
            for alloc in bm.iter() {
                if let Some(cands) = self.by_alloc.get(&alloc) {
                    for v in cands {
                        push_unique(v);
                    }
                }
            }
        }
        let query_has_pts = pts.points_to.contains_key(query);
        if let Some(cands) = self.by_local.get(&(query.func_id, query.local)) {
            for (k, v) in cands {
                // Distinct SSA use sites of a reassigned local whose points-to sets
                // were both resolved by PTA must not collapse via syntactic `by_local`
                // fallback (any shared `AllocId` was already matched by `by_alloc`).
                if query_has_pts
                    && pts.points_to.contains_key(k)
                    && query.proj == k.proj
                    && query.site_bb.is_some()
                    && k.site_bb.is_some()
                    && query.site_bb != k.site_bb
                {
                    continue;
                }
                if query.proj.may_overlap(&k.proj) {
                    push_unique(v);
                }
            }
        }
        if let Some(&tp) = pts.type_param_groups.get(query)
            && let Some(cands) = self.by_tparam.get(&tp)
        {
            for (k, v) in cands {
                if query.proj.may_overlap(&k.proj) {
                    push_unique(v);
                }
            }
        }
        out
    }
}
