use ena::unify::{InPlaceUnificationTable, UnifyKey};
use pn_ir::{AliasKey, PointsToIndex};
use rustc_hash::FxHashMap;
use smallvec::SmallVec;

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
struct CandKey(u32);

impl UnifyKey for CandKey {
    type Value = ();
    fn index(&self) -> u32 {
        self.0
    }
    fn from_index(u: u32) -> Self {
        Self(u)
    }
    fn tag() -> &'static str {
        "CandKey"
    }
}

/// Group `candidates` into equivalence classes using an inverted `AllocId -> candidates`
/// map + `ena` path-compressed union-find in O(N * alpha(N)) time instead of O(N^2).
pub fn unify_alias_keys(
    candidates: &[AliasKey],
    pts: &PointsToIndex,
    conservative_on_empty: bool,
) -> Vec<Vec<usize>> {
    unify_alias_keys_tracked(candidates, pts, conservative_on_empty).0
}

/// Group `candidates` into equivalence classes and also return the count of
/// cross-function unknown-provenance merges performed when `conservative_on_empty` is set.
pub fn unify_alias_keys_tracked(
    candidates: &[AliasKey],
    pts: &PointsToIndex,
    conservative_on_empty: bool,
) -> (Vec<Vec<usize>>, usize) {
    if candidates.is_empty() {
        return (Vec::new(), 0);
    }

    let mut uf: InPlaceUnificationTable<CandKey> = InPlaceUnificationTable::new();
    let keys: Vec<CandKey> = (0..candidates.len()).map(|_| uf.new_key(())).collect();

    // 1. Inverted index: AllocId -> candidate indices sharing that allocation.
    let mut by_alloc: FxHashMap<u32, SmallVec<[usize; 4]>> = FxHashMap::default();
    // 2. Same (func_id, local) candidates (disambiguated by explicit field / array_idx).
    let mut by_local: FxHashMap<(u32, u32), SmallVec<[usize; 4]>> = FxHashMap::default();
    // 3. Same type_param_group (disambiguated by distinct explicit fields).
    let mut by_tparam: FxHashMap<u32, SmallVec<[usize; 4]>> = FxHashMap::default();

    for (idx, ak) in candidates.iter().enumerate() {
        if let Some(bitmap) = pts.points_to.get(ak) {
            for alloc in bitmap.iter() {
                by_alloc.entry(alloc).or_default().push(idx);
            }
        }
        by_local.entry((ak.func_id, ak.local)).or_default().push(idx);
        if let Some(tp) = pts.type_param_groups.get(ak) {
            by_tparam.entry(*tp).or_default().push(idx);
        }
    }

    for group in by_alloc.values() {
        if let Some(&first) = group.first() {
            for &other in &group[1..] {
                uf.union(keys[first], keys[other]);
            }
        }
    }

    for group in by_local.values() {
        let mut distinct_fields: SmallVec<[u32; 4]> = SmallVec::new();
        for &idx in group {
            if let Some(f) = candidates[idx].field
                && !distinct_fields.contains(&f)
            {
                distinct_fields.push(f);
            }
        }
        let multi_field = distinct_fields.len() >= 2;
        for i in 0..group.len() {
            for j in (i + 1)..group.len() {
                let a = &candidates[group[i]];
                let b = &candidates[group[j]];
                let field_conflict = if multi_field {
                    a.field != b.field
                } else {
                    matches!((a.field, b.field), (Some(f1), Some(f2)) if f1 != f2)
                };
                let arr_conflict =
                    matches!((a.array_idx, b.array_idx), (Some(x), Some(y)) if x != y);
                if !field_conflict && !arr_conflict {
                    uf.union(keys[group[i]], keys[group[j]]);
                }
            }
        }
    }

    for group in by_tparam.values() {
        for i in 0..group.len() {
            for j in (i + 1)..group.len() {
                let a = &candidates[group[i]];
                let b = &candidates[group[j]];
                let field_conflict = matches!((a.field, b.field), (Some(f1), Some(f2)) if f1 != f2);
                let arr_conflict =
                    matches!((a.array_idx, b.array_idx), (Some(x), Some(y)) if x != y);
                if !field_conflict && !arr_conflict {
                    uf.union(keys[group[i]], keys[group[j]]);
                }
            }
        }
    }

    let mut conservative_merges = 0usize;
    if conservative_on_empty {
        let is_unknown = |ak: &AliasKey| {
            !pts.points_to.contains_key(ak) && !pts.type_param_groups.contains_key(ak)
        };
        let unknown_indices: Vec<usize> = candidates
            .iter()
            .enumerate()
            .filter_map(|(idx, ak)| is_unknown(ak).then_some(idx))
            .collect();
        for i_pos in 0..unknown_indices.len() {
            let i = unknown_indices[i_pos];
            for &j in &unknown_indices[(i_pos + 1)..] {
                let a = &candidates[i];
                let b = &candidates[j];
                if a.func_id == b.func_id {
                    continue;
                }
                let field_conflict = matches!((a.field, b.field), (Some(f1), Some(f2)) if f1 != f2);
                let arr_conflict =
                    matches!((a.array_idx, b.array_idx), (Some(x), Some(y)) if x != y);
                if !field_conflict && !arr_conflict && uf.find(keys[i]) != uf.find(keys[j]) {
                    uf.union(keys[i], keys[j]);
                    conservative_merges += 1;
                }
            }
        }
    }

    let mut buckets: FxHashMap<u32, Vec<usize>> = FxHashMap::default();
    let mut order: Vec<u32> = Vec::new();
    for (idx, &k) in keys.iter().enumerate() {
        let root = uf.find(k).index();
        buckets
            .entry(root)
            .or_insert_with(|| {
                order.push(root);
                Vec::new()
            })
            .push(idx);
    }

    let groups = order
        .into_iter()
        .filter_map(|r| buckets.remove(&r))
        .collect();
    (groups, conservative_merges)
}

/// Inverted alias lookup index for querying "which registered resource keys may alias `query`?"
pub struct InvertedAliasLookup<V: Clone> {
    by_alloc: FxHashMap<u32, SmallVec<[(AliasKey, V); 2]>>,
    by_local: FxHashMap<(u32, u32), SmallVec<[(AliasKey, V); 2]>>,
    by_tparam: FxHashMap<u32, SmallVec<[(AliasKey, V); 2]>>,
    exact: FxHashMap<AliasKey, V>,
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
    pub fn insert(&mut self, key: AliasKey, val: V, pts: &PointsToIndex) {
        self.exact.insert(key, val.clone());
        if let Some(bm) = pts.points_to.get(&key) {
            for alloc in bm.iter() {
                self.by_alloc
                    .entry(alloc)
                    .or_default()
                    .push((key, val.clone()));
            }
        }
        self.by_local
            .entry((key.func_id, key.local))
            .or_default()
            .push((key, val.clone()));
        if let Some(&tp) = pts.type_param_groups.get(&key) {
            self.by_tparam.entry(tp).or_default().push((key, val));
        }
    }

    pub fn get_exact(&self, key: &AliasKey) -> Option<&V> {
        self.exact.get(key)
    }

    pub fn find_matches(&self, query: &AliasKey, pts: &PointsToIndex) -> Vec<V> {
        if let Some(v) = self.exact.get(query) {
            return vec![v.clone()];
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
                    for (_, v) in cands {
                        push_unique(v);
                    }
                }
            }
        }
        if let Some(cands) = self.by_local.get(&(query.func_id, query.local)) {
            for (k, v) in cands {
                let field_conflict =
                    matches!((query.field, k.field), (Some(f1), Some(f2)) if f1 != f2);
                let arr_conflict =
                    matches!((query.array_idx, k.array_idx), (Some(x), Some(y)) if x != y);
                if !field_conflict && !arr_conflict {
                    push_unique(v);
                }
            }
        }
        if let Some(&tp) = pts.type_param_groups.get(query) {
            if let Some(cands) = self.by_tparam.get(&tp) {
                for (k, v) in cands {
                    let field_conflict =
                        matches!((query.field, k.field), (Some(f1), Some(f2)) if f1 != f2);
                    if !field_conflict {
                        push_unique(v);
                    }
                }
            }
        }
        out
    }
}
