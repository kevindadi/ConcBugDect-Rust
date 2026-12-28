use rustc_data_structures::fx::FxHashMap;
use smallvec::SmallVec;

use super::context::Context;
use super::intern::Interner;

/// Projection element, decoupled from rustc `PlaceElem` so the core stays
/// rustc-free. Fixed-size array constant indices `< CONST_INDEX_CAP` use
/// `ConstIndex(k)` for element-level precision; dynamic/slice/out-of-range
/// indices use `Index`, which soundly intersects all `ConstIndex(k)` children
/// on the same base object in the solver.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ProjElem {
    Field(u32),
    Deref,
    Index,
    ConstIndex(u32),
}

/// Interned id for a sequence of `ProjElem` (an access path suffix).
pub type FieldPath = u32;

/// Interned id for a k-CFA calling [`Context`].
pub type ContextId = u32;

/// Maximum number of Field/Index elements on any object access path. Beyond
/// this, projection over-approximates by returning the object unprojected,
/// guaranteeing solver termination (bounds the projected-location universe).
pub const FIELD_DEPTH_CAP: usize = 16;

/// Upper bound on statically distinguished constant array indices (`0..16`).
/// Indices `>= CONST_INDEX_CAP` collapse into wildcard `ProjElem::Index`.
pub const CONST_INDEX_CAP: u32 = 16;

/// Allocation site: identifies a heap object abstractly by its creation point.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct AllocSite {
    /// `InstanceId` index of the allocating function (assigned by the builder).
    pub func: u32,
    pub bb: u32,
    pub idx: u32,
}

/// The universe of abstract memory locations / pointer nodes.
///
/// Contexts are stored by interned [`ContextId`] so `AbstractLoc` is `Copy`,
/// compact, and avoids cloning `SmallVec<[CallSite; 2]>` on every projection.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum AbstractLoc {
    Var {
        ctx: ContextId,
        func: u32,
        base: u32,
        path: FieldPath,
    },
    Heap {
        ctx: ContextId,
        site: AllocSite,
        path: FieldPath,
    },
    Global {
        def_index: u64,
        path: FieldPath,
    },
}

/// Dense id for an interned `AbstractLoc`.
pub type LocId = u32;

/// Canonical identity of an abstract location used when exporting points-to
/// sets to the compiler-independent IR (`pn_backend::ir::PointsToIndex`).
///
/// - `Var` collapses calling contexts so local variables are queried by `(func, base, path)`.
/// - `Heap` preserves the k-CFA allocation context (`ctx: ContextId`), allowing
///   factory helpers called from distinct call sites (up to depth `k`) to remain
///   distinct abstract objects instead of merging into one allocation site.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum CiKey {
    Var { func: u32, base: u32, path: FieldPath },
    Heap { ctx: ContextId, site: AllocSite, path: FieldPath },
    Global { def_index: u64, path: FieldPath },
}

/// Owns the interners for field paths, heap/var contexts, and abstract locations,
/// plus an O(1) secondary index from `(func, base)` to empty-path `Var` nodes
/// and a parent -> `ConstIndex(k)` child index for sound wildcard `Index` intersection.
#[derive(Default)]
pub struct LocArena {
    paths: Interner<Vec<ProjElem>>,
    /// O(1) prefix-trie extension cache `(base_path, elem) -> extended_path`,
    /// eliminating per-extension `Vec` clones and hashes on repeated field walks.
    path_ext: FxHashMap<(FieldPath, ProjElem), FieldPath>,
    empty_path_cache: Option<FieldPath>,
    contexts: Interner<Context>,
    empty_ctx_cache: Option<ContextId>,
    locs: Interner<AbstractLoc>,
    var_empty_index: FxHashMap<(u32, u32), SmallVec<[LocId; 4]>>,
    /// Maps a base `LocId` (e.g. `V_arr`) to all `ConstIndex(k)` child `LocId`s
    /// interned directly beneath it (e.g. `V_arr[0]`, `V_arr[1]`).
    const_index_children: FxHashMap<LocId, SmallVec<[LocId; 4]>>,
    /// Append-only log of newly registered `(parent_loc, child_const_index_loc)`
    /// pairs so `SolverState` can incrementally notify active wildcard `Index`
    /// watchers whenever a new `ConstIndex` location is materialized.
    const_index_events: Vec<(LocId, LocId)>,
}

impl LocArena {
    #[inline]
    pub fn empty_path(&mut self) -> FieldPath {
        if let Some(id) = self.empty_path_cache {
            return id;
        }
        let id = self.paths.intern(Vec::new());
        self.empty_path_cache = Some(id);
        id
    }

    #[inline]
    pub fn extend_path(&mut self, base: FieldPath, elem: ProjElem) -> FieldPath {
        if let Some(&next) = self.path_ext.get(&(base, elem)) {
            return next;
        }
        let mut v = self.paths.get(base).clone();
        v.push(elem);
        let next = self.paths.intern(v);
        self.path_ext.insert((base, elem), next);
        next
    }

    #[inline]
    pub fn intern_path_slice(&mut self, elems: &[ProjElem]) -> FieldPath {
        let mut cur = self.empty_path();
        for &e in elems {
            cur = self.extend_path(cur, e);
        }
        cur
    }

    #[inline]
    pub fn path(&self, id: FieldPath) -> &[ProjElem] {
        self.paths.get(id)
    }

    /// Id of the already-interned empty path, if any path was interned.
    #[inline]
    pub fn empty_path_id(&self) -> Option<FieldPath> {
        self.empty_path_cache.or_else(|| self.paths.get_id(&Vec::new()))
    }

    pub fn intern_context(&mut self, ctx: Context) -> ContextId {
        if ctx.is_empty() {
            return self.empty_context_id();
        }
        self.contexts.intern(ctx)
    }

    #[inline]
    pub fn empty_context_id(&mut self) -> ContextId {
        if let Some(id) = self.empty_ctx_cache {
            return id;
        }
        let id = self.contexts.intern(Context::empty());
        self.empty_ctx_cache = Some(id);
        id
    }

    /// Centralized location interning: keeps `var_empty_index` and
    /// `const_index_children` strictly in sync for every newly interned `LocId`.
    fn intern_loc(&mut self, loc: AbstractLoc) -> LocId {
        if let Some(existing) = self.locs.get_id(&loc) {
            return existing;
        }
        let id = self.locs.intern(loc);
        let path = match loc {
            AbstractLoc::Var {
                func, base, path, ..
            } => {
                if self.paths.get(path).is_empty() {
                    self.var_empty_index.entry((func, base)).or_default().push(id);
                }
                path
            }
            AbstractLoc::Heap { path, .. } | AbstractLoc::Global { path, .. } => path,
        };
        if self
            .paths
            .get(path)
            .iter()
            .any(|e| matches!(e, ProjElem::ConstIndex(_)))
        {
            self.register_const_index_links(loc, path);
        }
        id
    }

    fn register_const_index_links(&mut self, loc: AbstractLoc, path: FieldPath) {
        let elems: SmallVec<[ProjElem; FIELD_DEPTH_CAP]> =
            SmallVec::from_slice(self.paths.get(path));
        for (i, elem) in elems.iter().enumerate() {
            if !matches!(elem, ProjElem::ConstIndex(_)) {
                continue;
            }
            let parent_path = self.intern_path_slice(&elems[..i]);
            let child_path = self.extend_path(parent_path, *elem);
            let with_path = |p: FieldPath| match loc {
                AbstractLoc::Var {
                    ctx, func, base, ..
                } => AbstractLoc::Var {
                    ctx,
                    func,
                    base,
                    path: p,
                },
                AbstractLoc::Heap { ctx, site, .. } => AbstractLoc::Heap {
                    ctx,
                    site,
                    path: p,
                },
                AbstractLoc::Global { def_index, .. } => AbstractLoc::Global {
                    def_index,
                    path: p,
                },
            };
            let parent_id = self.intern_loc(with_path(parent_path));
            let child_id = self.intern_loc(with_path(child_path));
            let entry = self.const_index_children.entry(parent_id).or_default();
            if !entry.contains(&child_id) {
                entry.push(child_id);
                self.const_index_events.push((parent_id, child_id));
            }
        }
    }

    /// All `ConstIndex(k)` direct children interned beneath `parent`.
    pub fn const_index_children(&self, parent: LocId) -> &[LocId] {
        self.const_index_children
            .get(&parent)
            .map(SmallVec::as_slice)
            .unwrap_or(&[])
    }

    /// Newly registered `(parent_loc, child_const_index_loc)` pairs since `offset`.
    pub fn const_index_events_from(&self, offset: usize) -> &[(LocId, LocId)] {
        self.const_index_events.get(offset..).unwrap_or(&[])
    }

    pub fn const_index_events_len(&self) -> usize {
        self.const_index_events.len()
    }

    pub fn var(&mut self, func: u32, base: u32, path: FieldPath) -> LocId {
        let ctx_id = self.empty_context_id();
        self.var_ctx_id(ctx_id, func, base, path)
    }

    pub fn var_ctx(&mut self, ctx: Context, func: u32, base: u32, path: FieldPath) -> LocId {
        let ctx_id = self.contexts.intern(ctx);
        self.var_ctx_id(ctx_id, func, base, path)
    }

    pub fn var_ctx_id(&mut self, ctx: ContextId, func: u32, base: u32, path: FieldPath) -> LocId {
        self.intern_loc(AbstractLoc::Var {
            ctx,
            func,
            base,
            path,
        })
    }

    /// O(1) lookup of all context-qualified empty-path `Var` nodes for `(func, base)`.
    pub fn var_empty_locs(&self, func: u32, base: u32) -> &[LocId] {
        self.var_empty_index
            .get(&(func, base))
            .map(SmallVec::as_slice)
            .unwrap_or(&[])
    }

    pub fn heap(&mut self, site: AllocSite, path: FieldPath) -> LocId {
        let ctx_id = self.empty_context_id();
        self.heap_ctx_id(ctx_id, site, path)
    }

    pub fn heap_ctx(&mut self, ctx: Context, site: AllocSite, path: FieldPath) -> LocId {
        let ctx_id = self.contexts.intern(ctx);
        self.heap_ctx_id(ctx_id, site, path)
    }

    pub fn heap_ctx_id(&mut self, ctx: ContextId, site: AllocSite, path: FieldPath) -> LocId {
        self.intern_loc(AbstractLoc::Heap { ctx, site, path })
    }

    pub fn context(&self, id: ContextId) -> &Context {
        self.contexts.get(id)
    }

    pub fn global(&mut self, def_index: u64, path: FieldPath) -> LocId {
        self.intern_loc(AbstractLoc::Global { def_index, path })
    }

    /// Append `suffix` (Field/Index/ConstIndex elems only) to the access path of
    /// object `loc`. Returns the interned projected location. When the combined
    /// path would exceed `FIELD_DEPTH_CAP`, truncates associatively to the
    /// `FIELD_DEPTH_CAP`-length prefix so `project(project(o, a), b) == project(o, a ++ b)`.
    pub fn project(&mut self, loc: LocId, suffix: FieldPath) -> Option<LocId> {
        let suffix_slice = self.paths.get(suffix);
        if suffix_slice.is_empty() {
            return Some(loc);
        }
        let base_loc = *self.locs.get(loc);
        let base_path = match base_loc {
            AbstractLoc::Var { path, .. }
            | AbstractLoc::Heap { path, .. }
            | AbstractLoc::Global { path, .. } => path,
        };
        let base_len = self.paths.get(base_path).len();
        let take_len = FIELD_DEPTH_CAP
            .saturating_sub(base_len)
            .min(suffix_slice.len());
        if take_len == 0 {
            return Some(loc);
        }
        let suffix_buf: SmallVec<[ProjElem; FIELD_DEPTH_CAP]> =
            SmallVec::from_slice(&suffix_slice[..take_len]);
        let mut new_path = base_path;
        for &e in &suffix_buf {
            new_path = self.extend_path(new_path, e);
        }
        let projected = match base_loc {
            AbstractLoc::Var {
                ctx, func, base, ..
            } => AbstractLoc::Var {
                ctx,
                func,
                base,
                path: new_path,
            },
            AbstractLoc::Heap { ctx, site, .. } => AbstractLoc::Heap {
                ctx,
                site,
                path: new_path,
            },
            AbstractLoc::Global { def_index, .. } => AbstractLoc::Global {
                def_index,
                path: new_path,
            },
        };
        Some(self.intern_loc(projected))
    }

    /// Read-only projection lookup: returns the already-interned `LocId` for
    /// `loc` extended by `suffix` (associatively prefix-truncated at
    /// `FIELD_DEPTH_CAP`), without creating or interning new locations.
    pub fn get_projected(&self, loc: LocId, suffix: &[ProjElem]) -> Option<LocId> {
        if suffix.is_empty() {
            return Some(loc);
        }
        let base_loc = *self.locs.get(loc);
        let base_path = match base_loc {
            AbstractLoc::Var { path, .. }
            | AbstractLoc::Heap { path, .. }
            | AbstractLoc::Global { path, .. } => path,
        };
        let base_len = self.paths.get(base_path).len();
        let take_len = FIELD_DEPTH_CAP
            .saturating_sub(base_len)
            .min(suffix.len());
        if take_len == 0 {
            return Some(loc);
        }
        let mut new_path = base_path;
        for &e in &suffix[..take_len] {
            new_path = *self.path_ext.get(&(new_path, e))?;
        }
        let projected = match base_loc {
            AbstractLoc::Var {
                ctx, func, base, ..
            } => AbstractLoc::Var {
                ctx,
                func,
                base,
                path: new_path,
            },
            AbstractLoc::Heap { ctx, site, .. } => AbstractLoc::Heap {
                ctx,
                site,
                path: new_path,
            },
            AbstractLoc::Global { def_index, .. } => AbstractLoc::Global {
                def_index,
                path: new_path,
            },
        };
        self.locs.get_id(&projected)
    }

    pub fn loc(&self, id: LocId) -> &AbstractLoc {
        self.locs.get(id)
    }

    pub fn loc_count(&self) -> usize {
        self.locs.len()
    }

    /// Iterate `(LocId, &AbstractLoc)` for every interned location.
    pub fn iter_locs(&self) -> impl Iterator<Item = (LocId, &AbstractLoc)> {
        self.locs.iter()
    }

    /// Canonical identity of a location id (collapsing `Var` contexts while
    /// preserving k-CFA allocation contexts on `Heap`).
    pub fn ci_key(&self, id: LocId) -> CiKey {
        match *self.locs.get(id) {
            AbstractLoc::Var {
                func, base, path, ..
            } => CiKey::Var { func, base, path },
            AbstractLoc::Heap { ctx, site, path } => CiKey::Heap { ctx, site, path },
            AbstractLoc::Global { def_index, path } => CiKey::Global { def_index, path },
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn field_path_intern_and_extend() {
        let mut arena = LocArena::default();
        let empty = arena.empty_path();
        let f0 = arena.extend_path(empty, ProjElem::Field(0));
        let f0_deref = arena.extend_path(f0, ProjElem::Deref);
        let empty2 = arena.empty_path();
        let f0b = arena.extend_path(empty2, ProjElem::Field(0));
        assert_eq!(f0, f0b);
        assert_ne!(f0, f0_deref);
        assert_eq!(arena.path(f0).len(), 1);
        assert_eq!(arena.path(f0_deref).len(), 2);
    }

    #[test]
    fn loc_intern_dedup() {
        let mut arena = LocArena::default();
        let p = arena.empty_path();
        let v1 = arena.var(7, 1u32, p);
        let v2 = arena.var(7, 1u32, p);
        let h = arena.heap(AllocSite { func: 7, bb: 0, idx: 0 }, p);
        assert_eq!(v1, v2);
        assert_ne!(v1, h);
        assert_eq!(arena.loc_count(), 2);
    }

    #[test]
    fn project_appends_field_path_to_object() {
        let mut arena = LocArena::default();
        let empty = arena.empty_path();
        let field0 = arena.extend_path(empty, ProjElem::Field(0));

        let v = arena.var(7, 1, empty);
        let vf0 = arena.project(v, field0).expect("within cap");
        let expect = arena.var(7, 1, field0);
        assert_eq!(vf0, expect);

        let h = arena.heap(AllocSite { func: 7, bb: 0, idx: 0 }, empty);
        let hf0 = arena.project(h, field0).expect("within cap");
        let hexp = arena.heap(AllocSite { func: 7, bb: 0, idx: 0 }, field0);
        assert_eq!(hf0, hexp);
    }

    #[test]
    fn project_empty_suffix_is_identity() {
        let mut arena = LocArena::default();
        let empty = arena.empty_path();
        let v = arena.var(1, 2, empty);
        assert_eq!(arena.project(v, empty), Some(v));
    }

    #[test]
    fn project_beyond_depth_cap_returns_object_unprojected() {
        let mut arena = LocArena::default();
        let mut p = arena.empty_path();
        for _ in 0..FIELD_DEPTH_CAP {
            p = arena.extend_path(p, ProjElem::Field(0));
        }
        let v = arena.var(1, 2, p); // already at cap
        let one_more = {
            let e = arena.empty_path();
            arena.extend_path(e, ProjElem::Field(1))
        };
        assert_eq!(arena.project(v, one_more), Some(v));
        assert_eq!(arena.get_projected(v, &[ProjElem::Field(1)]), Some(v));
    }

    #[test]
    fn path_trie_get_projected_matches_project_for_multi_step_suffix() {
        let mut arena = LocArena::default();
        let empty = arena.empty_path();
        let v = arena.var(1, 2, empty);
        let suffix = arena.intern_path_slice(&[
            ProjElem::Field(0),
            ProjElem::ConstIndex(2),
            ProjElem::Field(3),
        ]);
        let projected = arena.project(v, suffix).unwrap();
        assert_eq!(
            arena.get_projected(
                v,
                &[ProjElem::Field(0), ProjElem::ConstIndex(2), ProjElem::Field(3)]
            ),
            Some(projected)
        );
        // Uninterned sibling returns None without mutating arena.
        let before = arena.loc_count();
        assert_eq!(
            arena.get_projected(
                v,
                &[ProjElem::Field(0), ProjElem::ConstIndex(2), ProjElem::Field(99)]
            ),
            None
        );
        assert_eq!(arena.loc_count(), before);
    }

    #[test]
    fn project_depth_cap_is_associative_across_single_and_stepwise_offsets() {
        let mut arena = LocArena::default();
        let empty = arena.empty_path();
        let root = arena.heap(AllocSite { func: 0, bb: 0, idx: 1 }, empty);
        let mut p15 = empty;
        for _ in 0..(FIELD_DEPTH_CAP - 1) {
            p15 = arena.extend_path(p15, ProjElem::Field(0));
        }
        let f0 = arena.extend_path(empty, ProjElem::Field(0));
        let f1 = arena.extend_path(empty, ProjElem::Field(1));
        let f0_f1 = arena.extend_path(f0, ProjElem::Field(1));
        let mut p17 = p15;
        p17 = arena.extend_path(p17, ProjElem::Field(0));
        p17 = arena.extend_path(p17, ProjElem::Field(1));

        let mid15 = arena.project(root, p15).unwrap();
        let step16 = arena.project(mid15, f0).unwrap();
        let step17 = arena.project(step16, f1).unwrap();
        let combined_from_15 = arena.project(mid15, f0_f1).unwrap();
        let oneshot_17 = arena.project(root, p17).unwrap();

        assert_eq!(step17, combined_from_15);
        assert_eq!(step17, oneshot_17);
        assert_eq!(
            arena.get_projected(mid15, &[ProjElem::Field(0), ProjElem::Field(1)]),
            Some(step17)
        );
    }

    #[test]
    fn heap_ctx_distinguishes_distinct_call_contexts() {
        use super::super::context::{CallSite, ContextPolicy, KCallSite};

        let mut arena = LocArena::default();
        let empty = arena.empty_path();
        let field0 = arena.extend_path(empty, ProjElem::Field(0));
        let site = AllocSite {
            func: 5,
            bb: 2,
            idx: 1,
        };
        let policy = KCallSite::new(1);
        let ctx1 = policy.extend(Context::empty(), CallSite { func: 0, bb: 1 });
        let ctx2 = policy.extend(Context::empty(), CallSite { func: 0, bb: 2 });

        let h1 = arena.heap_ctx(ctx1.clone(), site, empty);
        let h1_dup = arena.heap_ctx(ctx1, site, empty);
        let h2 = arena.heap_ctx(ctx2, site, empty);

        assert_eq!(h1, h1_dup);
        assert_ne!(h1, h2);
        assert_ne!(arena.ci_key(h1), arena.ci_key(h2));

        let h1_f0 = arena.project(h1, field0).expect("projected h1");
        let h2_f0 = arena.project(h2, field0).expect("projected h2");
        assert_ne!(arena.ci_key(h1_f0), arena.ci_key(h2_f0));
    }

    #[test]
    fn var_empty_index_tracks_empty_path_vars_across_contexts() {
        use super::super::context::{CallSite, ContextPolicy, KCallSite};

        let mut arena = LocArena::default();
        let empty = arena.empty_path();
        let f0 = arena.extend_path(empty, ProjElem::Field(0));
        let policy = KCallSite::new(1);
        let ctx1 = policy.extend(Context::empty(), CallSite { func: 0, bb: 1 });
        let ctx2 = policy.extend(Context::empty(), CallSite { func: 0, bb: 2 });

        let v0 = arena.var(3, 1, empty);
        let v1 = arena.var_ctx(ctx1.clone(), 3, 1, empty);
        let v1_dup = arena.var_ctx(ctx1.clone(), 3, 1, empty);
        let v2 = arena.var_ctx(ctx2, 3, 1, empty);
        let _vf = arena.var_ctx(ctx1, 3, 1, f0);

        assert_eq!(v1, v1_dup);
        let indexed = arena.var_empty_locs(3, 1);
        assert_eq!(indexed, &[v0, v1, v2]);
        assert!(arena.var_empty_locs(3, 2).is_empty());
    }

    #[test]
    fn const_index_registers_parent_child_links_even_through_nested_fields() {
        let mut arena = LocArena::default();
        let empty = arena.empty_path();
        let ci0 = arena.extend_path(empty, ProjElem::ConstIndex(0));
        let ci0_f0 = arena.extend_path(ci0, ProjElem::Field(0));
        let ci1 = arena.extend_path(empty, ProjElem::ConstIndex(1));

        // Interning `arr[0].0` directly must still register `arr -> arr[0]`.
        let _arr_0_f0 = arena.var(0, 5, ci0_f0);
        let arr = arena.var(0, 5, empty);
        let arr_0 = arena.var(0, 5, ci0);
        let arr_1 = arena.var(0, 5, ci1);

        assert_eq!(arena.const_index_children(arr), &[arr_0, arr_1]);
        assert_eq!(arena.const_index_events_len(), 2);
        assert_ne!(arr_0, arr_1);
    }
}
