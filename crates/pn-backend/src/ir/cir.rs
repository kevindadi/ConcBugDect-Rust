//! Compiler-independent Concurrency Intermediate Representation (CIR).
//!
//! This module defines the serializable boundary between the `rustc_private` MIR frontend
//! (`src/`) and the pure-Rust formal analysis backend (`crates/*`). All compiler-specific
//! information is lowered into:
//! - [`CirProgram`] / [`CirFunc`] / [`CirBlock`]: per-function control-flow graphs with
//!   explicit concurrency-primitive terminators ([`CirTerminator`]), shared-memory /
//!   predicate statements ([`CirStmtOp`]), and typed local declarations ([`CirLocal`]).
//! - [`AliasKey`] / [`AliasPath`] / [`AliasProj`]: inline, copyable access-path keys
//!   carrying field, array-index, dereference, coroutine-slot, and flow-sensitive SSA
//!   basic-block disambiguation.
//! - [`PointsToIndex`]: pre-solved whole-program k-CFA points-to bitmaps, summary
//!   allocation tags, and type-parameter fallback equivalence groups consumed by
//!   `pn-model`'s non-transitive resource unifier.

use std::collections::HashMap;
use std::fmt;
use std::hash::{Hash, Hasher};

use lasso::Spur;
use roaring::RoaringBitmap;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use crate::ir::db::{AtomicOrd, SourceAnchorId};

/// High-bit tag distinguishing a compiler-assigned `CoroutineSavedLocal` slot
/// from plain struct/tuple/closure-upvar field indices (`0, 1, 2, ...`).
pub const COROUTINE_SAVED_FIELD_TAG: u32 = 0x8000_0000;

/// Maximum projection depth retained on an inline `Copy` [`AliasPath`],
/// matching PTA's `FIELD_DEPTH_CAP`.
pub const ALIAS_PATH_CAP: usize = 16;

/// Single compiler-independent projection step in an [`AliasPath`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum AliasProj {
    /// Struct, tuple, enum-variant, or closure-upvar field index.
    Field(u32),
    /// Statically known constant array element index (`< CONST_INDEX_CAP`).
    ConstIndex(u32),
    /// Dynamic or slice element index (soundly intersects every `ConstIndex(k)`).
    Index,
    /// Explicit pointer/reference dereference beyond the initial access deref
    /// (e.g. `(**pp).field` or `(*((*self).0)).field`).
    Deref,
    /// Local coroutine-state saved guard/permit slot (never queried as a PTA field).
    CoroutineSlot(u32),
    /// Trailing sentinel emitted only when a single MIR place exceeds `ALIAS_PATH_CAP`;
    /// soundly overlaps any deeper suffix.
    Truncated,
}

/// Inline, `Copy` access-path projection suffix (zero heap allocation).
///
/// Serializes cleanly as a JSON array of [`AliasProj`] (omitted on [`AliasKey`]
/// when empty).
#[derive(Clone, Copy)]
pub struct AliasPath {
    len: u8,
    elems: [AliasProj; ALIAS_PATH_CAP],
}

impl Default for AliasPath {
    fn default() -> Self {
        Self::EMPTY
    }
}

impl AliasPath {
    pub const EMPTY: Self = Self {
        len: 0,
        elems: [AliasProj::Index; ALIAS_PATH_CAP],
    };

    pub const fn new() -> Self {
        Self::EMPTY
    }

    pub const fn single(elem: AliasProj) -> Self {
        let mut elems = [AliasProj::Index; ALIAS_PATH_CAP];
        elems[0] = elem;
        Self { len: 1, elems }
    }

    pub fn from_slice(slice: &[AliasProj]) -> Self {
        let mut path = Self::EMPTY;
        for &elem in slice {
            path.push(elem);
        }
        path
    }

    pub fn push(&mut self, elem: AliasProj) {
        let len = self.len as usize;
        if len < ALIAS_PATH_CAP {
            self.elems[len] = elem;
            self.len += 1;
        } else {
            self.elems[ALIAS_PATH_CAP - 1] = AliasProj::Truncated;
        }
    }

    #[inline]
    pub fn as_slice(&self) -> &[AliasProj] {
        &self.elems[..self.len as usize]
    }

    #[inline]
    pub const fn len(&self) -> usize {
        self.len as usize
    }

    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline]
    pub fn has_coroutine_slot(&self) -> bool {
        self.as_slice()
            .iter()
            .any(|e| matches!(e, AliasProj::CoroutineSlot(_)))
    }

    /// Returns `true` if two access paths on the same base object could refer to
    /// overlapping memory locations.
    pub fn may_overlap(&self, other: &AliasPath) -> bool {
        if self.has_coroutine_slot() || other.has_coroutine_slot() {
            return self == other;
        }
        for (&ea, &eb) in self.as_slice().iter().zip(other.as_slice().iter()) {
            match (ea, eb) {
                (AliasProj::Truncated, _) | (_, AliasProj::Truncated) => return true,
                (AliasProj::Field(f1), AliasProj::Field(f2)) => {
                    if f1 != f2 {
                        return false;
                    }
                }
                (AliasProj::ConstIndex(i), AliasProj::ConstIndex(j)) => {
                    if i != j {
                        return false;
                    }
                }
                (AliasProj::Index, AliasProj::ConstIndex(_))
                | (AliasProj::ConstIndex(_), AliasProj::Index)
                | (AliasProj::Index, AliasProj::Index)
                | (AliasProj::Deref, AliasProj::Deref) => {}
                _ => return false,
            }
        }
        true
    }

    /// Returns `true` if `self` is strictly broader than `other` (every concrete
    /// location matched by `other` is also matched by `self`, e.g. `[]` vs `[Field(0)]`,
    /// `[Index]` vs `[ConstIndex(0)]`, or `[Field(0), Truncated]` vs `[Field(0), Field(1)]`).
    pub fn is_more_general_than(&self, other: &AliasPath) -> bool {
        if self == other || !self.may_overlap(other) {
            return false;
        }
        let a = self.as_slice();
        let b = other.as_slice();
        for (&ea, &eb) in a.iter().zip(b.iter()) {
            match (ea, eb) {
                (AliasProj::Truncated, _) => return true,
                (_, AliasProj::Truncated) => return false,
                (x, y) if x == y => {}
                (AliasProj::Index, AliasProj::ConstIndex(_)) => {}
                _ => return false,
            }
        }
        a.len() <= b.len()
    }
}

impl fmt::Debug for AliasPath {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.as_slice()).finish()
    }
}

impl PartialEq for AliasPath {
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl Eq for AliasPath {}

impl PartialOrd for AliasPath {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for AliasPath {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.as_slice().cmp(other.as_slice())
    }
}

impl Hash for AliasPath {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.as_slice().hash(state);
    }
}

impl Serialize for AliasPath {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        self.as_slice().serialize(serializer)
    }
}

impl<'de> Deserialize<'de> for AliasPath {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let elems: Vec<AliasProj> = Vec::deserialize(deserializer)?;
        Ok(Self::from_slice(&elems))
    }
}

/// Compiler-independent identifier for an on-demand synchronization-primitive
/// memory access or local guard/permit slot.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct AliasKey {
    pub func_id: u32,
    pub local: u32,
    /// Ordered access-path projection suffix (fields and array/slice indices).
    /// Empty for a bare local.
    #[serde(default, skip_serializing_if = "AliasPath::is_empty")]
    pub proj: AliasPath,
    /// Optional MIR basic block of the use site when `local` is flow-sensitively
    /// SSA-split in PTA (e.g. a reassigned `&Mutex<T>` passed directly without a
    /// reborrow temporary). `None` for single-def locals and local guard slots.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub site_bb: Option<u32>,
}

impl AliasKey {
    pub const fn new(func_id: u32, local: u32) -> Self {
        Self {
            func_id,
            local,
            proj: AliasPath::EMPTY,
            site_bb: None,
        }
    }

    /// Construct an `AliasKey` carrying an optional single field or encoded
    /// coroutine-saved-local slot (`COROUTINE_SAVED_FIELD_TAG | saved_local`).
    pub const fn with_field(func_id: u32, local: u32, field: Option<u32>) -> Self {
        let proj = match field {
            None => AliasPath::EMPTY,
            Some(f) if (f & COROUTINE_SAVED_FIELD_TAG) != 0 => {
                AliasPath::single(AliasProj::CoroutineSlot(f & !COROUTINE_SAVED_FIELD_TAG))
            }
            Some(f) => AliasPath::single(AliasProj::Field(f)),
        };
        Self {
            func_id,
            local,
            proj,
            site_bb: None,
        }
    }

    pub const fn with_proj(func_id: u32, local: u32, proj: AliasPath) -> Self {
        Self {
            func_id,
            local,
            proj,
            site_bb: None,
        }
    }

    pub const fn with_site(mut self, bb: u32) -> Self {
        self.site_bb = Some(bb);
        self
    }

    #[inline]
    pub fn has_coroutine_slot(&self) -> bool {
        self.proj.has_coroutine_slot()
    }

    /// Compact numeric tag for diagnostic/place-name formatting of guard slots.
    pub fn slot_tag(&self) -> u32 {
        match self.proj.as_slice().first().copied() {
            Some(AliasProj::Field(f)) => f,
            Some(AliasProj::CoroutineSlot(s)) => COROUTINE_SAVED_FIELD_TAG | s,
            Some(AliasProj::ConstIndex(i)) => i,
            _ => 0,
        }
    }
}

mod alias_map_serde {
    use std::collections::HashMap;

    use serde::{Deserialize, Deserializer, Serialize, Serializer};

    use super::AliasKey;

    pub fn serialize<S, V>(map: &HashMap<AliasKey, V>, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
        V: Serialize,
    {
        let mut entries: Vec<(&AliasKey, &V)> = map.iter().collect();
        entries.sort_by_key(|(k, _)| **k);
        entries.serialize(serializer)
    }

    pub fn deserialize<'de, D, V>(deserializer: D) -> Result<HashMap<AliasKey, V>, D::Error>
    where
        D: Deserializer<'de>,
        V: Deserialize<'de>,
    {
        let entries: Vec<(AliasKey, V)> = Vec::deserialize(deserializer)?;
        Ok(entries.into_iter().collect())
    }
}

/// Pre-solved points-to index exported from `PtaAliasAnalysis` for O(N) resource unification.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct PointsToIndex {
    /// For each `AliasKey`, the RoaringBitmap of abstract `AllocId(u32)`s it may alias/point to.
    #[serde(with = "alias_map_serde")]
    pub points_to: HashMap<AliasKey, RoaringBitmap>,
    /// Optional fallback equivalence group for same-type/same-position function parameters
    /// (`may_alias_via_type_param` soundness heuristic).
    #[serde(with = "alias_map_serde")]
    pub type_param_groups: HashMap<AliasKey, u32>,
    /// Allocation IDs originating from loops, indexed containers, or summary contexts.
    #[serde(default)]
    pub summary_allocs: RoaringBitmap,
}

impl PointsToIndex {
    pub fn insert_points_to(&mut self, key: AliasKey, allocs: RoaringBitmap) {
        if !allocs.is_empty() {
            self.points_to.insert(key, allocs);
        }
    }

    pub fn insert_type_param_group(&mut self, key: AliasKey, group: u32) {
        self.type_param_groups.insert(key, group);
    }

    pub fn mark_summary_alloc(&mut self, alloc_id: u32) {
        self.summary_allocs.insert(alloc_id);
    }

    pub fn is_summary_key(&self, key: &AliasKey) -> bool {
        self.points_to
            .get(key)
            .is_some_and(|pa| !pa.is_disjoint(&self.summary_allocs))
    }

    /// Returns `true` if `a` and `b` may refer to the same abstract memory object.
    ///
    /// Resolution hierarchy:
    /// 1. If both keys have solved, non-empty PTA points-to bitmaps:
    ///    - Overlapping bitmaps immediately alias (`true`).
    ///    - Disjoint bitmaps on the same `(func_id, local)` stay separated for distinct
    ///      SSA use sites with identical projections, while overlapping projections
    ///      (e.g., whole-object `[]` vs `[Field(0)]`) still alias.
    ///    - Disjoint bitmaps across distinct locals/functions return `false` without
    ///      falling through to the coarse `type_param_groups` fallback.
    /// 2. Same `(func_id, local)` with at least one unresolved bitmap falls back to
    ///    access-path overlap ([`AliasPath::may_overlap`]).
    /// 3. Same `type_param_groups` equivalence class with overlapping projections aliases.
    /// 4. When `conservative_on_empty` is enabled and at least one bitmap is absent,
    ///    non-coroutine-slot keys conservatively alias (`CoroutineSlot` keys represent
    ///    function-local coroutine state slots and never alias across functions).
    pub fn may_alias(&self, a: &AliasKey, b: &AliasKey, conservative_on_empty: bool) -> bool {
        let pa = self.points_to.get(a);
        let pb = self.points_to.get(b);
        if let (Some(pa), Some(pb)) = (pa, pb) {
            if !pa.is_disjoint(pb) {
                return true;
            }
            if a.func_id == b.func_id && a.local == b.local {
                // Two distinct SSA use sites of the same reassigned local with
                // identical access paths and disjoint solved points-to bitmaps must
                // stay separated. Requiring `a.proj == b.proj` ensures whole-object
                // vs field accesses (`{O}` vs `{O.0}`) at different basic blocks are
                // never unsoundly treated as disjoint SSA versions.
                if a.proj == b.proj
                    && a.site_bb.is_some()
                    && b.site_bb.is_some()
                    && a.site_bb != b.site_bb
                {
                    return false;
                }
                return a.proj.may_overlap(&b.proj);
            }
            // Disjoint solved points-to sets on distinct locals/functions prove
            // non-aliasing and must not fall through to `type_param_groups`.
            return false;
        }

        if a.func_id == b.func_id && a.local == b.local {
            return a.proj.may_overlap(&b.proj);
        }

        if let (Some(ga), Some(gb)) = (
            self.type_param_groups.get(a),
            self.type_param_groups.get(b),
        ) && ga == gb
            && a.proj.may_overlap(&b.proj)
        {
            return true;
        }

        if conservative_on_empty
            && (pa.is_none() || pb.is_none())
            && !a.has_coroutine_slot()
            && !b.has_coroutine_slot()
        {
            return true;
        }
        false
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum LockKind {
    StdMutex,
    ParkingLotMutex,
    SpinMutex,
    TokioMutex,
    StdRwLockRead,
    StdRwLockWrite,
    ParkingLotRwLockRead,
    ParkingLotRwLockWrite,
    SpinRwLockRead,
    SpinRwLockWrite,
    TokioRwLockRead,
    TokioRwLockWrite,
}

impl LockKind {
    pub fn is_async(self) -> bool {
        matches!(
            self,
            Self::TokioMutex | Self::TokioRwLockRead | Self::TokioRwLockWrite
        )
    }

    pub fn is_write_or_exclusive(self) -> bool {
        !matches!(
            self,
            Self::StdRwLockRead
                | Self::ParkingLotRwLockRead
                | Self::SpinRwLockRead
                | Self::TokioRwLockRead
        )
    }

    pub fn is_rwlock(self) -> bool {
        matches!(
            self,
            Self::StdRwLockRead
                | Self::StdRwLockWrite
                | Self::ParkingLotRwLockRead
                | Self::ParkingLotRwLockWrite
                | Self::SpinRwLockRead
                | Self::SpinRwLockWrite
                | Self::TokioRwLockRead
                | Self::TokioRwLockWrite
        )
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum ChannelKind {
    StdMpsc,
    StdSyncChannel { bound: u16 },
    TokioMpsc { bound: Option<u16> },
    TokioOneshot,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum ChannelEndpoint {
    Sender,
    Receiver,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum AtomicOpKind {
    Load,
    Store,
    CmpXchg,
    Rmw,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum SpawnKind {
    OsThread,
    ScopedThread,
    TokioTask,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum FutureAcquireKind {
    TokioMutexLock,
    TokioRwLockRead,
    TokioRwLockWrite,
    TokioSemaphoreAcquire { permits: u16 },
    TokioNotified,
    TokioBarrierWait,
    TokioMpscSend,
    TokioMpscRecv,
    TokioSleep,
    TokioIntervalTick,
    Timeout,
    CancelUnsafeIo,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum PrimitiveLocalTag {
    LockGuard {
        kind: LockKind,
        receiver: Option<AliasKey>,
        field: Option<u32>,
    },
    Semaphore {
        initial_permits: Option<u16>,
    },
    SemaphorePermit {
        permits: u16,
        receiver: Option<AliasKey>,
        field: Option<u32>,
    },
    Condvar,
    TokioNotify,
    ChannelEndpoint {
        channel_kind: ChannelKind,
        endpoint: ChannelEndpoint,
        pair_key: Spur,
    },
    Atomic,
    Barrier {
        parties: Option<u16>,
    },
    OnceCell,
    RawPtrOrShared {
        is_static_mut: bool,
    },
    JoinHandleVec,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CirLocal {
    pub idx: u32,
    pub field: Option<u32>,
    pub var_name: Option<Spur>,
    pub ty_str: Spur,
    pub tag: Option<PrimitiveLocalTag>,
    pub anchor: SourceAnchorId,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum CirDropRelease {
    Lock { guard_key: AliasKey, kind: LockKind },
    Semaphore { permit_key: AliasKey, permits: u16 },
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CirCoroutineDropVariant {
    pub variant_idx: u32,
    pub releases: Vec<CirDropRelease>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum CirSelectBranch {
    Coroutine(u32),
    Timer { duration_ns: Option<u64> },
    BarrierWait { barrier_key: AliasKey, parties: u16 },
    ExternalReady,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CirPredicateDecl {
    pub id: u32,
    pub num_variants: u8,
    pub initial_variant: Option<u8>,
    #[serde(default)]
    pub lazy: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum CirStmtOp {
    SharedMemAccess {
        alias: AliasKey,
        is_write: bool,
        ty_name: Spur,
        bb: u32,
        anchor: SourceAnchorId,
    },
    PredicateAssign {
        pred_id: u32,
        variant: Option<u8>,
        anchor: SourceAnchorId,
    },
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum CirTerminator {
    Goto {
        target: u32,
    },
    Switch {
        targets: Vec<u32>,
        is_coroutine_entry_dispatch: bool,
        #[serde(default)]
        predicate_guard: Option<(u32, Vec<Option<u8>>)>,
    },
    Return {
        is_poll_pending: bool,
        suspend_resume_bb: Option<u32>,
        anchor: SourceAnchorId,
    },
    Unwind {
        cleanup_target: Option<u32>,
        anchor: SourceAnchorId,
    },
    Panic {
        #[serde(default)]
        unwind: Option<u32>,
        anchor: SourceAnchorId,
    },
    LockAcquire {
        kind: LockKind,
        guard_key: AliasKey,
        receiver_key: AliasKey,
        target: Option<u32>,
        unwind: Option<u32>,
        anchor: SourceAnchorId,
    },
    LockRelease {
        guard_key: AliasKey,
        kind: LockKind,
        target: Option<u32>,
        is_cleanup: bool,
        anchor: SourceAnchorId,
    },
    SemaphoreAcquire {
        sem_key: AliasKey,
        permit_key: AliasKey,
        permits: u16,
        target: Option<u32>,
        anchor: SourceAnchorId,
    },
    SemaphoreRelease {
        permit_key: AliasKey,
        permits: u16,
        target: Option<u32>,
        is_cleanup: bool,
        anchor: SourceAnchorId,
    },
    CondvarWait {
        condvar_key: AliasKey,
        guard_key: AliasKey,
        target: Option<u32>,
        anchor: SourceAnchorId,
    },
    CondvarNotify {
        condvar_key: AliasKey,
        notify_all: bool,
        target: Option<u32>,
        anchor: SourceAnchorId,
    },
    TokioNotifyWait {
        notify_key: AliasKey,
        target: Option<u32>,
        anchor: SourceAnchorId,
    },
    TokioNotifySignal {
        notify_key: AliasKey,
        notify_all: bool,
        target: Option<u32>,
        anchor: SourceAnchorId,
    },
    ChannelSend {
        chan_key: AliasKey,
        pair_key: Option<Spur>,
        target: Option<u32>,
        anchor: SourceAnchorId,
    },
    ChannelRecv {
        chan_key: AliasKey,
        pair_key: Option<Spur>,
        target: Option<u32>,
        #[serde(default)]
        eof_target: Option<u32>,
        anchor: SourceAnchorId,
    },
    ChannelClose {
        chan_key: AliasKey,
        pair_key: Option<Spur>,
        #[serde(default)]
        is_receiver: bool,
        target: Option<u32>,
        anchor: SourceAnchorId,
    },
    ChannelClone {
        chan_key: AliasKey,
        pair_key: Option<Spur>,
        target: Option<u32>,
        anchor: SourceAnchorId,
    },
    BarrierWait {
        barrier_key: AliasKey,
        parties: u16,
        target: Option<u32>,
        anchor: SourceAnchorId,
    },
    OnceCall {
        once_key: AliasKey,
        #[serde(default)]
        init_func: Option<u32>,
        target: Option<u32>,
        anchor: SourceAnchorId,
    },
    AtomicAccess {
        atomic_key: AliasKey,
        op: AtomicOpKind,
        ord: AtomicOrd,
        target: Option<u32>,
        anchor: SourceAnchorId,
    },
    Spawn {
        kind: SpawnKind,
        callee_func: Option<u32>,
        handle_local: Option<AliasKey>,
        vec_root_local: Option<u32>,
        target: Option<u32>,
        anchor: SourceAnchorId,
    },
    Join {
        kind: SpawnKind,
        handle_key: Option<AliasKey>,
        matching_callees: Vec<u32>,
        ordered_fallback: bool,
        vec_root_local: Option<u32>,
        target: Option<u32>,
        anchor: SourceAnchorId,
    },
    RayonJoin {
        callees: Vec<u32>,
        target: Option<u32>,
        anchor: SourceAnchorId,
    },
    AsyncCombinator {
        is_select: bool,
        branch_funcs: Vec<u32>,
        #[serde(default)]
        branches: Vec<CirSelectBranch>,
        degraded: bool,
        target: Option<u32>,
        anchor: SourceAnchorId,
    },
    CoroutineDrop {
        releases: Vec<CirDropRelease>,
        anchor: SourceAnchorId,
    },
    AsyncTimerWait {
        duration_ns: Option<u64>,
        is_periodic: bool,
        target: Option<u32>,
        anchor: SourceAnchorId,
    },
    AsyncTimeout {
        inner_func: Option<u32>,
        #[serde(default)]
        duration_ns: Option<u64>,
        target: Option<u32>,
        anchor: SourceAnchorId,
    },
    CancelUnsafeOp {
        label: Spur,
        target: Option<u32>,
        anchor: SourceAnchorId,
    },
    BlockingSyscall {
        api_name: Spur,
        target: Option<u32>,
        anchor: SourceAnchorId,
    },
    Call {
        callee_funcs: Vec<u32>,
        callee_name: Spur,
        target: Option<u32>,
        unwind: Option<u32>,
        anchor: SourceAnchorId,
    },
    Drop {
        local: u32,
        target: Option<u32>,
        anchor: SourceAnchorId,
    },
    DropGlueCall {
        callee_funcs: Vec<u32>,
        local: u32,
        is_cleanup: bool,
        target: Option<u32>,
        unwind: Option<u32>,
        anchor: SourceAnchorId,
    },
    Fallthrough {
        target: Option<u32>,
        label: String,
    },
    Terminal {
        label: String,
        anchor: SourceAnchorId,
    },
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CirBlock {
    pub id: u32,
    pub is_cleanup: bool,
    pub ops: Vec<CirStmtOp>,
    pub term: CirTerminator,
    pub anchor: SourceAnchorId,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CirFunc {
    pub id: u32,
    pub def_path: Spur,
    pub is_coroutine: bool,
    pub is_entry: bool,
    pub is_concurrent_root: bool,
    pub locals: Vec<CirLocal>,
    pub projected_guards: Vec<CirLocal>,
    #[serde(default)]
    pub coroutine_drops: Vec<CirCoroutineDropVariant>,
    #[serde(default)]
    pub predicates: Vec<CirPredicateDecl>,
    pub blocks: Vec<CirBlock>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CirProgram {
    pub crate_name: String,
    pub entry_func: Option<u32>,
    pub funcs: Vec<CirFunc>,
    pub pts: PointsToIndex,
    /// User formulas attached via `#[pn::spec("...")]` attributes discovered on MIR items.
    pub embedded_specs: Vec<(Spur, String, SourceAnchorId)>,
}

impl CirProgram {
    pub fn func(&self, id: u32) -> Option<&CirFunc> {
        self.funcs.iter().find(|f| f.id == id)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn may_alias_disjoint_pts_ignores_type_param_group_and_guards_coroutine_slots() {
        let mut pts = PointsToIndex::default();
        let a = AliasKey::new(0, 1);
        let b = AliasKey::new(1, 1);
        let mut bm_a = RoaringBitmap::new();
        bm_a.insert(10);
        let mut bm_b = RoaringBitmap::new();
        bm_b.insert(20);
        pts.insert_points_to(a, bm_a);
        pts.insert_points_to(b, bm_b);
        // Even if both parameters share a type_param_group, disjoint solved bitmaps prove non-alias.
        pts.insert_type_param_group(a, 7);
        pts.insert_type_param_group(b, 7);
        assert!(
            !pts.may_alias(&a, &b, true),
            "disjoint solved points-to bitmaps must not fall through to type_param_groups"
        );

        // Coroutine-local saved slots must never conservatively alias across functions when empty.
        let coro_a = AliasKey::with_field(0, 2, Some(COROUTINE_SAVED_FIELD_TAG | 1));
        let plain_b = AliasKey::new(1, 3);
        let coro_b = AliasKey::with_field(1, 2, Some(COROUTINE_SAVED_FIELD_TAG | 1));
        assert!(
            !pts.may_alias(&coro_a, &plain_b, true),
            "conservative_on_empty must not alias a CoroutineSlot key with another function's key"
        );
        assert!(
            !pts.may_alias(&coro_a, &coro_b, true),
            "conservative_on_empty must not alias two CoroutineSlot keys from different functions"
        );
        // Same-local identical CoroutineSlot still aliases itself.
        assert!(pts.may_alias(&coro_a, &coro_a, true));
    }
}
