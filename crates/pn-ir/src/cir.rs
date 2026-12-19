use std::collections::HashMap;

use lasso::Spur;
use roaring::RoaringBitmap;
use serde::{Deserialize, Serialize};

use crate::db::{AtomicOrd, SourceAnchorId};

/// Compiler-independent alias identifier (mirrors `AliasId` in `src/memory/pointsto.rs`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct AliasKey {
    pub func_id: u32,
    pub local: u32,
    pub field: Option<u32>,
    pub array_idx: Option<u64>,
}

impl AliasKey {
    pub const fn new(func_id: u32, local: u32) -> Self {
        Self {
            func_id,
            local,
            field: None,
            array_idx: None,
        }
    }

    pub const fn with_field(func_id: u32, local: u32, field: Option<u32>) -> Self {
        Self {
            func_id,
            local,
            field,
            array_idx: None,
        }
    }
}

/// Pre-solved points-to index exported from `PtaAliasAnalysis` for O(N) resource unification.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct PointsToIndex {
    /// For each `AliasKey`, the RoaringBitmap of abstract `AllocId(u32)`s it may alias/point to.
    pub points_to: HashMap<AliasKey, RoaringBitmap>,
    /// Optional fallback equivalence group for same-type/same-position function parameters
    /// (`may_alias_via_type_param` soundness heuristic).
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

    pub fn may_alias(&self, a: &AliasKey, b: &AliasKey, conservative_on_empty: bool) -> bool {
        if a.func_id == b.func_id && a.local == b.local {
            match (a.field, b.field) {
                (Some(f1), Some(f2)) if f1 != f2 => return false,
                (Some(_), Some(_)) => return true,
                _ => {}
            }
            match (a.array_idx, b.array_idx) {
                (Some(i), Some(j)) if i != j => return false,
                (Some(_), Some(_)) | (None, None) => return true,
                _ => return conservative_on_empty,
            }
        }

        if let (Some(pa), Some(pb)) = (self.points_to.get(a), self.points_to.get(b)) {
            if !pa.is_disjoint(pb) {
                return true;
            }
        }

        if let (Some(ga), Some(gb)) = (
            self.type_param_groups.get(a),
            self.type_param_groups.get(b),
        ) {
            if ga == gb {
                match (a.field, b.field) {
                    (Some(f1), Some(f2)) if f1 != f2 => {}
                    _ => return true,
                }
            }
        }

        if conservative_on_empty
            && (!self.points_to.contains_key(a) || !self.points_to.contains_key(b))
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
    Crossbeam { bound: Option<u16> },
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
    Rayon,
    TokioTask,
    TokioJoinSet,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum FutureAcquireKind {
    TokioMutexLock,
    TokioRwLockRead,
    TokioRwLockWrite,
    TokioSemaphoreAcquire { permits: u16 },
    TokioNotified,
    TokioMpscSend,
    TokioMpscRecv,
    TokioOneshotRecv,
    JoinHandleAwait,
    JoinSetJoinNext,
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

/// Borrow / ownership kind of a function's first parameter when it acts as a method receiver.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default, Serialize, Deserialize)]
pub enum ReceiverMutability {
    /// Free function or associated constructor without a `self` receiver.
    #[default]
    None,
    /// Shared reference receiver (`&self` / `Pin<&Self>`).
    SharedRef,
    /// Exclusive mutable reference receiver (`&mut self` / `Pin<&mut Self>`).
    MutRef,
    /// By-value consuming receiver (`self`, including `Box<Self>` / `Arc<Self>` / `Rc<Self>`).
    Owned,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CirFunc {
    pub id: u32,
    pub def_path: Spur,
    pub is_coroutine: bool,
    pub is_entry: bool,
    pub is_concurrent_root: bool,
    /// Whether this function/method is part of the crate's public API surface.
    #[serde(default)]
    pub is_public: bool,
    /// Receiver mutability when this function is an inherent/trait method (or async method).
    #[serde(default)]
    pub receiver_mutability: ReceiverMutability,
    /// Canonical interned receiver type key when `receiver_mutability != None`.
    #[serde(default)]
    pub receiver_type: Option<Spur>,
    /// Whether this function is a `Drop::drop` implementation or compiler drop glue.
    #[serde(default)]
    pub is_drop_impl: bool,
    /// Whether this function is a discovered `#[test]` harness entry point.
    #[serde(default)]
    pub is_test_entry: bool,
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
