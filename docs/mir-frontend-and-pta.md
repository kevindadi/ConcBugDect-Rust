# MIR Frontend & Whole-Program k-CFA Pointer Analysis

> Language: **English** | [简体中文](zh-CN/mir-frontend-and-pta.md)

This document explains how `src/frontend/` and `src/memory/` construct the monomorphized call graph, recognize synchronous and Tokio async primitives, solve whole-program field-sensitive k-CFA pointer analysis, and emit the compiler-independent `CirProgram` and `DiagnosticDb`.

Standalone Mermaid source: [diagrams/frontend-pta.mmd](diagrams/frontend-pta.mmd)

```mermaid
flowchart TD
    subgraph CALLGRAPH["1. CallGraph & Scope Selection (src/frontend/callgraph.rs)"]
        MONO_FN["CGU MonoItem::Fn (+ tcx.mir_keys polymorphic lib)"]
        CS["CallSiteCollector: Direct, Spawn/Join, collect_nested_callables, collect_custom_drop_defs_matching"]
        IND_CG["1-Round PTA Indirect Expansion (FnPtr & Fn/FnMut/FnOnce)"]
        SCOPE["Reachability Filter: entry_reachable + translate_concurrent_roots - should_ignore_function - seen_defs"]
        MONO_FN --> CS --> IND_CG --> SCOPE
    end

    subgraph MEMORY["2. Whole-Program k-CFA PTA (src/memory/pta/)"]
        BUILDER["ConstraintBuilder: AddressOf / Copy / Load / Store / Offset (FIELD_DEPTH_CAP=8, FLATTEN_DEPTH=6)"]
        MODELS["Library Models: Box/Arc/Rc::new, Clone, ArcRcDeref, Index, AtomicPtr, Unknown"]
        SUMMARY_TAG["Summary Tagging: compute_mir_loop_bbs + IndexModel -> summary_nodes"]
        SOLVER["PointerAnalysis::solve(): KCallSite (pta_k), Context-Sensitive Heap (pta_k), 4-Round Indirect Call Resolution"]
        EXPORT["PtaAliasAnalysis::export_points_to_index() -> PointsToIndex (RoaringBitmap + type_param_groups + summary_allocs)"]
        BUILDER --> MODELS --> SUMMARY_TAG --> SOLVER --> EXPORT
    end

    subgraph LOWERING["3. MIR -> CirProgram Lowering (src/frontend/mir_to_cir.rs)"]
        CORO_RES["CoroutineLayoutResolver (tcx.coroutine_layout, COROUTINE_SAVED_FIELD_TAG, coroutine_drop)"]
        FUT["3-Pass 2-Hop Future Provenance (Tokio locks, Notify, mpsc, oneshot, sleep/interval/timeout, CancelUnsafeIo)"]
        BLK["BlockingCollector (Sync Mutex/RwLock guards & Condvar receiver tracing)"]
        PRED["populate_bool_predicates (PredicateFlag) & populate_channel_recv_eof_targets"]
        LOOP["apply_cfg_cycle_policy (BreakAll / ResourceTouching / KeepAll)"]
        OUT_CIR["CirProgram + DiagnosticDb (with ApproximationWarning)"]
        CORO_RES --> FUT --> BLK --> PRED --> LOOP --> OUT_CIR
    end

    CS --> BUILDER
    SCOPE --> CORO_RES
    EXPORT --> OUT_CIR
```

---

## 1. CallGraph Construction & Scope Selection (`src/frontend/callgraph.rs`)

1. **Mono-Item Worklist BFS & Cross-Crate Scope**: `CallGraph::analyze_with_mode` seeds every `MonoItem::Fn` from `tcx.collect_and_partition_mono_items(())` (skipping promoted MIR), supplemented for standalone libraries by uninstantiated polymorphic generic MIR via `tcx.mir_keys(())` (unless `--no-polymorphic-lib`). Callees whose MIR is available expand into `CallGraphNode::WithBody` when permitted by `CrateExpansionPolicy::should_expand_def` (always local crate; sibling Cargo workspace crates by default under `--expand-scope workspace`, stopping at modeled primitive boundaries unless unlocked via `--expand-crates` / `-l`); disallowed or opaque callees become `WithoutBody`.
2. **Thread Control & Nested Callables**:
   - `CallSiteCollector::visit_terminator` classifies calls via `classify_thread_control` (`#[pn::pn_*]` attributes, `RAYON_JOIN_PATTERNS`, and `KeyApiRegex`) plus `classify_async_join_by_ty` (since `.await` lowers to `core::future::Future::poll`, join detection inspects whether the awaited argument type is `JoinHandle`).
   - `handle_spawn_call` inspects `args.iter().take(2)` via `operand_closure_instance` (`Closure`, `Coroutine`, `CoroutineClosure` via `tcx.coroutine_for_closure`, or `FnDef`) to populate `spawn_calls`.
   - `visit_local_decl` calls `collect_nested_callables` (up to depth 4, peeling `Ref`/`RawPtr`/`Tuple` and combinator wrappers such as `Pin`, `MaybeDone`, `PollFn`, `Timeout`, `__tokio_select_util`) to pull nested closures and coroutines into the call graph.
3. **Custom `Drop` Glue Discovery**:
   - On `TerminatorKind::Drop`, `collect_custom_drop_defs_matching` recursively inspects `Adt::destructor(tcx)`, fields, tuples, and arrays up to `MAX_CUSTOM_DROP_DEPTH = 8` for policy-allowed custom `Drop::drop` implementations and adds call-graph edges.
   - During lowering (`mir_to_cir.rs`), each `Drop` (and `core::mem::drop` / `std::mem::drop`) emits `CirTerminator::DropGlueCall { callee_funcs: Vec<u32>, .. }` chaining all resolvable composite destructors in drop order.
4. **One-Round PTA Indirect-Call Expansion**:
   - `collect_indirect_callees_via_pta` scans `TyKind::FnPtr` and `Fn::call` / `FnMut::call_mut` / `FnOnce::call_once` sites, querying `AliasEngine::resolve_indirect_callees`.
   - `resolve_indirect_callees_via_pta` populates `indirect_call_targets[(caller_def, bb_idx)]`, adds edges, and runs `CallGraph::analyze` on newly discovered instances before `callback.rs` rebuilds `AliasEngine`.
5. **Reachability Filtering & Deduplication (`mir_to_cir.rs`)**:
   - `compute_reachable_instances` combines `entry_reachable` (BFS from `entry_fn`) and `translate_concurrent_roots` (local `WithBody` functions where `BlockingCollector` or `body_uses_concurrency_apis` finds concurrency primitives, plus all transitive callees).
   - `extract_mir_cir` excludes functions failing `crate_filter_match` or matching `should_ignore_function` (`::fmt::`, `::test::`, `::tests::`, `::bench`, `serialize`/`deserialize`), and deduplicates monomorphizations by `DefId` (`seen_defs`).

---

## 2. Whole-Program k-CFA Pointer Analysis (`src/memory/`)

### 2.1 Layering

- `src/memory/pointsto.rs`: Public query vocabulary (`AliasId { instance_id, local, array_index, field }` and `ApproximateAliasKind::{Probably, Possibly, Unlikely, Unknown}`).
- `src/memory/alias_engine.rs`: Thin eager facade over `PtaAliasAnalysis`.
- `src/memory/pta/`: Andersen inclusion-based worklist solver (`Constraint::{AddressOf, Copy, Load, Store, Offset}`), with its core (`intern`, `context`, `loc`, `constraint`, `solver`, `result`, `interproc`) decoupled from `rustc_private`.

### 2.2 Context Sensitivity, Field Sensitivity & Coroutine Layouts

- **k-CFA Contexts**: `KCallSite` retains the last `pta_k` (default `1`, `--pta-k`) `CallSite { func, bb }` entries. Heap allocations (`LocArena::heap_ctx`) carry the bounded k-CFA calling context `self.ctx` preserved in `CiKey::Heap { ctx: ContextId, site, path }` so factory helpers called from distinct call sites (up to depth `pta_k`) remain distinct abstract objects. `PtaAliasAnalysis::build` seeds every call-graph node under `Context::empty()`, and `collapsed_receiver_points_to` collapses `Var` contexts while preserving `Heap` contexts into `CiKey`s at query time — falling back to `stored_into` only when `base_pointees.is_empty()` so empty `Context::empty()` stubs never merge distinct caller parameters through shared callees such as `Mutex::lock`.
- **Field Sensitivity**: `PlaceWalk` converts `Field(f)` projections into `Constraint::Offset` (resolved dynamically in `Solver::solve` up to `FIELD_DEPTH_CAP = 8`) and collapses `Index`/`ConstantIndex`/`Subslice`/`Downcast` to `ProjKind::Index`. `typeutil::leaf_field_paths` flattens structs, tuples, closures, enums (merging variant fields and deduplicating leaf paths), and arrays/slices up to `FLATTEN_DEPTH = 6` (`expand_aggregate_copy` skips dereferenced sources cleanly and composes `src_prefix · leaf_path`).
- **Closure vs Coroutine Environment Binding (`builder.rs` & `analysis.rs`)**:
  - `process_closure_aggregate` binds up to `MAX_UPVAR_FIELDS = 32` captured fields onto `clo_heap` (including `AggregateKind::CoroutineClosure` mapped to `tcx.coroutine_for_closure(*def_id)`), and `process_call` queues passed closures with their own return node rather than copying outer call arguments onto `clo_heap`.
  - Phase-2 environment binding branches on `tcx.is_coroutine(def_id)`: closures bind `_1.field_i ⊇ clo_heap.field_i`, whereas **coroutines** bind `_1.0` (`Pin<&mut State>`) to `clo_heap`, enabling `(*_1.0 as variant#N).k` projections inside async tasks to alias outer `Arc<Mutex<T>>` allocations.
- **Internal 4-Round Indirect Solving**: `PointerAnalysis::solve` performs up to 4 fixed-point rounds of indirect-call edge binding for policy-allowed non-generic `fn_item_global` and `Closure` heaps (unpacking local `Fn*` tuple args).

### 2.3 Library Call Models, Summary Resources & Export

- **Built-in Models (`pta/builder.rs` & `pta/model/`)**: `Box`/`Arc`/`Rc::new` (fresh heap + field copy), `Box::into_raw`, `CloneModel` (`Arc/Rc::clone`, `ptr::read`), `ArcRcDerefModel`, `IndexModel` (`::index`), `AtomicPtrStoreModel` + `AtomicPtrLoadModel` (`store`/`load`/`swap` emitting `Store`/`Load` + `Copy`), and `UnknownModel` (seeds fresh heap, copies pointer arguments into `dest`, writes sibling pointer arguments through `mut_ref_args`, and uses dedicated `CallNodes::fresh_ptr` to write `fresh_heap` without feeding `dest`/`args` back into `&mut` slots).
- **Must-Singleton vs Summary Classification**: `compute_mir_loop_bbs` detects intraprocedural MIR loop blocks and inserts loop-local `Call` heap allocations into `summary_nodes`; `IndexModel` adds both `dest` and container `arg0` to `summary_nodes`. `export_points_to_index` materializes `summary_allocs` alongside `RoaringBitmap` points-to sets and `type_param_groups` (guarded to locals with empty/unresolved pointees, preserving inner ADT names for `Arc`/`Rc`/`Box` wrappers).

---

## 3. MIR → `CirProgram` Lowering Details

### 3.1 Coroutine State Mapping (`src/frontend/coroutine_layout.rs`)

- `CoroutineLayoutResolver` peels up to 8 `Ref`/`RawPtr`/`Pin` layers off `_1` to obtain `tcx.coroutine_layout(cid, coro_args)` (or `coroutine_layout_raw()`).
- Maps `(*state as variant#v).field_f` via `layout.variant_fields[v][f]` to canonical `CoroutineSavedLocal`s encoded with `COROUTINE_SAVED_FIELD_TAG = 0x8000_0000`, keeping saved locals disjoint from upvar indices (`0, 1, 2, ...`).
- `collect_variant_drop_saved_locals` walks `body.coroutine_drop()` across non-cleanup paths to supply `build_coroutine_drop_variants` with per-variant lock/semaphore releases for `CirTerminator::CoroutineDrop`.

### 3.2 Tokio Async Future Tracking & Combinators (`src/frontend/mir_to_cir.rs`)

- **3-Pass 2-Hop Provenance**: Tracks `future_origins` across `Ref`, `CopyForDeref`, `Use`, `IntoFuture::into_future`, `Pin::{new_unchecked, as_mut}`, and `DerefMut::deref_mut` for:
  - `tokio::sync::{Mutex::lock*, RwLock::{read*, write*}, Semaphore::acquire*, Barrier::wait, Notify::notified, mpsc::{send, recv}}`,
  - `tokio::time::{sleep, sleep_until, Interval::tick, timeout}`,
  - `tokio::io::{read_exact, read_until, read_line, write_all, flush}` (`CancelUnsafeIo`), and `JoinHandle`.
  - At `::poll`, BFS along `assign_forward_from_local` binds downstream guard/permit slots (`tokio_guards`, `sem_permits`). `Poll::Pending` `Return` blocks locate their `SwitchInt` continuation as `suspend_resume_bb`.
- **`tokio::select!` & `tokio::join!`**: `extract_select_branches_from_poll_fn` inspects the `poll_fn` upvar tuple (tracking branch durations and `Barrier::wait` metadata through coroutine-saved `PlaceSlot` tuples) to emit `CirSelectBranch::{Coroutine, BarrierWait { barrier_key, parties }, Timer { duration_ns }, ExternalReady}` (detecting `select!` via `__tokio_select_util`, callee path, or `outer_expn_data().macro_def_id`, never raw span debug strings; logging `ApproximationWarning::DegradedSelectMacro` if empty) and prunes disabled `__tokio_select_util` panic branches.
- **Timers & Blocking Syscalls**: Extracts constant `Duration` values (including 12-byte `ConstValue::Indirect`); lowers `KeyApiRegex::blocking_syscall` calls inside functions to `CirTerminator::BlockingSyscall`. `default_async_spawn` matches `tokio...::spawn(?:_local)?\b` so `tokio::task::spawn_blocking` is never misclassified as `TokioTask`.

### 3.3 Sync Locks, Channels, Raw Pointers & Atomics

- **Sync Guards & Condvars (`src/frontend/blocking.rs`)**: `BlockingCollector` detects `MutexGuard`/`RwLock*Guard` and `Condvar` (for `std`, `parking_lot`/`lock_api`, `spin`, and `#[pn::pn_*]`, peeling `TyKind::Ref` for `std::sync::Condvar` and `parking_lot::Condvar`, excluding `async`/`tokio`/`future`/`loom` paths), queues projected `Assign` moves, and traces backward to `lock_objects` (registering coroutine-stored guards via `register_projected_guard`). `mir_to_cir.rs` tracks `condvar_wait_results` (forwarded on unprojected assigns) so `cvar.wait(guard).unwrap()` never emits a second `LockAcquire`.
- **Channels (`mir_to_cir.rs`)**: `classify_channel_local` computes `pair_key` from `(ChannelKind, elem_ty)`; `detect_mpsc_bound` returns `DetectedChannelBounds` separating `tokio_mpsc`, `std_sync`, and `has_std_unbounded` with saturating `u16::try_from` (ignoring `crossbeam_channel`). `Sender::clone` emits `ChannelClone`; non-cleanup `Drop`/`::drop` of `Sender`/`Receiver` and `Receiver::close` emit `ChannelClose { is_receiver, .. }`; `core::mem::drop`/`std::mem::drop` also checks custom destructors via `collect_custom_drop_defs_matching`. `populate_channel_recv_eof_targets` tracks `ChannelRecv` destination locals through direct moves/refs/casts (up to 8 hops past `Poll::Ready`) and matches `Option::None` (`0`) or `Result::Err` (`1`) strictly on tracked locals.
- **Shared Memory (`SharedMemRecognizerRegistry`) & Atomics**: `src/frontend/shared_mem.rs` registers three built-in `DataRace` plugins (`RawPtrDerefRecognizer` for `*mut`/`*const` dereference reads/writes — retained in `Assert`-terminated blocks under `OptLevel::No`, skipped in cleanup blocks; `InteriorMutCallRecognizer` for `Cell`, `RefCell`, and `Rc::clone`; and `RawPtrCallRecognizer` for `core::ptr::{read*,write*,replace,swap}`). Atomics require `::atomic::` paths or `is_atomic_ty` receivers (covering `compare_exchange_weak`, `fetch_max`/`min`/`nand`/`update`, and reading `success` ordering at `ord_idx = 3` for 5-arg `compare_exchange`), `Barrier::new(n)` propagates constant party counts into `BarrierWait`, and `tokio::sync::Semaphore` extracts constant `new(N)` permits (including `0`, though `pn-model` currently floors the pool init to `max(N, 1)`) and `acquire_many` counts. Panic detection also matches `std::panicking::begin_panic` and `std::rt::begin_panic`.

### 3.4 Loops, Boolean Predicates & Unwind Cleanup

- **`CycleRetentionPolicy` (`apply_cfg_cycle_policy`)**: Under default `ResourceTouching`, reverse-BFS identifies natural loops over CIR blocks and retains back-edges iff any block in the loop touches shared memory, concurrency/timer/blocking/`DropGlueCall` terminators, `Poll::Pending` suspends, or resolved `Call`s.
- **Demand-Driven & Lazy Predicates (`populate_bool_predicates`, `collect_predicate_decls`)**: Eagerly tracks unprojected `bool` locals switched on `>= 2` times (or `>= 1` time with a constant `bool` assignment), and emits `CirPredicateDecl { lazy: true }` for negated `bool`s, 2..=8-variant `enum` discriminants, and coroutine-saved `bool`s across `.await` so lightweight CEGAR (`--cegar-iters`) only materializes `PredicateFlag`s needed to refute spurious traces.
- **Unwind / Cleanup**: Frontend retains `is_cleanup` blocks and records `unwind` targets on `Panic`, `LockAcquire`, `Call`, and `DropGlueCall` (omitting `unwind` on `Assert` and plain `Drop`). Although `UnwindCompat::unwind_enabled_compat()` in `src/callback.rs` defaults to `false`, `crates/pn-model/src/plugin.rs` automatically includes cleanup blocks and wires unwind edges (plus per-function `func_unwind_ends`) whenever a function has explicit `Panic { unwind: Some(_) }`, calls a transitive unwinding callee (`can_unwind_funcs`), or has cleanup blocks containing `DropGlueCall`/`LockAcquire`/`LockRelease`, emitting `CleanupPathSimplified` only when remaining cleanup/unwind edges are skipped.
