# False Positives & False Negatives Guide

> Language: **English** | [简体中文](zh-CN/false-positives-and-negatives.md)

This document catalogs all known sources of **False Positives (FP)** and **False Negatives (FN)** across the ConcBugDect-Rust pipeline—from MIR extraction and k-CFA pointer analysis to Petri net modeling, state-space exploration, detectors, and report generation—grounded directly in the current implementation.

---

## 1. Theoretical Baseline: Untimed P/T Net Soundness

ConcBugDect-Rust models concurrent Rust programs as **untimed Place/Transition (P/T) Petri nets**:
1. **Timing Over-Approximation**: Execution speeds, scheduler delays, and thread interleavings are modeled as unconstrained non-deterministic choices ($[0, +\infty)$).
2. **Value-Insensitive Branching**: General arithmetic values and heap shapes are abstracted away by default. In principle, value-insensitive branching admits **FPs** while preserving **soundness (no FNs)** whenever concurrency edges and resource identities are faithful.
3. **Practical Tradeoffs & Current Gaps**: Bounding state spaces (capacities, `state_limit`, single-instance functions), conservative cross-function unknown alias unification, and unmodeled Rust constructs (default-disabled unwind cleanup paths, remaining external-FFI approximations) introduce both **structural FPs** and **unsoundness FNs** documented below.

---

## 2. Catalog of False Positives (FPs)

### 2.1 MIR Frontend & k-CFA Pointer Analysis (`src/frontend/`, `src/memory/`)

| ID | Mechanism & Location | Observed FP | Exact Root Cause |
| --- | --- | --- | --- |
| **FP-F1** | Over-broad `type_param_groups` / `may_alias_via_type_param` (`src/memory/pta/adapter.rs:75-137, 205-210, 304-327`) | Distinct locks/atomics collapse into one resource | Unifies parameters at the same index with the same normalized type across unrelated functions; when `same_func == true`, skips the index check and aliases distinct same-typed params (`fn f(a: &Mutex<T>, b: &Mutex<T>)`). |
| **FP-F2** | Context-insensitive heap allocations in k-CFA (`src/memory/pta/loc.rs:110-116`, `builder.rs:985-992`) | Factory helpers merge distinct locks | `LocArena::heap` always uses `Context::empty()` even when `pta_k >= 1`; repeated calls to `make_mutex()` share one heap node. |
| **FP-F3** | Array/slice index collapsing & projection depth cap (`builder.rs:410-420`, `model/index.rs:28-35`, `loc.rs:20`) | `arr[0]` and `arr[1]` alias, causing `RwLock`/data-race FPs | `Index`/`ConstantIndex`/`Subslice` collapse to `ProjKind::Index`; `IndexModel` copies container to result; `FIELD_DEPTH_CAP = 8` truncates deeper paths. |
| **FP-F4** | Intraprocedural-only summary loop tagging (`src/memory/pta/builder.rs:299-357`) | Locking two items from a loop-called factory self-deadlocks | `compute_mir_loop_bbs` only marks allocations directly inside the same function's loop body as `summary_nodes`, leaving factory-returned locks at capacity `1`. |
| **FP-F5** | Channel pairing by `(ChannelKind, elem_ty)` & global first bound (`mir_to_cir.rs:214-252, 3197-3289`) | Independent same-typed channels share tokens or get wrong bound | `pair_key` ignores PTA identity (`"tokio_mpsc:i32"`); `detect_mpsc_bound` applies the first constant bound found anywhere in the crate globally. |
| **FP-F6** | Unmodeled value arithmetic / complex expressions (`mir_to_cir.rs`) | Correlated integer/heap branches still explore infeasible paths | Negated `bool`s, `enum` discriminants (2..=8 variants), and coroutine-saved `bool`s across `.await` are now extracted lazily and refined via CEGAR (`--cegar-iters`, default `4`); remaining arbitrary value comparisons stay abstracted as non-deterministic switches. |
| **FP-F7** | Hardcoded `BarrierWait { parties: 2 }` (`mir_to_cir.rs:2665-2676`) | `Barrier::new(1)` always deadlocks | Ignores the actual `Barrier::new(n)` argument. |
| **FP-F8** | Single-field projection truncation (`blocking.rs:373-379`, `pointsto.rs:53-61`) | Nested struct locks (`self.a.mu` vs `self.b.mu`) merge | `DefSource::Borrow` keeps only the last `Field`, while `AliasId::from_place` keeps only the first. |
| **FP-F9** | `UnknownModel` copies all args into return & sibling `&mut` params (`pta/model/unknown.rs:29-55`) | Unrelated arguments pollute return / `&mut` points-to sets | Soundly copies every pointer argument into `dest` and writes sibling pointer args / `fresh_heap` through `mut_ref_args` parameters. |
| **FP-F10** | `spawn_blocking` misclassified as `TokioTask` (`src/config.rs:231`, `mir_to_cir.rs:2837`) | Blocking I/O inside `spawn_blocking` triggers `PN043` | `default_async_spawn` (`tokio...::spawn`) lacks a word boundary and matches `tokio::task::spawn_blocking`. |
| **FP-F11** | Loop `Interval::tick()` fixed at `duration_ns = 0` (`mir_to_cir.rs:948-956`) | Periodic tick out-prioritizes all timers under `--timer-order` | Keyed on `(iv_slot, bb_idx)`, so a single loop-body `.tick().await` stays at `tick_ord == 0`. |
| **FP-F12** | Bare-name `atomic_api_from_name` & `compare_exchange` `failure_ord` (`mir_utils.rs:10-19`, `mir_to_cir.rs:2934-2944`) | Non-atomic `load`/`swap` tagged or CAS under-synchronized | Matches last path segment only; `ReadWrite` reads last arg (`failure_ord`) instead of `success_ord`. |
| **FP-F13** | Non-coroutine/non-Sleep `select!` arms lowered as `ExternalReady` (`mir_to_cir.rs:2768-2812, 3743-3773`) | Blocked `mpsc::recv` / `Notify` arm wins unconditionally | `ExternalReady` has no blocking precondition and can preemptively cancel sibling arms. |

### 2.2 Petri Net Modeling (`crates/pn-model/`)

| ID | Mechanism & Location | Observed FP | Exact Root Cause |
| --- | --- | --- | --- |
| **FP-M1** | Single-instance `CirFunc` on recursive/combinator/spawned closures (`plugin.rs`, `tasks.rs`) | Spawning same closure twice or recursive/combinator helpers still share `FuncStart(1)` | `Pure`, acyclic branching (`InlineGraph`), `InlineLeaf`, and reentrant `OpaqueWrapper` helpers are now modularly summarized (`summary.rs`, unless `--no-summaries`); remaining functions still share one `FuncStart(cap=1)` / `FuncEnd(cap=1)`. |
| **FP-M2** | Summary `RwLock` keeps full write weight & summary `Mutex` capped at 2 (`sync_locks.rs:60-89`, `tokio_async.rs:73-95`) | Locking 2 summary `RwLock`s or `>= 3` summary `Mutex`es deadlocks | Summary `RwLock` write still consumes 10 tokens; summary `Mutex` caps at `2`. |
| **FP-M3** | `Drop` ignores projected guards & `LockRelease` lacks fallback (`sync_locks.rs:230, 271`) | Struct-field guards never release on `Drop` | `CirTerminator::Drop { local }` queries `field: None` only; `LockRelease` skips `lock_receiver_lookup`. |
| **FP-M4** | `ScopedThread` joins at `FuncReturn` (`tasks.rs:69-90`) | Conditional scoped spawns deadlock `FuncReturn`; post-scope code races | Wires `c_end` to `ensure_return_exit` rather than scope exit. |
| **FP-M5** | Loop `Vec<JoinHandle>` pops only 1st handle (`tasks.rs:104-110`) | `for h in handles { h.await }` deadlocks on iteration 2 | `vec_spawn_ends.pop_front()` runs statically once per `Join` BB. |
| **FP-M6** | Preemptive interleaving of cooperative async / `select!` branches (`tokio_async.rs:751-930`) | Single-threaded tasks holding sync locks between `.await`s contend | All units/branches interleave freely at every Petri net transition. |
| **FP-M7** | `--timer-order` FPs (`plugin.rs:1256-1262, 1310-1335`) | Full bounded channels, barriers, or writer-blocked `RwLockRead` starve slower timers | Those waits do not reset `TimerEpoch`; `PendingContendYield` ignores `WriterWaiting` and omits `ParkedWaiter` input on `TokioRwLockWrite`. |
| **FP-M8** | `AsyncTimeout` does not abort hanging `inner_func` & `UncommittedEffect` unit-global check (`tokio_async.rs:689-722`, `plugin.rs:1655-1707`) | `timeout(d, hang_fut)` deadlocks; post-last-`.await` mutation triggers `PN042` | `timeout` explores full `inner_func` execution; `attach_uncommitted_effects_for_unit` checks `has_suspend` globally rather than post-effect reachability. |
| **FP-M9** | Conservative cross-function unknown alias merging (`alias_unifier.rs`) | Unproven cross-function same-kind primitives without PTA facts merge under `--alias-unknown-policy conservative` | Unions unknown-provenance keys across distinct functions when `field`/`array_idx` do not conflict (pass `--alias-unknown-policy optimistic` to disable). |
| **FP-M10** | Unbounded channel saturation (16), empty `CoroutineDrop` sink & `by_local` transitivity | >16 unconsumed sends lost; empty `CoroutineDrop` blocks; unprojected local merges fields | `DEFAULT_CHANNEL_CAPACITY = 16`; empty `CoroutineDrop` emits 0 transitions; `by_local` bridges distinct fields via `field: None`. |

### 2.3 Engine, Detectors & Reporting (`pn-engine/`, `pn-check/`, `pn-report/`)

| ID | Mechanism & Location | Observed FP | Exact Root Cause |
| --- | --- | --- | --- |
| **FP-E1** | `remove_pure_self_loops` on remaining unconstrained cycles (`reduce.rs`) | *(Mitigated for sole busy-wait self-loops)* | Non-empty `NoopControl` self-loops are now retained unless every input place has another non-dropped outgoing transition. |
| **FP-E2** | Non-linear net reduction boundaries (`reduce.rs`, `eval_ctx.rs`) | *(Mitigated for `Reset`/`BroadcastTo` & `--spec` observables)* | `fuse_linear_sequences` now skips `Reset`/`BroadcastTo` precursors, preserves `cir_trace_tags`, and `collect_spec_observables` protects `--spec` places and transitions before reduction and exploration. |
| **FP-C1** | `PN020` syntactic `AV1`–`AV3` & `WeakMP` DFAs (`trace_automata.rs:174-706`) | Valid CAS loops, mutex-protected or unrelated `Relaxed` atomics trigger `PN020` | `AV1`–`AV3` lack dataflow dependence and stage resets and map `AtomicRmw` to `Store`; `WeakMP` ignores mutexes, fences, channels, and `Spawn`/`Join`. |
| **FP-C2** | `PN041` / `PN044` / `PN005` / `PN030` over-broad triggers (`detectors.rs`) | Ignored/handled `SendError` still fires `PN041`; unrelated deadlock holding `Sender` fires `PN044`; `PN005` duplicates `PN001`; pre-held guards fire `PN030` | `PN041` does not check whether `send()`'s `Err` return is handled; `PN044` inspects all `deadlock_states`; `PN005` skips global-deadlock filtering; `PN030` assumes locks are acquired inside the analyzed scope. |
| **FP-C3** | Substring `--spec` name matching (`eval_ctx.rs:360-402`) | `"t1"` matches `"t10"` in `--spec` predicates | `UnitRef`/`ResRef`/`PlaceRef` match via `.contains(...)` instead of exact symbol identifiers. |

---

## 3. Catalog of False Negatives (FNs)

### 3.1 MIR Frontend & k-CFA Pointer Analysis (`src/frontend/`, `src/memory/`)

| ID | Mechanism & Location | Missed Bug | Exact Root Cause |
| --- | --- | --- | --- |
| **FN-F1** | **`std::sync::Mutex::lock().unwrap()` across `.await` missed** (`blocking.rs:423-461`) | Projected `std::sync::MutexGuard` in coroutine state skips `PN040` / release | `lock()` returns `LockResult`; subsequent `unwrap()` into coroutine field is skipped by `destination.projection.is_empty()`. |
| **FN-F2** | **Unwind / Cleanup paths disconnected** (`callback.rs:614-618`, `mir_to_cir.rs:2071-2077`, `plugin.rs:486-500`) | Panic-time `Drop` double-locks / sender drops missed | `unwind_enabled_compat()` returns `false`; `Assert`/`Panic`/`Drop` drop `unwind`; `pn-model` emits `CleanupPathSimplified` warnings without wiring unwind edges. |
| **FN-F3** | **Monomorphization dedup by `DefId` & polymorphic generic bounds** (`mir_to_cir.rs`, `callback.rs`) | 2nd+ closure/type instantiation of generic helpers dropped; trait-bound callbacks, generic `T::drop`, and generic `async fn<T>` coroutine layouts opaque in polymorphic mode | `seen_defs.insert(def_id)` translates only the first `Instance`. Standalone `lib` crates now supplement `mono_items` with uninstantiated polymorphic MIR via `tcx.mir_keys(())` (disable with `--no-polymorphic-lib`, using `safe_*` normalization/resolution and skipping `coroutine_layout` for non-concrete args) AND support monomorphized verification via `--tests` / `--examples` / `--example <NAME>`. |
| **FN-F4** | **Indirect-call & `dyn Trait` coverage limits** (`callgraph.rs`, `pta/builder.rs`, `analysis.rs`) | Non-`Fn*` `dyn Trait` methods, generic fn ptrs, external closure callbacks missed | Concrete trait impls (`Instance::try_resolve`), `std::thread::Scope::spawn`, local `Fn*` closure tuple-arg unpacking, and 4 PTA indirect rounds are supported; `dyn Trait` vtables, generic fn ptrs, and non-local/generic items remain skipped. |
| **FN-F5** | **Single-receiver `BlockingCollector` & remaining alias/drop gaps** (`blocking.rs`, `ownership.rs`, `pta/builder.rs`) | Conditional locks, `&Condvar`, `parking_lot::Condvar`, `IndexMut` missed | `Arc::clone` / `core::clone` receiver tracing, prefix-inclusive aggregate return/param flow, projected closure upvars, and `mem::replace`/`ptr::read` PTA are handled; `resolve_guard_receiver` still picks the first chain, and `Condvar` skips refs / `parking_lot`. |
| **FN-F6** | **Composite struct `Drop` truncated to 1st field & depth 3** (`mir_to_cir.rs`, `callgraph.rs`) | 2nd+ field custom `Drop::drop` concurrency missed | Stops at first resolved custom destructor; sibling Cargo workspace destructors expand automatically under `--expand-scope workspace`, while third-party crate destructors stay skipped unless named via `--expand-crates` / `-l`. |
| **FN-F7** | **Shared-mem, atomic, channel & scope gaps** | Direct `static mut`, raw `UnsafeCell::get`, `NonNull`, `compare_exchange_weak`/`fence`/`fetch_update`; `flume`/`broadcast`/`watch`; `>32` upvars; unexpanded third-party crates | `Cell`, `RefCell`, `Rc::clone`, `core::ptr::{read*,write*,replace,swap}`, `std::thread::Scope::spawn`/`join`, and workspace-member MIR (`--expand-scope workspace`, or third-party penetration via `--expand-crates` / `-l`, bounded by `-b` and primitive API stops) are now supported; remaining patterns are omitted by frontend recognizers or filtered out by `should_ignore_function`. |

### 3.2 Petri Net Modeling (`crates/pn-model/`)

| ID | Mechanism & Location | Missed Bug | Exact Root Cause |
| --- | --- | --- | --- |
| **FN-M1** | **First-match-only `.next()` in Lock/Tokio/Condvar/Channel plugins** (`sync_locks.rs:145`, `tokio_async.rs:238`, `condvar_sync.rs:194`, `channels.rs:301`) | Multi-target may-alias locks/channels drop 2nd+ candidates | Unlike `AtomicModel`/`SharedMemModel`, only the first matched resource is wired. |
| **FN-M2** | **Single-phase `Barrier` & atomic `OnceCall`** (`condvar_sync.rs`) | 2nd-round `Barrier` & re-entrant `Once` deadlocks missed | `Barrier` `Read` never resets; `OnceCall` omits init closure body. |
| **FN-M3** | **Summary `Mutex` cap=2 & `sync_channel(0)` clamped to 1** (`sync_locks.rs:72`, `channels.rs:61`) | 2-thread AB-BA on *same* indexed element & rendezvous deadlocks missed | Cap `2` allows simultaneous lock holds; cap `1` allows unblocked 1st send. |
| **FN-M4** | **Single-instance closures & `AsyncTimeout` excluded from `cancellable_funcs`** (`plugin.rs:342-360, 702`) | Self-contention across 2 spawns of same closure & `PN042` inside `timeout` missed | `FuncStart(cap=1)` shares one unit; `AsyncTimeout::inner_func` not marked cancellable. |
| **FN-M5** | **`UncommittedEffect` ignores callee suspends & `AcquireTry`** (`plugin.rs:1664-1688`) | `select!` branches suspending in callees or `Mutex::lock().await` miss `PN042` | Checks suspend transitions only inside the local branch unit and skips `AcquireTry`. |
| **FN-M6** | **No `RuntimeWorkerPool` & silent `NoopControl` fallbacks** | Tokio/Rayon executor worker starvation missed | No bounded worker-pool place (`OpaqueCalleeSkipped` / `UnresolvedJoinTarget` warnings are emitted when falling back). |
| **FN-M7** | **`--timer-order` & weak-memory RMW gaps** (`plugin.rs:1078-1337`, `atomics.rs:148`, `tokio_async.rs:992`) | Cumulative sleeps, `main` leading timers, `Relaxed` RMW buffering missed | Compares per-site literal durations; `main` leading timer sets `pre_armed=true` without arming; `StoreBuffer` skips `AtomicRmw`/`CmpXchg`. |

### 3.3 Engine, Detectors & Reporting (`pn-engine/`, `pn-check/`, `pn-report/`)

| ID | Mechanism & Location | Missed Bug | Exact Root Cause |
| --- | --- | --- | --- |
| **FN-E1** | `state_limit` truncation (`explore.rs`, `symbolic.rs`) | Deep bugs unreachable past `50_000` states (non-deadlock truncation paths suppress `PN003`/`PN005`) | Default cap `50_000` stops explicit BFS; when explicit search truncates with zero deadlock states (or under `--symbolic-check`), `analyze_deadlock_structurally` emits an exact Siphon/Trap verdict on `N*` (`Inconclusive` if >256 places or unsupported arcs). |
| **FN-E2** | Weak saturating capacity & `weight == 0` 1-safe arcs (`explore.rs:122, 295-317`) | Overflow token loss hides buffer/over-release bugs | Outputs and `BroadcastTo` targets clamp silently at `capacity`. |
| **FN-E3** | General POR edge cases when `--por` is explicitly requested (`por.rs`) | Unsupported non-standard arcs disable POR ample shrinking | Property-tailored `PorMode` now enforces C4 for `Branching`, strong C3 cycle provisos for `Branching`/`Liveness`, and restricts sleep sets to `Safety`, avoiding branching/cycle soundness loss. |
| **FN-C1** | **`PN001` suppresses `PN002` & `PN003` single-witness filter** (`detectors.rs:393, 478, 533`) | `PN002` when a global deadlock exists, secondary wait cycles, and read-read RwLock re-entry missed | `PN001` early-returns; `PN002` breaks on first `ContendWait`; `PN004` skips RwLock read-read re-entry. |
| **FN-C2** | **Single-visit BFS `held_locks`** (`eval_ctx.rs:196-321`) | Alternative path holding a lock misses `PN004` / `PN040` | `held_locks[d]` only captures the first BFS path reaching state `d`. |
| **FN-C3** | **`PN044` global-only scan & `PN020`/`PN030` scope limits** (`detectors.rs`, `trace_automata.rs`) | Partial channel hangs, `CombinatorBranch` `AsyncAwaitAV`, SB/LB weak memory, per-unit order violations missed | `PN044` checks only `deadlock_states`; `WeakMP` covers 2-thread MP only; `PN030` `O(lock)` is not per-unit/multiplicity-counted. |
| **FN-C4** | GBA/ptLTL formula size caps & state-atom Fair-CTL limits (`ltl.rs`, `ctl.rs`) | Fair-CTL edge fairness & oversized `--spec` formulas skipped | `ltl.rs` `Nnf::X` `old`-set insertion is fixed; Fair-CTL still supports propositional state atoms only, and GBA (>48 `U`/`F`, >512 states) / ptLTL (>64 nodes, mixed past+future) caps skip verification. |
| **FN-R1** | **Foata `commute_for_min_switches` witness distortion** (`refiner.rs:128-160`) | Reordered cross-place witness steps & broken state IDs in `report.html`/`report.json` | Commutes solely by Petri net place independence without updating `from_state`/`to_state`. |

---

## 4. Triage & Tuning Guide

| Symptom | Diagnostic Flags | What to Inspect |
| --- | --- | --- |
| Suspected infeasible branch **FP deadlock / race** | `--viz-cir --viz-petrinet` | Check `cir.txt` for missing `predicate_guard` or `ExternalReady` `select!` arms. |
| Suspected **FP alias over-merge** | `--viz-pointsto -m pointsto` | Inspect `points_to_report.txt` for `type_param_groups`, `UnknownAliasConservative` warnings (`--alias-unknown-policy optimistic`), or `Index` container collapsing. |
| Unexpected `--timer-order` **FP / FN** | Compare with `--timer-order` disabled | Check whether channel/barrier/`RwLockRead` blocks fail to reset `TimerEpoch`, or loop `Interval::tick` stays at `0ns`. |
| Deep bug missed or `summary.json` shows `truncated: true` | `--state-limit 0 --threads 4` | Lift the `50_000` state cap; avoid `--por` when debugging `CTL`/`Starvation`/`DataRace`. |
| Missing functions / wrapper crates (**FN**) | `--full --viz-callgraph` | Verify `callgraph.dot` for unreached `dyn Trait` dispatch, external crates, or `should_ignore_function` skips. |
| Suspected net reduction dropping `--spec` places | `--no-reduce --viz-petrinet` | Compare `petrinet_raw.dot` vs `petrinet.dot` to confirm `Control` places were not fused away. |
