# Roadmap Track B: Sound Abstract Refinement & Extended Async/Protocol Bug Detectors

> **Core Design Principle**: Built strictly on top of the **untimed Place/Transition (P/T) net** over-approximation, every enhancement in this track obeys the **Soundness Invariant**:
> 1. **Sound Refinements (`R-*`)** prune *only* logically infeasible contradiction paths (e.g., `x == true ∧ x == false`, or distinct heap instances conflated into a single self-contending summary lock) and **never** rely on timing or scheduling heuristics.
> 2. **Extended Bug Detectors (`D-*`)** introduce new resource/effect place roles and temporal/state predicates over the untimed P/T reachability graph to catch high-value Rust/Tokio bugs beyond classic lock cycles.

## Capability Checklist (Auto-Checked via CI Probes)

> Items below carry machine-verifiable probes (`<!-- probe: ... -->`) evaluated automatically by [`scripts/sync_roadmap_checklist.py`](../scripts/sync_roadmap_checklist.py) and [`.github/workflows/roadmap-auto-check.yml`](../.github/workflows/roadmap-auto-check.yml) whenever implementation commits land on `roadmap/**` or `main`.

- [x] **[R-001] Sound Boolean & Discriminant Path-Feasibility Places（路径可行性布尔与 `Result`/`Option` 判别式谓词库所精化）** <!-- probe: id=R-001; all=symbol:crates/pn-ir/src/net.rs:PredicateFlag,test:crates/pn-model/src/lib.rs:discriminant_predicate_prunes_infeasible_branch_without_unsoundness -->
- [x] **[R-002] PTA Must-Singleton vs Summary Resource Distinction（唯一实例强更新与集合/循环汇总资源池区分）** <!-- probe: id=R-002; all=symbol:crates/pn-ir/src/db.rs:is_summary_resource,test:crates/pn-check/src/detectors.rs:summary_lock_resource_suppresses_spurious_double_lock -->
- [x] **[D-001] `tokio::select!` Cancellation-Safety Violation Detector（`select!` 取消安全性违例双阶段副作用检测 `PN042`）** <!-- probe: id=D-001; all=symbol:crates/pn-check/src/detectors.rs:CancelSafetyViolation,test:crates/pn-check/src/detectors.rs:detects_select_cancel_unsafe_partial_mutation -->
- [x] **[D-002] Blocking-in-Async I/O & Worker-Pool Starvation Detector（异步上下文同步阻塞与执行器饥饿检测 `PN043`）** <!-- probe: id=D-002; all=symbol:crates/pn-check/src/detectors.rs:BlockingInAsync,test:crates/pn-check/src/detectors.rs:detects_sync_blocking_call_inside_async_poll -->
- [x] **[D-003] Channel `Sender` Ref-Count & Orphan-Task Shutdown Hang Detector（通道引用计数泄漏与关闭挂起检测 `PN044`）** <!-- probe: id=D-003; all=symbol:crates/pn-ir/src/net.rs:ChannelLiveSenders,test:crates/pn-model/src/lib.rs:orphan_sender_clone_causes_receiver_shutdown_hang -->

---

## Technical Schemes

### `[R-001]` Sound Boolean & Discriminant Path-Feasibility Places

- **Motivation (False-Positive Reduction without Unsoundness)**: Currently `CirTerminator::Switch` explores all `SwitchInt` targets unconditionally. When a lock guard or protocol step is conditioned on a boolean flag, `Result::is_ok()`, or a finite protocol `enum` (`Idle | Active | Closed`), unconditional branching allows impossible traces that acquire on `Ok` and skip release on `Err` (or violate `Condvar::wait_while` loop guards).
- **Sound P/T Net Encoding**:
  1. Add `PlaceRoleKind::PredicateFlag { id: u32, variant: u8 }` (`is_resource() == true`, 1-safe) in `crates/pn-ir/src/net.rs`. For a finite $k$-valued predicate, create $k$ complementary places satisfying the structural P-semiflow $\sum_{i=0}^{k-1} p_i = 1$ (verifiable automatically by `pn-check`'s Farkas P-invariant engine!).
  2. Slice backward from concurrency-controlling `SwitchInt`s in `mir_to_cir.rs` (demand-driven: only materialize predicate places for `bool` / `Option` / `Result` / `AtomicBool` locals that control lock, condvar, or channel branches).
  3. Assignments/stores transition token ownership `p_old -> p_new`; `Switch` branch transitions attach `NetArcKind::Read(1)` on the matching `PredicateFlag` variant. If a predicate receives an unknown external value, transfer non-deterministically to any `p_i` so over-approximation Soundness is strictly preserved.

---

### `[R-002]` PTA Must-Singleton vs Summary Resource Distinction

- **Motivation**: When a program allocates locks inside a loop or container (`Vec<Mutex<T>>`, `DashMap` shards, tree nodes), static `AllocSite`s represent **multiple runtime instances** (`is_summary_resource = true`). Treating a summary lock identically to a singleton (`capacity = 1`) causes spurious `DoubleLock` (`PN004`) and false self-deadlocks whenever one thread locks `shards[i]` and `shards[j]` (`i != j`).
- **Sound P/T Net Encoding**:
  1. In `src/memory/pta/`, classify an `AllocSite` as `Summary` if it resides inside a loop, comes from an indexed container model (`model::index`), or is instantiated across multiple dynamic calls beyond $k$-CFA context depth; record `is_summary_resource: bool` in `ResourceMeta` (`crates/pn-ir/src/db.rs`).
  2. For `Summary` locks: keep cross-unit `AliasUnknownPolicy::Conservative` merging so inter-thread AB-BA cycles remain **100% Sound**, while parameterizing the summary pool capacity (`cap >= 2`) or relaxing same-unit `DoubleLock` (`PN004`) unless proven `MustAlias` on the same index/pointer local.

---

### `[D-001]` `tokio::select!` Cancellation-Safety Violation Detector (`PN042`)

- **Bug Pattern**: Unlike lock leaks on drop (solved by `CoroutineDrop`), **cancel-unsafe futures** lose data or leave half-mutated protocol state when dropped mid-`.await` by a winning sibling branch in `tokio::select!` (e.g., `AsyncReadExt::read_exact`, `BufRead::read_until`, multi-`.await` state mutations, or consuming from one channel and awaiting a second `send().await` inside a `select!` branch).
- **Untimed P/T Net & Detector Design**:
  1. Add 1-safe `PlaceRoleKind::UncommittedEffect { unit: ExecUnitId, site: u32 }` and known cancel-unsafe API rules (`tokio::io::AsyncReadExt::read_exact`, multi-await shared write before commit, etc.) in `mir_to_cir.rs`.
  2. Entering the first side-effecting step inside a `cancellable_funcs` coroutine outputs `+1` to `UncommittedEffect`; completing the branch's terminal delivery consumes `-1`.
  3. On `SemanticAction::SelectWinCancel { cancelled_units, .. }`, `EvalContext` in `crates/pn-check/src/eval_ctx.rs` checks whether any `u in cancelled_units` has `marking[UncommittedEffect(u)] > 0` in the pre-state of `win_t`. If reachable, report `FindingKind::CancelSafetyViolation` (`PN042`) with a Foata witness trace pinpointing the exact mid-`.await` suspension point where data/mutation was truncated.

```mermaid
flowchart LR
    START["Branch start"] --> EFF["step1_effect_t (read/mutate)"]
    EFF -->|"+1"| DIRTY(("UncommittedEffect"))
    EFF --> SUSP["mid-suspend .await"]
    SUSP --> COMMIT["commit_return_t"]
    DIRTY -->|"-1"| COMMIT
    WIN["Sibling select_win_t"] -. "Check DIRTY > 0 => PN042!" .-> DIRTY
```

---

### `[D-002]` Blocking-in-Async I/O & Worker-Pool Starvation Detector (`PN043`)

- **Bug Pattern**: Calling synchronous blocking operations (`std::thread::sleep`, `std::fs::*`, `std::net::*`, `std::sync::mpsc::Receiver::recv`, `Condvar::wait`, or heavy synchronous lock wait) directly inside an `async fn` / `tokio::spawn` body (without `tokio::task::spawn_blocking`) stalls Tokio worker threads and can deadlock the executor when all workers block waiting for an unpolled async task to wake them.
- **Untimed P/T Net & Detector Design**:
  1. Recognize blocking stdlib/syscall APIs in `src/frontend/api_regex.rs` & `mir_to_cir.rs`, emitting `CirTerminator::BlockingSyscall` → `SemanticAction::BlockingSyscall { unit, api_name }`.
  2. Exclude subgraphs rooted at `tokio::task::spawn_blocking`.
  3. In `crates/pn-check/src/detectors.rs`, report `FindingKind::BlockingInAsync` (`PN043`) whenever an `ExecUnitKind::AsyncTask` / `MainThread` async coroutine executes `BlockingSyscall`, and optionally bind a bounded `RuntimeWorkerPool(N)` place so worker-exhaustion deadlocks surface directly as reachable `GlobalDeadlock`s with full multi-task counterexample traces.

---

### `[D-003]` Channel `Sender` Ref-Count & Orphan-Task Shutdown Hang Detector (`PN044`)

- **Bug Pattern**: A classic Rust/Tokio liveness bug occurs when `main` or a consumer loop runs `while let Some(msg) = rx.recv().await { ... }` expecting termination once all producers finish, but a spawned background task (or parent scope) retains an undropped `Sender` clone while waiting on a shutdown signal or join—causing permanent hang.
- **Untimed P/T Net & Detector Design**:
  1. Add `PlaceRoleKind::ChannelLiveSenders(ResourceId)` (`initial = 1`, `capacity = Some(32)`) in `crates/pn-ir/src/net.rs`.
  2. Track `Clone::clone` on `mpsc::Sender` / `SyncSender` (`+1` to `ChannelLiveSenders`) and `Drop` of `Sender` locals / coroutine fields (`-1` from `ChannelLiveSenders`, including inside `CoroutineDrop`!).
  3. Model `rx.recv()` returning `None` (EOF exit from loop) as a transition guarded by `NetArcKind::Inhibitor(1)` on **both** `ChannelLiveSenders(res)` (`== 0`) and `items_ready` (`== 0`). If a live `Sender` remains held by a blocked/parked unit, the EOF transition never enables and `pn-check` soundly detects the hang as `PartialDeadlock` / `ChannelShutdownHang` (`PN044`).
