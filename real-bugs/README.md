# Real-World Concurrency Bug Suite (`real-bugs/`)

This directory contains a categorized collection of **20 real-world Rust concurrency bugs** sourced from the [LockBud](https://github.com/BurtonQin/lockbud) benchmark (`Data/BugReport.xlsx` and README PRs/issues) and the [RustSec Advisory Database](https://rustsec.org/). Its goal is to evaluate ConcBugDect-Rust on realistic concurrency patterns and pinpoint concrete engineering gaps to guide future improvements.

---

## 1. Taxonomy & Directory Layout

```text
real-bugs/
├── catalog.toml                  # Machine-readable manifest (20 cases across 5 categories)
├── run_real_bugs.ps1             # Windows PowerShell batch runner -> tmp/real-bugs-results/results.json
├── run_real_bugs.sh              # Linux / macOS bash runner -> tmp/real-bugs-results/results.json
├── double-lock/                  # 6 LockBud cases (PN001 / PN004)
├── conflict-lock/                # 3 LockBud cases (PN001 / PN002)
├── atomicity-violation/          # 3 LockBud + 2 RustSec cases (PN020)
├── data-race/                    # 3 RustSec cases (PN010 / PN020)
└── async-hazard/                 # 3 RustSec async/Tokio/futures cases (PN041 / PN042 / PN010)
```

Each case is a standalone Cargo package (carrying its own `[workspace]` table so it never conflicts with the root repository) plus a `bug.toml` provenance file:
- **`extracted-repro`** (10 cases): Standalone reproductions faithful to the upstream PR diff / issue snippet (used when the original repository is a full blockchain node, browser engine, windowing stack, or hypervisor).
- **`crate-dep`** (10 cases): Compiles and links the exact vulnerable version from crates.io (or exact pre-fix git commit) and exercises the buggy API from `src/main.rs`. The runner evaluates both the **driver crate** (`<id>/driver`) and the **upstream dependency crate** under `--full` (`<id>/upstream`).

---

## 2. Running the Benchmark Suite

```powershell
# Windows PowerShell (runs all 20 cases / 30 targets into tmp/real-bugs-results/)
.\real-bugs\run_real_bugs.ps1

# Run a single category or case filter
.\real-bugs\run_real_bugs.ps1 double-lock
.\real-bugs\run_real_bugs.ps1 teaclave-pr269
```

```bash
# Linux / macOS
./real-bugs/run_real_bugs.sh
./real-bugs/run_real_bugs.sh atomicity-violation
```

Outputs and logs are written under `tmp/real-bugs-results/` (gitignored), with aggregate metrics in `tmp/real-bugs-results/results.json`.

---

## 3. Baseline Detection Matrix (20 Bugs / 30 Runs)

Baseline executed with `pn.exe` (release build at `bf22fc6`) on `nightly-2026-11-30`:
- **Driver runs (20 total)**: **8** `DETECTED_EXPECTED`, **1** `DETECTED_OTHER` (false `PN001` deadlock on un-summarized macro wrapper), **11** `MISSED` (0 timeouts, 0 crashes).
- **Upstream `--full` library runs (10 total)**: **10** `MISSED` (`state_classes = 1`, `state_edges = 0` on all 10).

### 3.1 `double-lock/` (6 LockBud cases — 4/6 detected)

| Case ID | Upstream Ref | Kind | Mode | Status | Bugs | Rules | Net / States (`P / T / S`) |
| --- | --- | --- | --- | --- | ---: | --- | --- |
| `openethereum-pr289` | [openethereum#289](https://github.com/openethereum/openethereum/pull/289) | `extracted-repro` | `deadlock` | `DETECTED_EXPECTED` | 2 | `PN001, PN004` | `45 / 41 / 43` |
| `winit-pr1579` | [winit#1579](https://github.com/rust-windowing/winit/pull/1579) | `extracted-repro` | `deadlock` | `DETECTED_EXPECTED` | 2 | `PN001, PN004` | `28 / 22 / 19` |
| `qdrant-issue724` | [qdrant#724](https://github.com/qdrant/qdrant/issues/724) | `extracted-repro` | `deadlock` | `DETECTED_EXPECTED` | 2 | `PN001, PN003` | `48 / 38 / 168` |
| `grin-pr3337` | [grin#3337](https://github.com/mimblewimble/grin/pull/3337) | `extracted-repro` | `deadlock` | `DETECTED_EXPECTED` | 2 | `PN001, PN003` | `29 / 22 / 72` |
| `teaclave-pr269` | [teaclave-sgx-sdk#269](https://github.com/apache/teaclave-sgx-sdk/pull/269) | `extracted-repro` | `deadlock` | `MISSED` | 0 | — | `49 / 37 / 146` |
| `lighthouse-pr1241` | [lighthouse#1241](https://github.com/sigp/lighthouse/pull/1241) | `extracted-repro` | `deadlock` | `MISSED` | 0 | — | `37 / 29 / 34` |

### 3.2 `conflict-lock/` (3 LockBud cases — 3/3 detected)

| Case ID | Upstream Ref | Kind | Mode | Status | Bugs | Rules | Net / States (`P / T / S`) |
| --- | --- | --- | --- | --- | ---: | --- | --- |
| `parity-ethereum-pr11764` | [parity-ethereum#11764](https://github.com/openethereum/parity-ethereum/pull/11764) | `extracted-repro` | `deadlock` | `DETECTED_EXPECTED` | 3 | `PN001, PN003` | `48 / 37 / 167` |
| `grin-pr3340` | [grin#3340](https://github.com/mimblewimble/grin/pull/3340) | `extracted-repro` | `deadlock` | `DETECTED_EXPECTED` | 3 | `PN001, PN003` | `52 / 41 / 183` |
| `solana-pr10466` | [solana#10466](https://github.com/solana-labs/solana/pull/10466) | `extracted-repro` | `deadlock` | `DETECTED_EXPECTED` | 3 | `PN001, PN003` | `56 / 43 / 179` |

### 3.3 `atomicity-violation/` (5 LockBud + RustSec cases — 0/5 detected)

| Case ID | Upstream / Advisory | Pinned Crate | Mode | Driver Result (`P/T/S`) | Upstream `--full` Result (`P/T/S`) |
| --- | --- | --- | --- | --- | --- |
| `crossbeam-channel-451` | [crossbeam#451](https://github.com/crossbeam-rs/crossbeam/issues/451) | `crossbeam-channel =0.4.2` | `atomic` | `MISSED` (`0`, `18/16/39`) | `MISSED` (`0`, `373/353/1`) |
| `rand-911` | [rand#911](https://github.com/rust-random/rand/issues/911) | `rand =0.7.2` | `atomic` | `MISSED` (`0`, `11/8/17`) | `MISSED` (`0`, `542/458/1`) |
| `heapless-rustsec-2026-0575` | [RUSTSEC-2026-0575](https://rustsec.org/advisories/RUSTSEC-2026-0575.html) | `heapless =0.9.3` | `atomic` | `MISSED` (`0`, `14/10/19`) | `MISSED` (`0`, `1/0/1`) |
| `spin-rustsec-2019-0013` | [RUSTSEC-2019-0013](https://rustsec.org/advisories/RUSTSEC-2019-0013.html) | `spin =0.5.0` | `atomic` | `MISSED` (`0`, `26/20/51`) | `MISSED` (`0`, `10/6/1`) |
| `firecracker-issue2486` | [firecracker#2486](https://github.com/firecracker-microvm/firecracker/issues/2486) | `extracted-repro` | `atomic` | `MISSED` (`0`, `32/23/140`) | — |

### 3.4 `data-race/` (3 RustSec cases — 0/3 expected, 1 `DETECTED_OTHER`)

| Case ID | Advisory | Pinned Crate | Mode | Driver Result (`P/T/S`) | Upstream `--full` Result (`P/T/S`) |
| --- | --- | --- | --- | --- | --- |
| `crossbeam-deque-rustsec-2021-0093` | [RUSTSEC-2021-0093](https://rustsec.org/advisories/RUSTSEC-2021-0093.html) | `crossbeam-deque` `25f569c0` | `all` | `MISSED` (`0`, `16/12/27`) | `MISSED` (`0`, `1/0/1`) |
| `heapless-rustsec-2026-0580` | [RUSTSEC-2026-0580](https://rustsec.org/advisories/RUSTSEC-2026-0580.html) | `heapless =0.9.3` | `all` | `DETECTED_OTHER` (`2`: `PN001`, `30/22/96`) | `MISSED` (`0`, `1/0/1`) |
| `lock-api-rustsec-2020-0070` | [RUSTSEC-2020-0070](https://rustsec.org/advisories/RUSTSEC-2020-0070.html) | `lock_api =0.4.1` | `datarace` | `MISSED` (`0`, `24/15/5`) | `MISSED` (`0`, `1/0/1`) |

### 3.5 `async-hazard/` (3 RustSec cases — 1/3 expected)

| Case ID | Advisory | Pinned Crate | Mode | Driver Result (`P/T/S`) | Upstream `--full` Result (`P/T/S`) |
| --- | --- | --- | --- | --- | --- |
| `tokio-rustsec-2021-0124` | [RUSTSEC-2021-0124](https://rustsec.org/advisories/RUSTSEC-2021-0124.html) | `tokio =1.13.0` | `all` | `DETECTED_EXPECTED` (`1`: `PN041`, `34/27/24`) | `MISSED` (`0`, `4290/3980/1`) |
| `oneshot-rustsec-2026-0005` | [RUSTSEC-2026-0005](https://rustsec.org/advisories/RUSTSEC-2026-0005.html) | `oneshot =0.1.11` | `all` | `MISSED` (`0`, `54/53/53`) | `MISSED` (`0`, `28/18/1`) |
| `futures-intrusive-rustsec-2020-0072` | [RUSTSEC-2020-0072](https://rustsec.org/advisories/RUSTSEC-2020-0072.html) | `futures-intrusive =0.3.1` | `all` | `MISSED` (`0`, `18/12/5`) | `MISSED` (`0`, `482/487/1`) |

---

## 4. Empirical Tool Gaps Identified

Inspecting the actual `report.txt`, `summary.json`, `stderr.log`, and `cir.txt` outputs across all 30 runs reveals seven concrete engineering gaps:

1. **P0 — Library Crates Without `main()` Explore Zero States (`state_classes == 1`)**
   - Every `--full` library run (`tokio`, `crossbeam-channel`, `rand`, `spin`, `oneshot`, `futures-intrusive`, `heapless`, `crossbeam-deque`, `lock_api`) produced `state_classes = 1`, `state_edges = 0`.
   - Cause: `entry_func == None` leaves zero `FuncStart` places with `initial = 1`, so `explore()` immediately terminates at the empty initial marking; in addition, generic library items without local monomorphizations emit empty nets (`heapless`, `crossbeam-deque`, `lock_api` all produced `P=1, T=0`).
   - Fix direction: Synthesize concurrent multi-unit driver harnesses over public/exported concurrency methods (and instantiate generic harnesses) when analyzing `crate-type = lib` targets.

2. **P0 — Cross-Crate MIR Boundary (`WithoutBody` / `OpaqueCalleeSkipped`)**
   - All 9 non-Tokio `crate-dep` driver runs recorded `OpaqueCalleeSkipped` for every external synchronization, atomic, pool, or channel call (`crossbeam_channel::Sender::send`, `crossbeam_deque::Stealer::steal_batch_and_pop`, `spin::RwLock::new`, `lock_api::MutexGuard::map`, `futures_intrusive::sync::GenericMutex::try_lock`, `oneshot::channel`, `heapless::pool::boxed::BoxPool::alloc`).
   - Even when macro expansion pulled `MyPool::alloc` into the driver crate (`heapless-rustsec-2026-0580`), its inner `BoxPool::alloc` body lived upstream and stayed opaque.
   - Fix direction: Decode upstream crate MIR via `tcx.optimized_mir(def_id)` (enabled by `-Zalways-encode-mir` in dependency compilation) or extract cross-crate summaries (`CirProgram`) during multi-crate `cargo pn` builds.

3. **P1 — Shared Non-Summarized Functions Serialize Callers on `FuncStart(1)` (`firecracker-issue2486` FN & `heapless-rustsec-2026-0580` FP)**
   - In `firecracker-issue2486`, two spawned threads concurrently call `MetricsLogger::init()`. Although `cir.txt` correctly captures `AtomicLoad -> Switch -> AtomicStore` over unified `AtomicBool` locations, `FuncSummaryTable` rejects `init()` because it contains a `Switch` terminator. Consequently, both threads share a single `FuncStart(cap=1)` place, which serializes them and makes the `AV1` (`L1 -> S2 -> S1`) interleaving unreachable (`0` findings, plus 2 silent `deadlock_states`).
   - In `heapless-rustsec-2026-0580`, `MyPool::alloc` was rejected by `FuncSummaryTable` because it calls opaque `BoxPool::alloc`, creating 2 spurious `PN001` deadlocks when two threads allocate concurrently.
   - Fix direction: Expand `FuncSummaryTable` (or per-call-site instantiation / cloning) to handle small branching helpers (`Switch`) and explicit call-site re-entrancy instead of serializing concurrent calls on `FuncStart(1)`.

4. **P1 — `std::thread::scope` & `Cell` / `UnsafeCell` Data-Race Blind Spots (`lock-api-rustsec-2020-0070`, `futures-intrusive-rustsec-2020-0072`)**
   - Both driver runs stopped at `state_classes = 5` and logged `OpaqueCalleeSkipped { callee: "std::thread::scope" }` and `OpaqueCalleeSkipped { callee: "std::cell::Cell::<T>::set" }`.
   - `std::thread::scope(|s| ...)` is not modeled in `callgraph.rs`/`tasks.rs` (only legacy `rayon::scope` / `std::thread::Scope::spawn` patterns were targeted, leaving the outer `thread::scope` call opaque so closure `s.spawn(...)` tasks are not spawned concurrently), and `PN010` only emits `SharedMemAccess` for `TyKind::RawPtr` dereferences rather than `UnsafeCell`/`Cell` mutations or missing `Send`/`Sync` guard bounds.

5. **P1 — `Arc::clone()` Local Receiver Alias Splitting on `std::sync::RwLock` (`teaclave-pr269`)**
   - In `teaclave-pr269`, `let db = self.db_handler.clone(); let _db_read = db.read().unwrap(); match db.read()...` split the two lock accesses into two distinct `SyncRwLock` resource groups (`group #0: RwLock_0` and `group #1: _db_read#1`) in `lockgroup-detail`, preventing write-preferring `RwLock` deadlock detection (`deadlock_states = 0`).
   - Fix direction: Normalize `Arc::clone` / `Mutex` / `RwLock` local aliases back to the canonical `Arc` allocation in `BlockingCollector` (`src/frontend/blocking.rs`).

6. **P2 — `PartialEq::eq(&self, other)` Double-Read Miss (`lighthouse-pr1241`)**
   - `OperationPool::eq` emitted both `ParkingLotRwLockRead` acquires before releasing, `type_param_groups` grouped `self.0` and `other.0` together (`RwLock_0`), and `main::{closure#1}` emitted `ParkingLotRwLockWrite`, yet the state graph had `34` states and `0` deadlocks (`LP-pruned = 2`). Additionally, `PN004` (`DoubleLock`) skips read-read re-entry on `RwLock`.
   - Fix direction: Verify writer `LockAcquire` target resolution inside closure calls like `p2.attestations.write()` and report potential read-read `RwLock` starvation risks when any concurrent writer exists.

7. **P2 — Abstract Channel Models Mask Implementation-Level `oneshot` / `spin` Races (`tokio-rustsec-2021-0124`, `oneshot-rustsec-2026-0005`, `spin-rustsec-2019-0013`)**
   - `tokio-rustsec-2021-0124` was caught at the API level via `PN041` (`Send on closed channel`), proving `ChannelModel` tracks `close()` -> `send()` interaction faithfully.
   - However, wrong-ordering release UB inside lock implementations (`spin::RwLockWriteGuard::drop` using `Ordering::Relaxed` in `spin 0.5.0`) and raw state-machine drop races (`oneshot::Receiver::drop` in `oneshot 0.1.11`) require analyzing the synchronization crate's internal `unsafe` + atomic memory ordering transitions and mapping `Relaxed` unlock fences to weaker mutual exclusion semantics.
