# Real-World Concurrency Bug Suite (`bench/real-bugs/`)

This directory contains a categorized collection of **39 real-world Rust concurrency bugs** (**39 entry-function binary drivers**) sourced from open-source GitHub issues/PRs, the [LockBud](https://github.com/BurtonQin/lockbud) benchmark, and the [RustSec Advisory Database](https://rustsec.org/).

The suite is aligned with ConcBugDect-Rust's **soundness-first, entry-function-only scope**: prioritize **protocol-level concurrency bugs** modeled directly by Petri nets (accept false positives, eliminate false negatives, and separate formal model checking from static pattern lints via `VerificationBasis`) across executable targets with `fn main()`.

---

## 1. Taxonomy, Tiers & Strict Target-Symbol Verification

`catalog.toml` (`schema_version = 3`) splits the suite into two explicit tiers and separates primary **`expected_rules`** from secondary **`companion_rules`** (such as `PN001`/`PN003` co-reported alongside a primary `PN004`/`PN005`/`PN042`/`PN044` finding):

- **`core` (31 binary drivers across 7 categories)** — Protocol-level concurrency bugs squarely inside Petri-net scope (locks, channels, `Condvar`/`Notify`/`Semaphore`/`Barrier`, async lock-across-`.await`, blocking-in-async, `select!`/`timeout` cancel safety, and application-level atomic violations).
- **`stretch` (8 binary drivers across 3 categories)** — Low-level lock-free algorithms, memory-ordering defects, and unsound `unsafe` `Send`/`Sync` traits from RustSec. Tracked separately so out-of-scope UB gaps do not distort core protocol recall.

```text
bench/real-bugs/
├── catalog.toml                  # schema_version = 3 manifest (39 cases: 31 core, 8 stretch)
├── eval_sarif.py                 # Strict SARIF evaluator (DETECTED_CLEAN vs DETECTED_NOISY)
├── run_real_bugs.ps1             # Windows PowerShell runner (binary drivers + --expand-crates)
├── run_real_bugs.sh              # Linux / macOS bash runner (binary drivers + --expand-crates)
├── double-lock/                  # 9 core cases (6 LockBud + 3 FN-stress: FN-F6, FN-M2, FN-F2)
├── conflict-lock/                # 4 core cases (3 LockBud + 1 FN-stress: FN-M1)
├── channel-deadlock/             # 4 core cases (lock+bounded channel, PN044, FN-M3, PN041)
├── async-lock-and-blocking/      # 4 core cases (FN-F1, PN040, PN043, async RwLock)
├── condvar-notify-liveness/      # 4 core cases (Condvar+Mutex, PN005, FN-M6 Semaphore, FN-M2 Barrier)
├── cancel-safety/                # 3 core cases (FN-M5 Futurelock, select!+Barrier, FN-M4 timeout)
├── atomicity-violation/          # 3 core + 2 stretch cases
├── data-race/                    # 3 stretch cases (RustSec unsafe/lock-free)
└── async-hazard/                 # 3 stretch cases (RustSec internal oneshot / Sync impl)
```

### Strict Target-Symbol & Noise Verification (`eval_sarif.py`)

`eval_sarif.py` keeps artifact URIs separate from symbol text (matching path-like entries against URIs and identifier symbols with word boundaries across `message.text`, `locations[].message.text`, and the enclosing Rust `fn`/`impl` context at `startLine`), checks `expected_rules` vs `companion_rules`, reports `formal_findings_count` vs `static_lint_findings_count` (`VerificationBasis`), and distinguishes clean hits from noisy hits (`--strict` fails on unexpected rules):

| Status | Meaning |
| --- | --- |
| `DETECTED_CLEAN` | Primary `expected_rules` fired **at a target symbol/location** with **zero** `unexpected_rules` outside `expected_rules ∪ companion_rules`. |
| `DETECTED_NOISY` | Primary `expected_rules` fired at a target symbol/location, **but** additional unexpected rules were also emitted. |
| `DETECTED_WRONG_SITE` | Expected rule fired, but **only outside** `expected_symbols` (prevents FPs from masking FNs). |
| `DETECTED_OTHER` | Bugs reported, none matching `expected_rules`. |
| `MISSED` | Zero bugs reported (`Bug count: 0`). |
| `BUILD_OR_PN_ERR` / `NO_REPORT` / `TIMEOUT` | Build/tool failure, missing report, or exceeded timeout. |

Each case is a standalone Cargo binary package (carrying its own `[workspace]` table) plus a `bug.toml` provenance file:
- **`extracted-repro`** (29 cases): Minimal standalone reproductions faithful to the upstream GitHub PR/issue.
- **`crate-dep`** (10 cases): Compiles and links the exact vulnerable version from crates.io (or pre-fix git commit) and runs the executable binary driver with `--expand-crates <upstream_crate>` (standalone library runs without `fn main()` were removed to match ConcBugDect-Rust's entry-function-only contract).

---

## 2. Running the Benchmark Suite

```powershell
# Windows PowerShell (all 39 binary drivers -> tmp/real-bugs-results/)
.\bench\real-bugs\run_real_bugs.ps1

# Filter by tier, category, case ID, or fn_tag
.\bench\real-bugs\run_real_bugs.ps1 --tier core
.\bench\real-bugs\run_real_bugs.ps1 --tier stretch
.\bench\real-bugs\run_real_bugs.ps1 FN-F1
.\bench\real-bugs\run_real_bugs.ps1 channel-deadlock

# Re-print summary breakdown (add --strict to fail on unexpected rules)
python bench/real-bugs/eval_sarif.py summarize --results tmp/real-bugs-results/results.json --strict
```

```bash
# Linux / macOS
./bench/real-bugs/run_real_bugs.sh
./bench/real-bugs/run_real_bugs.sh --tier core
./bench/real-bugs/run_real_bugs.sh cancel-safety
```

---

## 3. Detection Matrix After Strict Audit & Entry-Only Refactor (39 Binary Drivers)

Executed with `target\release\pn.exe` on `nightly-2026-11-30` after removing standalone library/test analysis, migrating resource allocation to canonical PTA `AllocId`s, fixing 4 distorted reproductions (`tokio-issue5684`, `omicron-issue9259`, `tikv-issue18214`, `tokio-issue6450`), and tightening `catalog.toml` (`schema_version = 3`, **0** build/tool errors, **0** missing reports, **0** timeouts, **0** crashes/ICEs):

| Bucket | Runs | `DETECTED_CLEAN` | `DETECTED_NOISY` | `DETECTED_WRONG_SITE` | `DETECTED_OTHER` | `MISSED` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| **Core (driver)** | 31 | **25** (80.6%) | **2** | 0 | 0 | **4** |
| **Stretch (driver)** | 8 | **2** | 0 | 0 | **1** | **5** |

> **Honest audit highlights**:
> - **`tokio-issue5684`** now wraps genuine non-cancel-safe `AsyncReadExt::read_exact` on `tokio::io::duplex` in `tokio::time::timeout` (zero fabricated atomics) and reports `DETECTED_CLEAN` (`PN042`).
> - **`tikv-issue18214`** now reproduces the genuine `Condvar::wait` + unsynchronized `notify_one` lost wakeup and reports `DETECTED_CLEAN` (`PN005`, companion `PN001`).
> - **`tokio-issue6493`** (`Barrier::wait` inside `tokio::select!`) reports `DETECTED_CLEAN` (`PN042`, companion `PN001`).
> - **`omicron-issue9259`** (faithful RFD 609 Futurelock: pinned `hold_and_wait` holding `Mutex` outside `select!` while winning arm awaits same `Mutex`) honestly reports `MISSED` (`FN-M5`).
> - **`tokio-issue6450`** (faithful Tokio FIFO `Semaphore::new(2)` fairness deadlock) honestly reports `MISSED` (`FN-M6`, after fixing PTA `emit_boxed_value` + `SyncValueNewModel` + `Result::unwrap` permit drop tracking so 2 initial permits and `drop(p)` are modeled faithfully).
> - **`qdrant-issue11452`** and **`tokio-issue5585`** detect their primary expected rules (`PN001` / `PN044`) but are transparently flagged as `DETECTED_NOISY` due to secondary `PN005`/`PN044` rules outside their `expected_rules ∪ companion_rules`.

### 3.1 Core Suite — `double-lock/` (9/9 expected)

| Case ID | Upstream Ref | Tag | Status | Bugs | Rules | Matched Syms | `P / T / S` |
| --- | --- | --- | --- | ---: | --- | --- | --- |
| `openethereum-pr289` | [openethereum#289](https://github.com/openethereum/openethereum/pull/289) | — | `DETECTED_EXPECTED` | 2 | `PN001, PN004` | `feed_chunk` | `41 / 40 / 40` |
| `winit-pr1579` | [winit#1579](https://github.com/rust-windowing/winit/pull/1579) | — | `DETECTED_EXPECTED` | 2 | `PN001, PN004` | `set_position_inner` | `17 / 14 / 13` |
| `qdrant-issue724` | [qdrant#724](https://github.com/qdrant/qdrant/issues/724) | — | `DETECTED_EXPECTED` | 2 | `PN001, PN003` | `search, add_deleted_points_condition_to_filter, mark_deleted` | `36 / 28 / 99` |
| `grin-pr3337` | [grin#3337](https://github.com/mimblewimble/grin/pull/3337) | — | `DETECTED_EXPECTED` | 2 | `PN001, PN003` | `build_block_template, update_state` | `29 / 22 / 72` |
| `teaclave-pr269` | [teaclave-sgx-sdk#269](https://github.com/apache/teaclave-sgx-sdk/pull/269) | — | `DETECTED_EXPECTED` | 2 | `PN001, PN003` | `db_get, db_put` | `52 / 54 / 261` |
| `lighthouse-pr1241` | [lighthouse#1241](https://github.com/sigp/lighthouse/pull/1241) | — | `DETECTED_EXPECTED` | 2 | `PN001, PN003` | `eq, PartialEq for OperationPool` | `27 / 21 / 69` |
| `servo-issue44778` | [servo#44778](https://github.com/servo/servo/issues/44778) | `FN-F6` | `DETECTED_EXPECTED` | 1 | `PN001` | `register_stream, drop, Drop for StreamHandle` | `61 / 67 / 27` |
| `lazy-static-issue95` | [lazy-static.rs#95](https://github.com/rust-lang-nursery/lazy-static.rs/issues/95) | `FN-M2` | `DETECTED_EXPECTED` | 2 | `PN001, PN003` | `get_config, init_config` | `26 / 19 / 9` |
| `tikv-issue4686` | [tikv#4686](https://github.com/tikv/tikv/issues/4686) | `FN-F2` | `DETECTED_EXPECTED` | 1 | `PN001` | `flush_with_guard, drop, Drop for UnwindFlusher` | `54 / 61 / 39` |

### 3.2 Core Suite — `conflict-lock/` (4/4 expected)

| Case ID | Upstream Ref | Tag | Status | Bugs | Rules | Matched Syms | `P / T / S` |
| --- | --- | --- | --- | ---: | --- | --- | --- |
| `parity-ethereum-pr11764` | [parity-ethereum#11764](https://github.com/openethereum/parity-ethereum/pull/11764) | — | `DETECTED_EXPECTED` | 3 | `PN001, PN003` | `add_request, state_sync_completed` | `30 / 22 / 95` |
| `grin-pr3340` | [grin#3340](https://github.com/mimblewimble/grin/pull/3340) | — | `DETECTED_EXPECTED` | 3 | `PN001, PN003` | `remove_worker, update_stats` | `36 / 28 / 108` |
| `solana-pr10466` | [solana#10466](https://github.com/solana-labs/solana/pull/10466) | — | `DETECTED_EXPECTED` | 3 | `PN001, PN003` | `compare_bank, collect_rewards` | `56 / 43 / 179` |
| `qdrant-issue5512` | [qdrant#5512](https://github.com/qdrant/qdrant/issues/5512) | `FN-M1` | `DETECTED_EXPECTED` | 3 | `PN001, PN003` | `optimize_segment, delete_by_filter` | `30 / 23 / 105` |

### 3.3 Core Suite — `channel-deadlock/` (4/4 expected)

| Case ID | Upstream Ref | Tag | Mode | Status | Bugs | Rules | Matched Syms | `P / T / S` |
| --- | --- | --- | --- | --- | ---: | --- | --- | --- |
| `qdrant-issue11452` | [qdrant#11452](https://github.com/qdrant/qdrant/issues/11452) | — | `all` | `DETECTED_EXPECTED` | 11 | `PN001, PN003, PN005, PN044` | `append_and_dispatch, drain_worker` | `111 / 113 / 177` |
| `tokio-issue5585` | [tokio#5585](https://github.com/tokio-rs/tokio/issues/5585) | — | `all` | `DETECTED_EXPECTED` | 4 | `PN001, PN005, PN044` | `wait_for_shutdown` | `69 / 67 / 51` |
| `sled-issue1152` | [sled#1152](https://github.com/spacejam/sled/issues/1152) | `FN-M3` | `deadlock` | `DETECTED_EXPECTED` | 3 | `PN001, PN003` | `commit_tx, flush_worker` | `40 / 36 / 22` |
| `vector-issue15952` | [vector#15952](https://github.com/vectordotdev/vector/issues/15952) | — | `all` | `DETECTED_EXPECTED` | 1 | `PN041` | `reload_sink` | `79 / 80 / 1068` |

### 3.4 Core Suite — `async-lock-and-blocking/` (4/4 expected)

| Case ID | Upstream Ref | Tag | Mode | Status | Bugs | Rules | Matched Syms | `P / T / S` |
| --- | --- | --- | --- | --- | ---: | --- | --- | --- |
| `axum-issue438` | [axum#438](https://github.com/tokio-rs/axum/issues/438) | `FN-F1` | `async` | `DETECTED_EXPECTED` | 2 | `PN040` | `handle_request` | `61 / 66 / 24` |
| `tokio-issue5024` | [tokio#5024](https://github.com/tokio-rs/tokio/issues/5024) | — | `async` | `DETECTED_EXPECTED` | 2 | `PN040` | `update_cache` | `40 / 35 / 37` |
| `tokio-issue7892` | [tokio#7892](https://github.com/tokio-rs/tokio/issues/7892) | — | `async` | `DETECTED_EXPECTED` | 1 | `PN043` | `run_async_job` | `32 / 28 / 29` |
| `tokio-issue4246` | [tokio#4246](https://github.com/tokio-rs/tokio/issues/4246) | — | `deadlock` | `DETECTED_EXPECTED` | 4 | `PN001, PN003` | `watch_reader, watch_sender` | `78 / 75 / 498` |

### 3.5 Core Suite — `condvar-notify-liveness/` (3/4 clean, 1 honest FN)

| Case ID | Upstream Ref | Tag | Mode | Status | Bugs | Rules | Matched Syms |
| --- | --- | --- | --- | --- | ---: | --- | --- |
| `tikv-issue18214` | [tikv#18214](https://github.com/tikv/tikv/issues/18214) | — | `deadlock` | `DETECTED_CLEAN` | 2 | `PN001, PN005` | `gc_a_round, on_region_done` |
| `tokio-issue3757` | [tokio#3757](https://github.com/tokio-rs/tokio/issues/3757) | — | `deadlock` | `DETECTED_CLEAN` | 2 | `PN001, PN005` | `wait_for_change` |
| `tokio-issue6450` | [tokio#6450](https://github.com/tokio-rs/tokio/issues/6450) | `FN-M6` | `deadlock` | `MISSED` | 0 | — | — |
| `rust-issue2873-barrier` | [rust#2873](https://github.com/rust-lang/rust/issues/2873) | `FN-M2` | `deadlock` | `DETECTED_CLEAN` | 1 | `PN001` | `phase_worker_a` |

### 3.6 Core Suite — `cancel-safety/` (2/3 clean, 1 honest FN)

| Case ID | Upstream Ref | Tag | Mode | Status | Bugs | Rules | Matched Syms |
| --- | --- | --- | --- | --- | ---: | --- | --- |
| `omicron-issue9259` | [omicron#9259](https://github.com/oxidecomputer/omicron/issues/9259) | `FN-M5` | `all` | `MISSED` | 0 | — | — |
| `tokio-issue6493` | [tokio#6493](https://github.com/tokio-rs/tokio/issues/6493) | — | `all` | `DETECTED_CLEAN` | 2 | `PN001, PN042` | `select_barrier_worker` |
| `tokio-issue5684` | [tokio#5684](https://github.com/tokio-rs/tokio/issues/5684) | `FN-M4` | `async` | `DETECTED_CLEAN` | 1 | `PN042` | `read_framed_message` |

### 3.7 Core Suite — `atomicity-violation/` (1/3 clean)

| Case ID | Upstream Ref | Kind / Pinned Crate | Driver Result |
| --- | --- | --- | --- |
| `firecracker-issue2486` | [firecracker#2486](https://github.com/firecracker-microvm/firecracker/issues/2486) | `extracted-repro` | `DETECTED_CLEAN` (`PN020`, syms: `init, MetricsLogger`) |
| `crossbeam-channel-451` | [crossbeam#451](https://github.com/crossbeam-rs/crossbeam/issues/451) | `crossbeam-channel =0.4.2` | `MISSED` (third-party lock-free `SyncWaker` internals) |
| `rand-911` | [rand#911](https://github.com/rust-random/rand/issues/911) | `rand =0.7.2` | `MISSED` (OS `fork()` handler registration outside Petri net model) |

### 3.8 Stretch Suite — Low-Level Lock-Free / Memory-Model / Unsafe-Trait UB (8 binary drivers)

| Case ID | Category | Pinned Crate | Mode | Driver Result |
| --- | --- | --- | --- | --- |
| `heapless-rustsec-2026-0575` | `atomicity-violation` | `heapless =0.9.3` | `atomic` | `MISSED` |
| `spin-rustsec-2019-0013` | `atomicity-violation` | `spin =0.5.0` | `atomic` | `MISSED` |
| `crossbeam-deque-rustsec-2021-0093` | `data-race` | `crossbeam-deque` `25f569c0` | `all` | `MISSED` |
| `heapless-rustsec-2026-0580` | `data-race` | `heapless =0.9.3` | `all` | `MISSED` |
| `lock-api-rustsec-2020-0070` | `data-race` | `lock_api =0.4.1` | `datarace` | `DETECTED_CLEAN` (`PN010`, syms: `main`) |
| `tokio-rustsec-2021-0124` | `async-hazard` | `tokio =1.13.0` | `all` | `DETECTED_OTHER` (`PN041`) |
| `oneshot-rustsec-2026-0005` | `async-hazard` | `oneshot =0.1.11` | `all` | `MISSED` |
| `futures-intrusive-rustsec-2020-0072` | `async-hazard` | `futures-intrusive =0.3.1` | `all` | `DETECTED_CLEAN` (`PN010`, syms: `main`) |

---

## 4. Remaining Open Gaps & Noise Backlog (6 Core Runs Not `DETECTED_CLEAN`)

| Case(s) | Status | Root Cause |
| --- | --- | --- |
| `omicron-issue9259` (`FN-M5`) | `MISSED` | Futurelock (pinned future holding a lock across an unselected `select!` arm while the winning arm awaits the same lock) is not yet modeled. |
| `tokio-issue6450` (`FN-M6`) | `MISSED` | Counting-token `TokioSemaphore` place is unfair (unordered) and does not model Tokio's strict FIFO waiter queue. |
| `crossbeam-channel-451` | `MISSED` | Low-level lock-free `SyncWaker` atomic ordering defect inside third-party crate internals. |
| `rand-911` | `MISSED` | Involves OS `fork()` handler registration (`register_fork_handler` / `ReseedingCore`) outside the Petri net model. |
| `qdrant-issue11452` | `DETECTED_NOISY` | Detects expected `PN001` (companion `PN003`), plus secondary `PN005`/`PN044`. |
| `tokio-issue5585` | `DETECTED_NOISY` | Detects expected `PN044` (companion `PN001`), plus secondary `PN005`. |
