# Real-World Concurrency Bug Suite (`real-bugs/`)

This directory contains a categorized collection of **39 real-world Rust concurrency bugs** (**49 executable targets**) sourced from open-source GitHub issues/PRs, the [LockBud](https://github.com/BurtonQin/lockbud) benchmark, and the [RustSec Advisory Database](https://rustsec.org/).

The suite is aligned with ConcBugDect-Rust's **soundness-first scope**: prioritize **protocol-level concurrency bugs** modeled directly by Petri nets (accept false positives, eliminate false negatives) without over-reaching into whole-program raw-memory data races or weak-memory-model UB verification.

---

## 1. Taxonomy, Tiers & Target-Symbol Verification

`catalog.toml` (`schema_version = 2`) splits the suite into two explicit tiers:

- **`core` (31 cases / 33 runs across 7 categories)** — Protocol-level concurrency bugs squarely inside Petri-net scope (locks, channels, `Condvar`/`Notify`/`Semaphore`/`Barrier`, async lock-across-`.await`, blocking-in-async, `select!`/`timeout` cancel safety, and application-level `AtomicBool` load-check-store violations).
- **`stretch` (8 cases / 16 runs across 3 categories)** — Low-level lock-free algorithms, memory-ordering defects, and unsound `unsafe` `Send`/`Sync` traits from RustSec. Tracked separately so out-of-scope UB gaps do not distort core protocol recall.

```text
real-bugs/
├── catalog.toml                  # schema_version = 2 manifest (39 cases: 31 core, 8 stretch)
├── eval_sarif.py                 # Shared SARIF target-symbol evaluator & summarizer
├── run_real_bugs.ps1             # Windows PowerShell runner (--tier all|core|stretch)
├── run_real_bugs.sh              # Linux / macOS bash runner (--tier all|core|stretch)
├── double-lock/                  # 9 core cases (6 LockBud + 3 FN-stress: FN-F6, FN-M2, FN-F2)
├── conflict-lock/                # 4 core cases (3 LockBud + 1 FN-stress: FN-M1)
├── channel-deadlock/             # 4 core cases (lock+bounded channel, PN044, FN-M3, PN041)
├── async-lock-and-blocking/      # 4 core cases (FN-F1, PN040, PN043, async RwLock)
├── condvar-notify-liveness/      # 4 core cases (Condvar+Mutex, PN005, Semaphore, FN-M2 Barrier)
├── cancel-safety/                # 3 core cases (FN-M5 Futurelock, select!+Barrier, FN-M4 timeout)
├── atomicity-violation/          # 3 core + 2 stretch cases
├── data-race/                    # 3 stretch cases (RustSec unsafe/lock-free)
└── async-hazard/                 # 3 stretch cases (RustSec internal oneshot / Sync impl)
```

### Target-Symbol Verification (`eval_sarif.py`)

Previously, rule-code-only matching allowed an unrelated false positive with the same `PNxxx` rule to mask a missed bug. `eval_sarif.py` evaluates `report.sarif` (`runs[0].results[]`) and checks that at least one finding matching `expected_rules` also matches `expected_symbols` (or `upstream_expected_symbols` for `--full` upstream runs) across `message.text`, `locations[].message.text`, normalized artifact URIs, and the enclosing Rust `fn`/`impl` context resolved at `startLine`:

| Status | Meaning |
| --- | --- |
| `DETECTED_EXPECTED` | Expected rule fired **at a target symbol/location**. |
| `DETECTED_WRONG_SITE` | Expected rule fired, but **only outside** `expected_symbols` (prevents FPs from masking FNs). |
| `DETECTED_OTHER` | Bugs reported, none matching `expected_rules`. |
| `MISSED` | Zero bugs reported (`Bug count: 0`). |
| `BUILD_OR_PN_ERR` / `NO_REPORT` / `TIMEOUT` | Build/tool failure, missing report, or exceeded timeout. |

Each case is a standalone Cargo package (carrying its own `[workspace]` table) plus a `bug.toml` provenance file:
- **`extracted-repro`** (29 cases): Minimal standalone reproductions faithful to the upstream GitHub PR/issue.
- **`crate-dep`** (10 cases): Compiles and links the exact vulnerable version from crates.io (or pre-fix git commit) and evaluates both the **driver crate** (`<id>/driver`) and the **upstream crate** under `--full` (`<id>/upstream`).

---

## 2. Running the Benchmark Suite

```powershell
# Windows PowerShell (all 39 cases / 49 runs -> tmp/real-bugs-results/)
.\real-bugs\run_real_bugs.ps1

# Filter by tier, category, case ID, or fn_tag
.\real-bugs\run_real_bugs.ps1 --tier core
.\real-bugs\run_real_bugs.ps1 --tier stretch
.\real-bugs\run_real_bugs.ps1 FN-F1
.\real-bugs\run_real_bugs.ps1 channel-deadlock

# Re-print summary breakdown from existing results.json
python real-bugs/eval_sarif.py summarize --results tmp/real-bugs-results/results.json
```

```bash
# Linux / macOS
./real-bugs/run_real_bugs.sh
./real-bugs/run_real_bugs.sh --tier core
./real-bugs/run_real_bugs.sh cancel-safety
```

---

## 3. Baseline Detection Matrix (39 Bugs / 49 Runs)

Executed with `target\release\pn.exe` on `nightly-2026-11-30` (2m07s total, **0** build/tool errors, **0** missing reports, **0** timeouts, **0** crashes/ICEs):

| Bucket | Runs | `DETECTED_EXPECTED` | `DETECTED_WRONG_SITE` | `DETECTED_OTHER` | `MISSED` |
| --- | ---: | ---: | ---: | ---: | ---: |
| **Core (driver)** | 31 | **21** (67.7%) | 1 | 0 | 9 |
| **Core (upstream `--full`)** | 2 | **1** | 0 | 0 | 1 |
| **Stretch (driver)** | 8 | **3** | 0 | 0 | 5 |
| **Stretch (upstream `--full`)** | 8 | **0** | **5** | 2 | 1 |

> **Key insight from target-symbol verification**: All 5 upstream `--full` findings in `stretch` that previously passed rule-code-only checks (`heapless-rustsec-2026-0575`, `spin-rustsec-2019-0013`, `lock-api-rustsec-2020-0070`, `tokio-rustsec-2021-0124`, `oneshot-rustsec-2026-0005`) are now honestly classified as `DETECTED_WRONG_SITE` because the reported `PNxxx` rules fired outside the actual buggy symbols. Conversely, `crossbeam-channel-451` upstream genuinely matched `waker::SyncWaker::notify` (`PN020`) in `crossbeam-channel-0.4.2/src/waker.rs`.

### 3.1 Core Suite — `double-lock/` (6/9 expected, 1 wrong-site, 2 missed)

| Case ID | Upstream Ref | Tag | Status | Bugs | Rules | Matched Syms | `P / T / S` |
| --- | --- | --- | --- | ---: | --- | --- | --- |
| `openethereum-pr289` | [openethereum#289](https://github.com/openethereum/openethereum/pull/289) | — | `DETECTED_EXPECTED` | 2 | `PN001, PN004` | `feed_chunk` | `41 / 38 / 40` |
| `winit-pr1579` | [winit#1579](https://github.com/rust-windowing/winit/pull/1579) | — | `DETECTED_EXPECTED` | 2 | `PN001, PN004` | `set_position_inner` | `17 / 14 / 13` |
| `qdrant-issue724` | [qdrant#724](https://github.com/qdrant/qdrant/issues/724) | — | `DETECTED_EXPECTED` | 2 | `PN001, PN003` | `search, add_deleted_points_condition_to_filter, mark_deleted` | `36 / 28 / 99` |
| `grin-pr3337` | [grin#3337](https://github.com/mimblewimble/grin/pull/3337) | — | `DETECTED_EXPECTED` | 2 | `PN001, PN003` | `build_block_template, update_state` | `29 / 22 / 72` |
| `teaclave-pr269` | [teaclave-sgx-sdk#269](https://github.com/apache/teaclave-sgx-sdk/pull/269) | — | `DETECTED_EXPECTED` | 2 | `PN001, PN003` | `db_get, db_put` | `30 / 23 / 78` |
| `lighthouse-pr1241` | [lighthouse#1241](https://github.com/sigp/lighthouse/pull/1241) | — | `DETECTED_EXPECTED` | 2 | `PN001, PN003` | `eq, PartialEq for OperationPool` | `27 / 21 / 69` |
| `servo-issue44778` | [servo#44778](https://github.com/servo/servo/issues/44778) | `FN-F6` | `MISSED` | 0 | — | — | `32 / 27 / 25` |
| `lazy-static-issue95` | [lazy-static.rs#95](https://github.com/rust-lang-nursery/lazy-static.rs/issues/95) | `FN-M2` | `MISSED` | 0 | — | — | `21 / 15 / 10` |
| `tikv-issue4686` | [tikv#4686](https://github.com/tikv/tikv/issues/4686) | `FN-F2` | `DETECTED_WRONG_SITE` | 1 | `PN001` | — | `33 / 30 / 16` |

### 3.2 Core Suite — `conflict-lock/` (3/4 expected, 1 missed)

| Case ID | Upstream Ref | Tag | Status | Bugs | Rules | Matched Syms | `P / T / S` |
| --- | --- | --- | --- | ---: | --- | --- | --- |
| `parity-ethereum-pr11764` | [parity-ethereum#11764](https://github.com/openethereum/parity-ethereum/pull/11764) | — | `DETECTED_EXPECTED` | 3 | `PN001, PN003` | `add_request, state_sync_completed` | `30 / 22 / 95` |
| `grin-pr3340` | [grin#3340](https://github.com/mimblewimble/grin/pull/3340) | — | `DETECTED_EXPECTED` | 3 | `PN001, PN003` | `remove_worker, update_stats` | `36 / 28 / 108` |
| `solana-pr10466` | [solana#10466](https://github.com/solana-labs/solana/pull/10466) | — | `DETECTED_EXPECTED` | 3 | `PN001, PN003` | `compare_bank, collect_rewards` | `56 / 43 / 179` |
| `qdrant-issue5512` | [qdrant#5512](https://github.com/qdrant/qdrant/issues/5512) | `FN-M1` | `MISSED` | 0 | — | — | `31 / 23 / 109` |

### 3.3 Core Suite — `channel-deadlock/` (3/4 expected, 1 missed)

| Case ID | Upstream Ref | Tag | Mode | Status | Bugs | Rules | Matched Syms | `P / T / S` |
| --- | --- | --- | --- | --- | ---: | --- | --- | --- |
| `qdrant-issue11452` | [qdrant#11452](https://github.com/qdrant/qdrant/issues/11452) | — | `all` | `DETECTED_EXPECTED` | 11 | `PN001, PN003, PN005, PN044` | `append_and_dispatch, drain_worker` | `109 / 107 / 168` |
| `tokio-issue5585` | [tokio#5585](https://github.com/tokio-rs/tokio/issues/5585) | — | `all` | `DETECTED_EXPECTED` | 4 | `PN001, PN005, PN044` | `wait_for_shutdown` | `68 / 64 / 49` |
| `sled-issue1152` | [sled#1152](https://github.com/spacejam/sled/issues/1152) | `FN-M3` | `deadlock` | `MISSED` | 0 | — | — | `40 / 34 / 195` |
| `vector-issue15952` | [vector#15952](https://github.com/vectordotdev/vector/issues/15952) | — | `all` | `DETECTED_EXPECTED` | 1 | `PN041` | `reload_sink` | `77 / 74 / 730` |

### 3.4 Core Suite — `async-lock-and-blocking/` (3/4 expected, 1 missed)

| Case ID | Upstream Ref | Tag | Mode | Status | Bugs | Rules | Matched Syms | `P / T / S` |
| --- | --- | --- | --- | --- | ---: | --- | --- | --- |
| `axum-issue438` | [axum#438](https://github.com/tokio-rs/axum/issues/438) | `FN-F1` | `async` | `MISSED` | 0 | — | — | `54 / 58 / 12` |
| `tokio-issue5024` | [tokio#5024](https://github.com/tokio-rs/tokio/issues/5024) | — | `async` | `DETECTED_EXPECTED` | 2 | `PN040` | `update_cache` | `40 / 35 / 37` |
| `tokio-issue7892` | [tokio#7892](https://github.com/tokio-rs/tokio/issues/7892) | — | `async` | `DETECTED_EXPECTED` | 1 | `PN043` | `run_async_job` | `32 / 28 / 29` |
| `tokio-issue4246` | [tokio#4246](https://github.com/tokio-rs/tokio/issues/4246) | — | `deadlock` | `DETECTED_EXPECTED` | 4 | `PN001, PN003` | `watch_reader, watch_sender` | `78 / 75 / 498` |

### 3.5 Core Suite — `condvar-notify-liveness/` (3/4 expected, 1 missed)

| Case ID | Upstream Ref | Tag | Mode | Status | Bugs | Rules | Matched Syms | `P / T / S` |
| --- | --- | --- | --- | --- | ---: | --- | --- | --- |
| `tikv-issue18214` | [tikv#18214](https://github.com/tikv/tikv/issues/18214) | — | `deadlock` | `DETECTED_EXPECTED` | 1 | `PN001` | `gc_a_round, on_region_done` | `46 / 39 / 11` |
| `tokio-issue3757` | [tokio#3757](https://github.com/tokio-rs/tokio/issues/3757) | — | `deadlock` | `DETECTED_EXPECTED` | 2 | `PN001, PN005` | `wait_for_change` | `55 / 47 / 181` |
| `tokio-issue6450` | [tokio#6450](https://github.com/tokio-rs/tokio/issues/6450) | — | `deadlock` | `DETECTED_EXPECTED` | 5 | `PN001, PN003` | `worker_a, worker_b` | `73 / 71 / 158` |
| `rust-issue2873-barrier` | [rust#2873](https://github.com/rust-lang/rust/issues/2873) | `FN-M2` | `deadlock` | `MISSED` | 0 | — | — | `25 / 18 / 66` |

### 3.6 Core Suite — `cancel-safety/` (2/3 expected, 1 missed)

| Case ID | Upstream Ref | Tag | Mode | Status | Bugs | Rules | Matched Syms | `P / T / S` |
| --- | --- | --- | --- | --- | ---: | --- | --- | --- |
| `omicron-issue9259` | [omicron#9259](https://github.com/oxidecomputer/omicron/issues/9259) | `FN-M5` | `all` | `DETECTED_EXPECTED` | 6 | `PN001, PN005, PN042, PN044` | `commit_step` | `142 / 141 / 1958` |
| `tokio-issue6493` | [tokio#6493](https://github.com/tokio-rs/tokio/issues/6493) | — | `all` | `DETECTED_EXPECTED` | 2 | `PN042` | `select_with_barrier` | `114 / 111 / 1233` |
| `tokio-issue5684` | [tokio#5684](https://github.com/tokio-rs/tokio/issues/5684) | `FN-M4` | `async` | `MISSED` | 0 | — | — | `87 / 79 / 671` |

### 3.7 Core Suite — `atomicity-violation/` (1/3 driver, 1/2 upstream expected)

| Case ID | Upstream Ref | Kind / Pinned Crate | Driver Result (`P/T/S`) | Upstream `--full` Result (`P/T/S`) |
| --- | --- | --- | --- | --- |
| `firecracker-issue2486` | [firecracker#2486](https://github.com/firecracker-microvm/firecracker/issues/2486) | `extracted-repro` | `DETECTED_EXPECTED` (`2`: `PN020`, syms: `init, MetricsLogger`, `30/25/106`) | — |
| `crossbeam-channel-451` | [crossbeam#451](https://github.com/crossbeam-rs/crossbeam/issues/451) | `crossbeam-channel =0.4.2` | `MISSED` (`0`, `18/16/39`) | `DETECTED_EXPECTED` (`14`: `PN020`, syms: `SyncWaker, waker.rs`, `14452/14130/502697`) |
| `rand-911` | [rand#911](https://github.com/rust-random/rand/issues/911) | `rand =0.7.2` | `MISSED` (`0`, `11/8/17`) | `MISSED` (`0`, `246/272/17725`) |

### 3.8 Stretch Suite — Low-Level Lock-Free / Memory-Model / Unsafe-Trait UB (8 cases)

| Case ID | Category | Pinned Crate | Mode | Driver Result (`P/T/S`) | Upstream `--full` Result (`P/T/S`) |
| --- | --- | --- | --- | --- | --- |
| `heapless-rustsec-2026-0575` | `atomicity-violation` | `heapless =0.9.3` | `atomic` | `MISSED` (`0`, `14/10/19`) | `DETECTED_WRONG_SITE` (`9`: `PN020`, `1538/1141/3355`) |
| `spin-rustsec-2019-0013` | `atomicity-violation` | `spin =0.5.0` | `atomic` | `MISSED` (`0`, `26/20/51`) | `DETECTED_WRONG_SITE` (`22`: `PN020`, `1213/1076/8487`) |
| `crossbeam-deque-rustsec-2021-0093` | `data-race` | `crossbeam-deque` `25f569c0` | `all` | `MISSED` (`0`, `16/12/27`) | `MISSED` (`0`, `1/0/1` — workspace lib) |
| `heapless-rustsec-2026-0580` | `data-race` | `heapless =0.9.3` | `all` | `MISSED` (`0`, `20/14/39`) | `DETECTED_OTHER` (`8`: `PN001`, `1276/936/3087`) |
| `lock-api-rustsec-2020-0070` | `data-race` | `lock_api =0.4.1` | `datarace` | `DETECTED_EXPECTED` (`4`: `PN010`, `30/21/24`) | `DETECTED_WRONG_SITE` (`18`: `PN010`, `3073/2889/75263`) |
| `tokio-rustsec-2021-0124` | `async-hazard` | `tokio =1.13.0` | `all` | `DETECTED_EXPECTED` (`1`: `PN041`, `34/27/24`) | `DETECTED_WRONG_SITE` (`334`: `PN001,PN004,PN020,PN030`, `15997/15858/254631`, trunc) |
| `oneshot-rustsec-2026-0005` | `async-hazard` | `oneshot =0.1.11` | `all` | `MISSED` (`0`, `55/52/53`) | `DETECTED_WRONG_SITE` (`21`: `PN001,PN020`, `471/477/47043`) |
| `futures-intrusive-rustsec-2020-0072` | `async-hazard` | `futures-intrusive =0.3.1` | `all` | `DETECTED_EXPECTED` (`1`: `PN010`, `21/16/28`) | `DETECTED_OTHER` (`1`: `PN001`, `584/465/2970`) |

---

## 4. Prioritized FN-Elimination Backlog (11 Missed / Wrong-Site Core Runs)

Every single non-`DETECTED_EXPECTED` run in `core` maps directly to a concrete soundness gap in [`docs/false-positives-and-negatives.md`](../docs/false-positives-and-negatives.md):

| Priority | Case(s) | FN ID | Status | Root Cause & Recommended Fix |
| --- | --- | --- | --- | --- |
| **P0** | `axum-issue438` | `FN-F1` | `MISSED` | `std::sync::Mutex::lock().unwrap()` saves the guard into a projected coroutine field skipped by `destination.projection.is_empty()` in `src/frontend/blocking.rs`. Track `Result::unwrap`/`expect` projections into coroutine state. |
| **P0** | `servo-issue44778` | `FN-F6` | `MISSED` | Composite struct `Drop` stops at the 1st field's destructor (`_meta`), missing `_handle`'s re-entrant `registry.lock()`. Emit chained `Drop` glue for **all** fields with custom destructors. |
| **P0** | `tikv-issue4686` | `FN-F2` | `DETECTED_WRONG_SITE` | `PN001` fired only at panic-unwind termination (`main::{closure#0}` line 38); `UnwindFlusher::drop` was skipped (`CleanupPathSimplified`). Wire opt-in/default unwind cleanup edges into `cir` and `pn-model`. |
| **P1** | `qdrant-issue5512` | `FN-M1` | `MISSED` | Lock plugin uses first-match `.next()` over may-alias targets, picking `seg_a` and dropping the conflict on `seg_b`. Emit nondeterministic choice transitions across all may-alias lock/channel/condvar candidates. |
| **P1** | `sled-issue1152` | `FN-M3` | `MISSED` | `sync_channel(0)` capacity is clamped to `1` in `crates/pn-model/src/channels.rs`, allowing both rendezvous sends to succeed without blocking. Model true rendezvous (capacity 0) handshake transitions. |
| **P1** | `lazy-static-issue95` | `FN-M2` | `MISSED` | `OnceCall` models initialization atomically and omits the closure body, hiding recursive `call_once` deadlock. Lower `Once` with an in-progress guard state and inline/call the init closure body. |
| **P1** | `rust-issue2873-barrier` | `FN-M2` | `MISSED` | Single-phase `Barrier` `Read` never resets after phase 1, so `phase_worker_b` exiting before phase 2 is never caught. Add generation/phase reset modeling to `Barrier`. |
| **P1** | `tokio-issue5684` | `FN-M4` | `MISSED` | `AsyncTimeout::inner_func` is excluded from `cancellable_funcs`, skipping `PN042` inside `tokio::time::timeout`. Include timeout inner futures in cancellation analysis. |
| **P2** | `crossbeam-channel-451` (driver), `rand-911` (driver & upstream) | Cross-crate | `MISSED` | Third-party dependencies remain opaque under default `--expand-scope workspace` (`OpaqueCalleeSkipped`). Note `crossbeam-channel-451` upstream already hits `SyncWaker::notify`; `rand-911` involves `FORK_HANDLER_REGISTERED` inside `register_fork_handler` / `ReseedingCore` under lazy initialization. |
