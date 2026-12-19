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

Previously, rule-code-only matching allowed an unrelated false positive with the same `PNxxx` rule to mask a missed bug, and mixing artifact URIs into the same haystack allowed `"main"` to trivially match `"src/main.rs"`. `eval_sarif.py` now keeps artifact URIs separate from symbol text, matching path-like entries (`/` or `.rs`) against URIs and identifier symbols with word boundaries (`(?<![A-Za-z0-9_])...(?![A-Za-z0-9_])`) across `message.text`, `locations[].message.text`, and the enclosing Rust `fn`/`impl` context resolved at `startLine`. It also records `unexpected_rules` (rules emitted outside `expected_rules`):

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

## 3. Detection Matrix After Audit & Tightened Evaluation (39 Bugs / 49 Runs)

Executed with `target\release\pn.exe` on `nightly-2026-11-30` after the soundness/precision remediation and tightened `eval_sarif.py` matching (3m10s total, **0** build/tool errors, **0** missing reports, **0** timeouts, **0** crashes/ICEs):

| Bucket | Runs | `DETECTED_EXPECTED` | `DETECTED_WRONG_SITE` | `DETECTED_OTHER` | `MISSED` |
| --- | ---: | ---: | ---: | ---: | ---: |
| **Core (driver)** | 31 | **28** (90.3%) | 0 | 0 | 3 |
| **Core (upstream `--full`)** | 2 | **0** | **1** | 0 | 1 |
| **Stretch (driver)** | 8 | **2** | 0 | **1** | 5 |
| **Stretch (upstream `--full`)** | 8 | **1** | **5** | 0 | 2 |

All **8 targeted Petri-net FN cases** (`FN-F1`, `FN-F6`, `FN-F2`, `FN-M1`, `FN-M3`, `FN-M2a`, `FN-M2b`, `FN-M4`) plus `FN-M5` (`omicron-issue9259`) remain `DETECTED_EXPECTED`. Removing fabricated `AtomicUsize` writes from `tokio-issue6493`, removing `"PN041"` from `tokio-rustsec-2021-0124`, and tightening `eval_sarif.py` to word-boundary symbol matching exposed honest remaining gaps:

| Tag | PR | Case ID | Fix Summary |
| --- | --- | --- | --- |
| `FN-F1` | [#8](https://github.com/kevindadi/ConcBugDect-Rust/pull/8) | `axum-issue438` | Deferred projected `Result::unwrap` lock-guard resolution across `.await` |
| `FN-F6` | [#9](https://github.com/kevindadi/ConcBugDect-Rust/pull/9) | `servo-issue44778` | Multi-field composite `DropGlueCall` lowering + scoped PTA nested aggregate field expansion |
| `FN-F2` | [#10](https://github.com/kevindadi/ConcBugDect-Rust/pull/10) | `tikv-issue4686` | Panic-to-cleanup unwind edges, cleanup bool drop flags, and clean `unwind_end` exits |
| `FN-M1` | [#11](https://github.com/kevindadi/ConcBugDect-Rust/pull/11) | `qdrant-issue5512` | Multi-def lock receiver retention and multi-target may-alias nondeterministic choice |
| `FN-M3` | [#12](https://github.com/kevindadi/ConcBugDect-Rust/pull/12) | `sled-issue1152` | True zero-capacity rendezvous handshake for `sync_channel(0)` / `bounded(0)` |
| `FN-M2a` | [#13](https://github.com/kevindadi/ConcBugDect-Rust/pull/13) | `lazy-static-issue95` | `peel_refs` `Once` tagging + `Once::call_once` init closure lowering with in-progress state |
| `FN-M2b` | [#14](https://github.com/kevindadi/ConcBugDect-Rust/pull/14) | `rust-issue2873-barrier` | Reusable multi-phase `Barrier` reset semantics (`arrived` / `released` + trip transition) |
| `FN-M4` | [#15](https://github.com/kevindadi/ConcBugDect-Rust/pull/15) | `tokio-issue5684` | `AsyncTimeout` mid-flight cancellation racing `inner_func` vs timer (`PN042`) |

> **Key insights from tightened evaluation**:
> - `tokio-issue6493` honestly moved to `MISSED` once fabricated `flag.store(...)` writes were removed: `Barrier::wait()` cancellation-safety inside `tokio::select!` is not yet modeled as an `UncommittedEffect`.
> - `tokio-rustsec-2021-0124` (driver) moved to `DETECTED_OTHER` (`unexpected_rules: PN041`) once `"PN041"` was removed from `expected_rules`.
> - `crossbeam-channel-451` (upstream) moved to `DETECTED_WRONG_SITE` (`PN020` did not match `SyncWaker`/`waker.rs` under word-boundary matching), while `heapless-rustsec-2026-0575` (upstream) genuinely matched `peek` (`PN020`).
> - `16` runs emitted findings outside `expected_rules` (mostly secondary `PN003` / `PN005` / `PN044` alongside expected `PN001` / `PN042`), now surfaced explicitly by `eval_sarif.py summarize`.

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

### 3.5 Core Suite — `condvar-notify-liveness/` (4/4 expected)

| Case ID | Upstream Ref | Tag | Mode | Status | Bugs | Rules | Matched Syms | `P / T / S` |
| --- | --- | --- | --- | --- | ---: | --- | --- | --- |
| `tikv-issue18214` | [tikv#18214](https://github.com/tikv/tikv/issues/18214) | — | `deadlock` | `DETECTED_EXPECTED` | 1 | `PN001` | `gc_a_round, on_region_done` | `38 / 28 / 11` |
| `tokio-issue3757` | [tokio#3757](https://github.com/tokio-rs/tokio/issues/3757) | — | `deadlock` | `DETECTED_EXPECTED` | 2 | `PN001, PN005` | `wait_for_change` | `55 / 47 / 181` |
| `tokio-issue6450` | [tokio#6450](https://github.com/tokio-rs/tokio/issues/6450) | — | `deadlock` | `DETECTED_EXPECTED` | 5 | `PN001, PN003` | `worker_a, worker_b` | `73 / 71 / 158` |
| `rust-issue2873-barrier` | [rust#2873](https://github.com/rust-lang/rust/issues/2873) | `FN-M2` | `deadlock` | `DETECTED_EXPECTED` | 3 | `PN001, PN005` | `phase_worker_a` | `36 / 29 / 85` |

### 3.6 Core Suite — `cancel-safety/` (2/3 expected)

| Case ID | Upstream Ref | Tag | Mode | Status | Bugs | Rules | Matched Syms | `P / T / S` |
| --- | --- | --- | --- | --- | ---: | --- | --- | --- |
| `omicron-issue9259` | [omicron#9259](https://github.com/oxidecomputer/omicron/issues/9259) | `FN-M5` | `all` | `DETECTED_EXPECTED` | 6 | `PN001, PN005, PN042, PN044` | `commit_step` | `154 / 155 / 1958` |
| `tokio-issue6493` | [tokio#6493](https://github.com/tokio-rs/tokio/issues/6493) | — | `all` | `MISSED` | 0 | — | — | `98 / 105 / 639` |
| `tokio-issue5684` | [tokio#5684](https://github.com/tokio-rs/tokio/issues/5684) | `FN-M4` | `async` | `DETECTED_EXPECTED` | 3 | `PN042` | `read_framed_message, handle_session` | `99 / 91 / 2336` |

### 3.7 Core Suite — `atomicity-violation/` (1/3 driver, 0/2 upstream expected)

| Case ID | Upstream Ref | Kind / Pinned Crate | Driver Result (`P/T/S`) | Upstream `--full` Result (`P/T/S`) |
| --- | --- | --- | --- | --- |
| `firecracker-issue2486` | [firecracker#2486](https://github.com/firecracker-microvm/firecracker/issues/2486) | `extracted-repro` | `DETECTED_EXPECTED` (`2`: `PN020`, syms: `init, MetricsLogger`, `29/25/106`) | — |
| `crossbeam-channel-451` | [crossbeam#451](https://github.com/crossbeam-rs/crossbeam/issues/451) | `crossbeam-channel =0.4.2` | `MISSED` (`0`, `23/21/52`) | `DETECTED_WRONG_SITE` (`8`: `PN020`, `14845/15304/534912`) |
| `rand-911` | [rand#911](https://github.com/rust-random/rand/issues/911) | `rand =0.7.2` | `MISSED` (`0`, `11/8/17`) | `MISSED` (`0`, `0/0/0`) |

### 3.8 Stretch Suite — Low-Level Lock-Free / Memory-Model / Unsafe-Trait UB (8 cases)

| Case ID | Category | Pinned Crate | Mode | Driver Result (`P/T/S`) | Upstream `--full` Result (`P/T/S`) |
| --- | --- | --- | --- | --- | --- |
| `heapless-rustsec-2026-0575` | `atomicity-violation` | `heapless =0.9.3` | `atomic` | `MISSED` (`0`, `14/10/19`) | `DETECTED_EXPECTED` (`14`: `PN020`, syms: `peek`, `1216/962/2953`) |
| `spin-rustsec-2019-0013` | `atomicity-violation` | `spin =0.5.0` | `atomic` | `MISSED` (`0`, `26/20/51`) | `DETECTED_WRONG_SITE` (`22`: `PN020`, `1319/1389/12403`) |
| `crossbeam-deque-rustsec-2021-0093` | `data-race` | `crossbeam-deque` `25f569c0` | `all` | `MISSED` (`0`, `16/12/27`) | `MISSED` (`0`, `1/0/1` — workspace lib) |
| `heapless-rustsec-2026-0580` | `data-race` | `heapless =0.9.3` | `all` | `MISSED` (`0`, `20/14/39`) | `DETECTED_WRONG_SITE` (`95`: `PN001,PN010`, `2774/2730/225746`) |
| `lock-api-rustsec-2020-0070` | `data-race` | `lock_api =0.4.1` | `datarace` | `DETECTED_EXPECTED` (`4`: `PN010`, syms: `main`, `28/21/24`) | `DETECTED_WRONG_SITE` (`18`: `PN010`, `3298/3494/63127`) |
| `tokio-rustsec-2021-0124` | `async-hazard` | `tokio =1.13.0` | `all` | `DETECTED_OTHER` (`1`: `PN041`, `35/29/42`) | `DETECTED_WRONG_SITE` (`76`: `PN001,PN003,PN004,PN005,PN020,PN030`, `17965/20043/302426`) |
| `oneshot-rustsec-2026-0005` | `async-hazard` | `oneshot =0.1.11` | `all` | `MISSED` (`0`, `85/88/74`) | `DETECTED_WRONG_SITE` (`15`: `PN001,PN020`, `512/579/62064`) |
| `futures-intrusive-rustsec-2020-0072` | `async-hazard` | `futures-intrusive =0.3.1` | `all` | `DETECTED_EXPECTED` (`1`: `PN010`, syms: `main`, `21/16/28`) | `MISSED` (`0`, `278/237/807`) |

---

## 4. Remaining Open Gaps (5 Non-`DETECTED_EXPECTED` Core Runs)

All 8 previously listed `FN-F1`, `FN-F2`, `FN-F6`, `FN-M1`, `FN-M2a`, `FN-M2b`, `FN-M3`, and `FN-M4` items are **fixed** and report `DETECTED_EXPECTED` above. The 5 remaining core runs not reporting `DETECTED_EXPECTED` reflect genuine current limitations:

| Case(s) | Role | Status | Root Cause |
| --- | --- | --- | --- |
| `tokio-issue6493` | driver | `MISSED` | `tokio::sync::Barrier::wait()` cancellation-safety inside `tokio::select!` is not modeled as an `UncommittedEffect` (previously only matched due to fabricated `AtomicUsize` writes). |
| `crossbeam-channel-451` | driver / upstream | `MISSED` / `DETECTED_WRONG_SITE` | Third-party crates stay opaque in driver mode (`--expand-scope workspace`). Under `--full` upstream analysis, `PN020` fires outside `SyncWaker`/`waker.rs`. |
| `rand-911` | driver / upstream | `MISSED` / `MISSED` | Involves OS `fork()` handler registration (`register_fork_handler` / `ReseedingCore`) and lazy initialization outside the Petri net model (`0/0/0` in upstream `--full`). |
