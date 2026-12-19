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

Current evaluation executed with `pn.exe` (release build with Batch 1 fixes + Two-Stage Library Audit + Polymorphic Generic MIR Supplement + `--tests`/`--examples` harness support) on `nightly-2026-11-30`:
- **Driver runs (20 total)**: **13** `DETECTED_EXPECTED`, **0** `DETECTED_OTHER`, **7** `MISSED` (0 timeouts, 0 crashes).
- **Upstream `--full` library runs (10 total)**: **6** `DETECTED_EXPECTED`, **2** `DETECTED_OTHER`, **2** `MISSED` (0 timeouts, 0 crashes, 0 ICEs; 59s total for all 30 runs). Polymorphic `tcx.mir_keys(())` supplementation unlocked standalone generic libraries (`crossbeam-channel`, `heapless`, `spin`, `lock_api`, `oneshot`, `rand`). Note that rule-code matching (`DETECTED_EXPECTED`) on upstream polymorphic runs may include syntactic `PN020` / `WeakMP` candidates alongside real findings (see [`docs/false-positives-and-negatives.md`](../docs/false-positives-and-negatives.md)). `crossbeam-deque` remains at `1/0/1` because it belongs to a Cargo workspace and is excluded under default `LibAuditMode::Auto`.

### 3.1 `double-lock/` (6 LockBud cases — 6/6 detected)

| Case ID | Upstream Ref | Kind | Mode | Status | Bugs | Rules | Net / States (`P / T / S`) |
| --- | --- | --- | --- | --- | ---: | --- | --- |
| `openethereum-pr289` | [openethereum#289](https://github.com/openethereum/openethereum/pull/289) | `extracted-repro` | `deadlock` | `DETECTED_EXPECTED` | 2 | `PN001, PN004` | `41 / 38 / 40` |
| `winit-pr1579` | [winit#1579](https://github.com/rust-windowing/winit/pull/1579) | `extracted-repro` | `deadlock` | `DETECTED_EXPECTED` | 2 | `PN001, PN004` | `17 / 14 / 13` |
| `qdrant-issue724` | [qdrant#724](https://github.com/qdrant/qdrant/issues/724) | `extracted-repro` | `deadlock` | `DETECTED_EXPECTED` | 2 | `PN001, PN003` | `36 / 28 / 99` |
| `grin-pr3337` | [grin#3337](https://github.com/mimblewimble/grin/pull/3337) | `extracted-repro` | `deadlock` | `DETECTED_EXPECTED` | 2 | `PN001, PN003` | `29 / 22 / 72` |
| `teaclave-pr269` | [teaclave-sgx-sdk#269](https://github.com/apache/teaclave-sgx-sdk/pull/269) | `extracted-repro` | `deadlock` | `DETECTED_EXPECTED` | 2 | `PN001, PN003` | `30 / 23 / 78` |
| `lighthouse-pr1241` | [lighthouse#1241](https://github.com/sigp/lighthouse/pull/1241) | `extracted-repro` | `deadlock` | `DETECTED_EXPECTED` | 2 | `PN001, PN003` | `27 / 21 / 69` |

### 3.2 `conflict-lock/` (3 LockBud cases — 3/3 detected)

| Case ID | Upstream Ref | Kind | Mode | Status | Bugs | Rules | Net / States (`P / T / S`) |
| --- | --- | --- | --- | --- | ---: | --- | --- |
| `parity-ethereum-pr11764` | [parity-ethereum#11764](https://github.com/openethereum/parity-ethereum/pull/11764) | `extracted-repro` | `deadlock` | `DETECTED_EXPECTED` | 3 | `PN001, PN003` | `30 / 22 / 95` |
| `grin-pr3340` | [grin#3340](https://github.com/mimblewimble/grin/pull/3340) | `extracted-repro` | `deadlock` | `DETECTED_EXPECTED` | 3 | `PN001, PN003` | `36 / 28 / 108` |
| `solana-pr10466` | [solana#10466](https://github.com/solana-labs/solana/pull/10466) | `extracted-repro` | `deadlock` | `DETECTED_EXPECTED` | 3 | `PN001, PN003` | `56 / 43 / 179` |

### 3.3 `atomicity-violation/` (5 LockBud + RustSec cases — 1/5 detected)

| Case ID | Upstream / Advisory | Pinned Crate | Mode | Driver Result (`P/T/S`) | Upstream `--full` Result (`P/T/S`) |
| --- | --- | --- | --- | --- | --- |
| `crossbeam-channel-451` | [crossbeam#451](https://github.com/crossbeam-rs/crossbeam/issues/451) | `crossbeam-channel =0.4.2` | `atomic` | `MISSED` (`0`, `18/16/39`) | `DETECTED_EXPECTED` (`14`: `PN020`, `14452/14130/502697`) |
| `rand-911` | [rand#911](https://github.com/rust-random/rand/issues/911) | `rand =0.7.2` | `atomic` | `MISSED` (`0`, `11/8/17`) | `MISSED` (`0`, `246/272/17725`) |
| `heapless-rustsec-2026-0575` | [RUSTSEC-2026-0575](https://rustsec.org/advisories/RUSTSEC-2026-0575.html) | `heapless =0.9.3` | `atomic` | `MISSED` (`0`, `14/10/19`) | `DETECTED_EXPECTED` (`9`: `PN020`, `1538/1141/3355`) |
| `spin-rustsec-2019-0013` | [RUSTSEC-2019-0013](https://rustsec.org/advisories/RUSTSEC-2019-0013.html) | `spin =0.5.0` | `atomic` | `MISSED` (`0`, `26/20/51`) | `DETECTED_EXPECTED` (`22`: `PN020`, `1213/1076/8487`) |
| `firecracker-issue2486` | [firecracker#2486](https://github.com/firecracker-microvm/firecracker/issues/2486) | `extracted-repro` | `atomic` | `DETECTED_EXPECTED` (`2`: `PN020`, `30/25/106`) | — |

### 3.4 `data-race/` (3 RustSec cases — 1/3 expected, 0 `DETECTED_OTHER`)

| Case ID | Advisory | Pinned Crate | Mode | Driver Result (`P/T/S`) | Upstream `--full` Result (`P/T/S`) |
| --- | --- | --- | --- | --- | --- |
| `crossbeam-deque-rustsec-2021-0093` | [RUSTSEC-2021-0093](https://rustsec.org/advisories/RUSTSEC-2021-0093.html) | `crossbeam-deque` `25f569c0` | `all` | `MISSED` (`0`, `16/12/27`) | `MISSED` (`0`, `1/0/1`) |
| `heapless-rustsec-2026-0580` | [RUSTSEC-2026-0580](https://rustsec.org/advisories/RUSTSEC-2026-0580.html) | `heapless =0.9.3` | `all` | `MISSED` (`0`, `20/14/39`) | `DETECTED_OTHER` (`8`: `PN001`, `1276/936/3087`) |
| `lock-api-rustsec-2020-0070` | [RUSTSEC-2020-0070](https://rustsec.org/advisories/RUSTSEC-2020-0070.html) | `lock_api =0.4.1` | `datarace` | `DETECTED_EXPECTED` (`4`: `PN010`, `30/21/24`) | `DETECTED_EXPECTED` (`18`: `PN010`, `3073/2889/75263`) |

### 3.5 `async-hazard/` (3 RustSec cases — 2/3 expected)

| Case ID | Advisory | Pinned Crate | Mode | Driver Result (`P/T/S`) | Upstream `--full` Result (`P/T/S`) |
| --- | --- | --- | --- | --- | --- |
| `tokio-rustsec-2021-0124` | [RUSTSEC-2021-0124](https://rustsec.org/advisories/RUSTSEC-2021-0124.html) | `tokio =1.13.0` | `all` | `DETECTED_EXPECTED` (`1`: `PN041`, `34/27/24`) | `DETECTED_EXPECTED` (`334`: `PN001,PN004,PN020,PN030`, `15997/15858/254631`) |
| `oneshot-rustsec-2026-0005` | [RUSTSEC-2026-0005](https://rustsec.org/advisories/RUSTSEC-2026-0005.html) | `oneshot =0.1.11` | `all` | `MISSED` (`0`, `55/52/53`) | `DETECTED_EXPECTED` (`21`: `PN001,PN020`, `471/477/47043`) |
| `futures-intrusive-rustsec-2020-0072` | [RUSTSEC-2020-0072](https://rustsec.org/advisories/RUSTSEC-2020-0072.html) | `futures-intrusive =0.3.1` | `all` | `DETECTED_EXPECTED` (`1`: `PN010`, `21/16/28`) | `DETECTED_OTHER` (`1`: `PN001`, `584/465/2970`) |

---

## 4. Empirical Tool Gaps: Resolved in Batch 1 & Remaining Backlog

### 4.1 Gaps Resolved in Batch 1 (8/20 -> 13/20 Driver Detections)

- **Trait Impl Resolution, `std::thread::scope`, `Arc::clone` Receivers & Aggregate Return PTA (`double-lock`: 4/6 -> 6/6)**:
  - `mir_to_cir.rs` now resolves concrete trait implementations via `Instance::try_resolve` (`lighthouse-pr1241`), excludes wrapper functions like `std::thread::scope` from `func_id_by_def` masking so `Scope::spawn` closures execute concurrently (`lock-api-rustsec-2020-0070`), and `blocking.rs` + `pta/analysis.rs` propagate `Arc::clone` aliases and aggregate return fields (`teaclave-pr269`).
- **Branching `InlineGraph` & Reentrant `OpaqueWrapper` Summaries (`firecracker-issue2486` FN & `heapless-rustsec-2026-0580` FP)**:
  - `FuncSummaryTable` now supports acyclic branching helpers (`FuncSummary::InlineGraph`) and wrappers containing opaque external callees (`FuncSummary::OpaqueWrapper`, preserving `OpaqueCalleeSkipped` warnings), allowing concurrent invocations without contending on a shared `FuncStart(cap=1)` place (`firecracker-issue2486` detects 2 `PN020` atomicity violations; `heapless-rustsec-2026-0580` drops from 2 false `PN001` deadlocks to 0).
- **Interior-Mutability `SharedMemAccess` & Enum/Closure PTA Flow (`lock-api-rustsec-2020-0070` & `futures-intrusive-rustsec-2020-0072` -> `PN010`)**:
  - `mir_to_cir.rs` emits `SharedMemAccess` ops for `Cell`, `RefCell`, `Rc::clone`, and `core::ptr::{read*,write*,replace,swap}`, while PTA fixes handle `Downcast` vs coroutine variants, `mem::replace` / deref-assignment field flow, local `Fn*` closure tuple unpacking, and projected closure upvars.

- **Two-Stage Library Audit + Polymorphic MIR Supplement + `--tests`/`--examples` Harnesses**:
  - Standalone `lib` crates automatically run Stage 1 CIR screening + Stage 2 slice verification, supplemented with uninstantiated local polymorphic generic MIR from `tcx.mir_keys(())` (panic-safe `safe_instantiate_mir_ty` / `safe_normalize_ty` / `safe_resolve_instance`; disable with `--no-polymorphic-lib`).
  - `cargo pn -p <pkg> --tests` (`cargo test --no-run`) discovers `#[test]` entries via `test::assert_test_result` wrapper closures, keeps `::tests::` functions, expands the package's own `CARGO_PKG_NAME` library for integration tests, and slices each concurrent test cleanly via `screen_test_candidates` (combine with `--lib-audit` to merge public-pair slices). `cargo pn -p <pkg> --examples` and `--example <NAME>` verify monomorphized example binaries directly.
  - Also fixed substring collision where `core::ops::FnOnce::call_once` was previously misclassified as `std::sync::Once::call_once` (`CirTerminator::OnceCall`).

### 4.2 Remaining Tool Gaps (7 Missed Driver Runs & Polymorphic Precision)

1. **P1 — Abstract Trait Bounds & Polymorphic `async fn` Layout Limits**:
   - Polymorphic MIR supplementation covers direct methods on generic structs/enums (`spin`, `heapless`, `lock_api`, `oneshot`, `rand`, `crossbeam-channel`), but abstract trait-bound callbacks (`F: FnOnce()`, `T::method()`), concrete `T::drop` glue, and `coroutine_layout` for generic `async fn<T>` cannot be resolved without concrete instantiations (`--tests` / `--examples` or downstream drivers).
   - Additionally, `crossbeam-deque` belongs to a multi-crate Cargo workspace and is skipped by default `LibAuditMode::Auto` (override with `--lib-audit`).

2. **P0 — Cross-Crate MIR Boundary (`WithoutBody` / `OpaqueCalleeSkipped` for Unlisted Third-Party Dependencies)**
   - Under default `--expand-scope workspace`, Cargo workspace siblings expand automatically up to modeled primitive API boundaries, whereas the remaining 7 missed third-party driver runs (`crossbeam-channel-451`, `rand-911`, `heapless-rustsec-2026-0575`, `spin-rustsec-2019-0013`, `crossbeam-deque-rustsec-2021-0093`, `heapless-rustsec-2026-0580`, `oneshot-rustsec-2026-0005`) stay opaque by default (`OpaqueCalleeSkipped`) unless explicitly penetrated with `--expand-crates <crate>` or `-l/--crate-whitelist <crate>` (excludable via `-b/--crate-blacklist`, overridden to `local` via `--expand-scope local`).
   - Next step beyond manual `--expand-crates` flags: add domain-aware internal lowering/summarization rules and targeted cross-crate summaries so deep third-party crate internals remain scalable without state-space blowup.

3. **P1 — Abstract Channel/Lock Models Mask Implementation-Level Weak-Memory & Cancel-Drop UB (`spin-rustsec-2019-0013`, `oneshot-rustsec-2026-0005`)**
   - Wrong-ordering release UB inside lock implementations (`spin::RwLockWriteGuard::drop` using `Ordering::Relaxed` in `spin 0.5.0`) and raw state-machine drop races (`oneshot::Receiver::drop` in `oneshot 0.1.11`) require analyzing the synchronization crate's internal `unsafe` + atomic memory ordering transitions and mapping `Relaxed` unlock fences to weaker mutual exclusion semantics once cross-crate MIR is available.
