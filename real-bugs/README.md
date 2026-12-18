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

Current evaluation executed with `pn.exe` (release build with Batch 1 fixes + Two-Stage Library Audit) on `nightly-2026-11-30`:
- **Driver runs (20 total)**: **13** `DETECTED_EXPECTED`, **0** `DETECTED_OTHER`, **7** `MISSED` (0 timeouts, 0 crashes).
- **Upstream `--full` library runs (10 total)**: Two-Stage Library Audit now automatically explores standalone non-generic library APIs without `main()` (`tokio`: `P=22790 / T=20866 / S=1099640`, **318** findings across 64 slices in 18.3s; `futures-intrusive`: `P=58 / T=39 / S=114`, **1** `PN001` in 0.47s; `crossbeam-channel`: `P=2316 / T=2166 / S=143254` in 0.80s). Six generic-parameterized libraries (`rand`, `heapless`, `spin`, `crossbeam-deque`, `lock_api`, `oneshot`) remain at 0 states until instantiated with concrete type arguments.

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
| `crossbeam-channel-451` | [crossbeam#451](https://github.com/crossbeam-rs/crossbeam/issues/451) | `crossbeam-channel =0.4.2` | `atomic` | `MISSED` (`0`, `18/16/39`) | `MISSED` (`0`, `2316/2166/143254`) |
| `rand-911` | [rand#911](https://github.com/rust-random/rand/issues/911) | `rand =0.7.2` | `atomic` | `MISSED` (`0`, `11/8/17`) | `MISSED` (`0`, `331/274/1`) |
| `heapless-rustsec-2026-0575` | [RUSTSEC-2026-0575](https://rustsec.org/advisories/RUSTSEC-2026-0575.html) | `heapless =0.9.3` | `atomic` | `MISSED` (`0`, `14/10/19`) | `MISSED` (`0`, `1/0/1`) |
| `spin-rustsec-2019-0013` | [RUSTSEC-2019-0013](https://rustsec.org/advisories/RUSTSEC-2019-0013.html) | `spin =0.5.0` | `atomic` | `MISSED` (`0`, `26/20/51`) | `MISSED` (`0`, `3/0/1`) |
| `firecracker-issue2486` | [firecracker#2486](https://github.com/firecracker-microvm/firecracker/issues/2486) | `extracted-repro` | `atomic` | `DETECTED_EXPECTED` (`2`: `PN020`, `30/25/106`) | — |

### 3.4 `data-race/` (3 RustSec cases — 1/3 expected, 0 `DETECTED_OTHER`)

| Case ID | Advisory | Pinned Crate | Mode | Driver Result (`P/T/S`) | Upstream `--full` Result (`P/T/S`) |
| --- | --- | --- | --- | --- | --- |
| `crossbeam-deque-rustsec-2021-0093` | [RUSTSEC-2021-0093](https://rustsec.org/advisories/RUSTSEC-2021-0093.html) | `crossbeam-deque` `25f569c0` | `all` | `MISSED` (`0`, `16/12/27`) | `MISSED` (`0`, `1/0/1`) |
| `heapless-rustsec-2026-0580` | [RUSTSEC-2026-0580](https://rustsec.org/advisories/RUSTSEC-2026-0580.html) | `heapless =0.9.3` | `all` | `MISSED` (`0`, `20/14/39`) | `MISSED` (`0`, `1/0/1`) |
| `lock-api-rustsec-2020-0070` | [RUSTSEC-2020-0070](https://rustsec.org/advisories/RUSTSEC-2020-0070.html) | `lock_api =0.4.1` | `datarace` | `DETECTED_EXPECTED` (`4`: `PN010`, `30/21/24`) | `MISSED` (`0`, `1/0/1`) |

### 3.5 `async-hazard/` (3 RustSec cases — 2/3 expected)

| Case ID | Advisory | Pinned Crate | Mode | Driver Result (`P/T/S`) | Upstream `--full` Result (`P/T/S`) |
| --- | --- | --- | --- | --- | --- |
| `tokio-rustsec-2021-0124` | [RUSTSEC-2021-0124](https://rustsec.org/advisories/RUSTSEC-2021-0124.html) | `tokio =1.13.0` | `all` | `DETECTED_EXPECTED` (`1`: `PN041`, `34/27/24`) | `DETECTED_EXPECTED` (`318`, `22790/20866/1099640`) |
| `oneshot-rustsec-2026-0005` | [RUSTSEC-2026-0005](https://rustsec.org/advisories/RUSTSEC-2026-0005.html) | `oneshot =0.1.11` | `all` | `MISSED` (`0`, `55/52/53`) | `MISSED` (`0`, `0/0/0`) |
| `futures-intrusive-rustsec-2020-0072` | [RUSTSEC-2020-0072](https://rustsec.org/advisories/RUSTSEC-2020-0072.html) | `futures-intrusive =0.3.1` | `all` | `DETECTED_EXPECTED` (`1`: `PN010`, `21/16/28`) | `DETECTED_OTHER` (`1`: `PN001`, `58/39/114`) |

---

## 4. Empirical Tool Gaps: Resolved in Batch 1 & Remaining Backlog

### 4.1 Gaps Resolved in Batch 1 (8/20 -> 13/20 Driver Detections)

- **Trait Impl Resolution, `std::thread::scope`, `Arc::clone` Receivers & Aggregate Return PTA (`double-lock`: 4/6 -> 6/6)**:
  - `mir_to_cir.rs` now resolves concrete trait implementations via `Instance::try_resolve` (`lighthouse-pr1241`), excludes wrapper functions like `std::thread::scope` from `func_id_by_def` masking so `Scope::spawn` closures execute concurrently (`lock-api-rustsec-2020-0070`), and `blocking.rs` + `pta/analysis.rs` propagate `Arc::clone` aliases and aggregate return fields (`teaclave-pr269`).
- **Branching `InlineGraph` & Reentrant `OpaqueWrapper` Summaries (`firecracker-issue2486` FN & `heapless-rustsec-2026-0580` FP)**:
  - `FuncSummaryTable` now supports acyclic branching helpers (`FuncSummary::InlineGraph`) and wrappers containing opaque external callees (`FuncSummary::OpaqueWrapper`, preserving `OpaqueCalleeSkipped` warnings), allowing concurrent invocations without contending on a shared `FuncStart(cap=1)` place (`firecracker-issue2486` detects 2 `PN020` atomicity violations; `heapless-rustsec-2026-0580` drops from 2 false `PN001` deadlocks to 0).
- **Interior-Mutability `SharedMemAccess` & Enum/Closure PTA Flow (`lock-api-rustsec-2020-0070` & `futures-intrusive-rustsec-2020-0072` -> `PN010`)**:
  - `mir_to_cir.rs` emits `SharedMemAccess` ops for `Cell`, `RefCell`, `Rc::clone`, and `core::ptr::{read*,write*,replace,swap}`, while PTA fixes handle `Downcast` vs coroutine variants, `mem::replace` / deref-assignment field flow, local `Fn*` closure tuple unpacking, and projected closure upvars.

- **Two-Stage Library Audit for Standalone Libraries (`lib_audit`)**:
  - Standalone `lib` crates without `main()` now automatically run Stage 1 CIR screening (`screen_library_candidates` with `is_public` + `&self`/`&mut self` borrow-compatibility filtering and `&self.field` PTA projection fallback) + Stage 2 slice verification (`build_audit_slice`, `--lib-audit-max-targets 64`), exploring `tokio`, `crossbeam-channel`, and `futures-intrusive` upstream libraries cleanly without `state_classes == 1` stagnation. Workspace `lib` crates and mixed `bin+lib` packages remain excluded under default `LibAuditMode::Auto` (overridable via `--lib-audit` / `--no-lib-audit`).

### 4.2 Remaining Tool Gaps (7 Missed Driver Runs & Generic Library Instantiation)

1. **P1 — Uninstantiated Generic Library Items (`has_non_region_param()`)**:
   - While concrete/non-generic library APIs now explore deeply under Two-Stage Library Audit (`tokio`, `crossbeam-channel`, `futures-intrusive`), generic libraries (`rand`, `heapless`, `spin`, `crossbeam-deque`, `lock_api`, `oneshot`) emit zero monomorphized `MonoItem::Fn` bodies until instantiated by concrete tests, benchmarks, or downstream binary drivers.
   - Fix direction: synthesize monomorphizing dummy type instantiations (or `cargo check`/`test` harness discovery) when auditing generic `lib` targets.

2. **P0 — Cross-Crate MIR Boundary (`WithoutBody` / `OpaqueCalleeSkipped` for Unlisted Third-Party Dependencies)**
   - Under default `--expand-scope workspace`, Cargo workspace siblings expand automatically up to modeled primitive API boundaries, whereas the remaining 7 missed third-party driver runs (`crossbeam-channel-451`, `rand-911`, `heapless-rustsec-2026-0575`, `spin-rustsec-2019-0013`, `crossbeam-deque-rustsec-2021-0093`, `heapless-rustsec-2026-0580`, `oneshot-rustsec-2026-0005`) stay opaque by default (`OpaqueCalleeSkipped`) unless explicitly penetrated with `--expand-crates <crate>` or `-l/--crate-whitelist <crate>` (excludable via `-b/--crate-blacklist`, overridden to `local` via `--expand-scope local`).
   - Next step beyond manual `--expand-crates` flags: add domain-aware internal lowering/summarization rules and targeted cross-crate summaries so deep third-party crate internals remain scalable without state-space blowup.

3. **P1 — Abstract Channel/Lock Models Mask Implementation-Level Weak-Memory & Cancel-Drop UB (`spin-rustsec-2019-0013`, `oneshot-rustsec-2026-0005`)**
   - Wrong-ordering release UB inside lock implementations (`spin::RwLockWriteGuard::drop` using `Ordering::Relaxed` in `spin 0.5.0`) and raw state-machine drop races (`oneshot::Receiver::drop` in `oneshot 0.1.11`) require analyzing the synchronization crate's internal `unsafe` + atomic memory ordering transitions and mapping `Relaxed` unlock fences to weaker mutual exclusion semantics once cross-crate MIR is available.
