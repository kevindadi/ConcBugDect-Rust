# ConcBugDect-Rust

> Language: **English** | [简体中文](README.zh-CN.md)

ConcBugDect-Rust is a Petri-net-based static concurrency bug detector and temporal model checker for Rust. Running as a `rustc_private` compiler wrapper (`pn` / `cargo pn`), it extracts a Concurrency IR (`CirProgram`) and whole-program k-CFA points-to index (`PointsToIndex`) from MIR, applies modular function summaries and compiles primitives into a bounded Place/Transition (P/T) Petri net, runs property-preserving reduction, property-tailored partial-order reduction, LP pruning, structural Siphon/Trap analysis, and lightweight CEGAR refinement over lazy predicates, and detects deadlocks, data races, atomicity violations, async hazards, and custom temporal-logic violations.

## Architecture Overview

```mermaid
flowchart LR
    SRC["Rust Crate / MIR"] -->|"src/ (rustc_private)"| CIR["pn-ir (CirProgram + PointsToIndex)"]
    CIR -->|"pn-model (7 PrimitiveModel)"| NET["CompiledNet"]
    NET -->|"pn-engine (Reduce / POR / BFS)"| SG["CsrStateGraph"]
    SG -->|"pn-check (LP / CTL / LTL / ptLTL / DFA)"| FIND["PN001-PN050 Findings"]
    FIND -->|"pn-report (Foata / ariadne)"| OUT["text / html / sarif / json / slice.dot"]
```

- **Driver & MIR Frontend (`src/`)**: `pn` (`RUSTC_WRAPPER`), `cargo-pn`, `PTACallbacks`, `frontend/` (`CallGraph`, coroutine state layout, Tokio Future tracking, `BlockingCollector`), and `memory/` (k-CFA Andersen PTA).
- **Analysis Backend (`crates/`)**: `pn-ir` (IR & diagnostic DB), `pn-model` (`AllocId`-based resource plan, modular `Pure`/`OpaqueWrapper`/`InlineLeaf`/`InlineGraph` summaries, & 7 modeling plugins), `pn-engine` (bit-packed markings, net reduction, `PorMode` C0–C4/C3-cycle static POR, parallel explorer), `pn-check` (P-semiflows/LP pruning, Siphon/Trap deadlock prover, lazy CEGAR, temporal engines & detectors with `VerificationBasis`), and `pn-report` (Foata refinement, offline `report.html`, SARIF 2.1.0, DOT slices).

## Supported Primitives & Detectors

- **Synchronous**: `std::sync::{Mutex, RwLock, Condvar, Barrier, Once, OnceLock}`, `parking_lot`, `spin`, `std::thread::{spawn, scope}`, `rayon`, `mpsc`, `std::sync::atomic::Atomic*`, and raw pointers.
- **Tokio Async**: `tokio::spawn`, `JoinHandle`, `tokio::join!`, `tokio::select!` (mid-suspend cancellation & `CoroutineDrop`), `tokio::time::{sleep, interval, timeout}` (opt-in `--timer-order`), and `tokio::sync::{Mutex, RwLock, Semaphore, Notify, mpsc, oneshot}`.

| Rule | Bug Pattern | Default Mode(s) |
| --- | --- | --- |
| `PN001`–`PN004` | Global deadlock, cycle deadlock, partial deadlock, `DoubleLock` | `deadlock`, `all` |
| `PN005` / `PN006` | `LostWakeup` (`Condvar` / `Notify`), `Starvation` | `deadlock` / `starvation`, `all` |
| `PN007`–`PN009` | `Livelock` (BSCC non-progress lasso), `ResourceLeak` (WF-net proper termination), `OrphanedTask` on `main` exit | `soundness`, `all` |
| `PN010` / `PN020` | `DataRace` (with P-invariant mutex proofs), `AtomicityViolation` (`AV1`–`AV3` / `.await` / SC `WeakMP`) | `datarace` / `atomic`, `all` |
| `PN011` / `PN012` | `CapacityOverflow` (over-release, unbounded backlog/token pumps, `FuncStart(1)` contact), `DeadSyncTransition` ($L_0$-dead) | `boundedness` |
| `PN030` / `PN031` | `OrderViolation` (`unlock_before_lock`), `OverRelease` (double-unlock) | `order`, `all` |
| `PN040`–`PN044` | `SyncLockAcrossAwait`, `ChannelClosedSendOrDeadlock`, `CancelSafetyViolation` (`select!`), `BlockingInAsync`, `ChannelShutdownHang` | `async`, `all` |
| `PN050` | `SpecViolation` (`--spec "INV: !deadlocked"` / `CTL:` / `LTL:` / `FAIR(...) =>` / `#[pn::spec]`) | `check` or `--spec` |

## Build & Quick Start

Toolchain is pinned in [`rust-toolchain.toml`](rust-toolchain.toml) (`nightly-2026-11-30` with `rustc-dev` and `rust-src`):

```bash
cargo build --bin pn --bin cargo-pn
# or install both binaries
cargo install --path .
```

> Running `pn` directly requires the `rustc_private` sysroot libraries on the dynamic library path (`LD_LIBRARY_PATH` on Linux, `DYLD_LIBRARY_PATH` on macOS, or `PATH` with `<sysroot>\bin` on Windows; `cargo pn` and batch scripts configure this automatically).

```bash
# Analyze a Cargo crate
cargo pn -p my_crate -m all --por --timer-order --format text,html,sarif
cargo pn -p my_crate -m check --spec "INV: !deadlocked"

# Batch-analyze benchmark crates (Linux/macOS: detect.sh, Windows: detect.ps1)
./detect.sh bench/tokio-async -m all --pn-analysis-dir=tmp/tokio
.\detect.ps1 bench\tokio-async -m all --pn-analysis-dir tmp\tokio
```

Common flags: `--state-limit <N>` (`0` = unlimited), `--threads <N>`, `--no-reduce`, `--no-state-eq-prune`, `--no-summaries`, `--cegar-iters <N>` / `--no-cegar`, `--symbolic-check`, `--full`, `--viz-cir` / `--dump-cir-json` / `--dump-net-json` / `--viz-petrinet` / `--viz-stategraph` / `--viz-pointsto`, and `--stop-after <STAGE>`. Outputs land in `<pn-analysis-dir>/<crate_name>/` (`report.txt`, offline `report.html`, `report.sarif`, `incident_<k>_slice.dot`, `summary.json`).

## Tests

```bash
# Fast backend unit tests (no rustc_private runtime library needed)
cargo test -p pn-ir -p pn-model -p pn-engine -p pn-check -p pn-report

# Frontend library tests, white-box MIR-to-Net conformance suite & E2E regressions (requires sysroot lib/bin on path)
cargo test --lib
cargo test --test mir_to_net -- --nocapture
cargo test --test regression -- --nocapture
```

## Documentation & Agent Guides

- **Design & Analysis Docs**: [docs/README.md](docs/README.md) ([简体中文文档](docs/zh-CN/README.md)) — [Architecture](docs/architecture.md), [MIR & PTA Frontend](docs/mir-frontend-and-pta.md), [Petri Net Modeling](docs/petri-net-modeling.md), [Verification & Reporting](docs/verification-and-reporting.md), [False Positives & Negatives](docs/false-positives-and-negatives.md), and `docs/diagrams/*.mmd`.
- **LLM Context Guides**: [AGENTS.md](AGENTS.md), [src/AGENTS.md](src/AGENTS.md), [crates/AGENTS.md](crates/AGENTS.md).
- **Real-World Bug Suite**: [bench/real-bugs/README.md](bench/real-bugs/README.md) — 39 real-world concurrency bugs (entry-function binary drivers: 31 core, 8 stretch) with strict post-audit evaluation (`25/31` core `DETECTED_CLEAN`, `2` `DETECTED_NOISY`, `4` `MISSED`, `0` errors/timeouts) and honest gap analysis.
- **Pointer Analysis (PTA) Benchmark Suite**: [bench/pta/README.md](bench/pta/README.md) — 23 standalone zero-dependency crates across 6 PTA axes (field sensitivity, k-CFA context sensitivity, ownership/flow, containers/summary, indirect/virtual calls, scalability) with RoaringBitmap `cir.json` evaluation and before/after optimization diff tooling across `k = 0, 1, 2`.
- **Benchmark Artifacts**: [bench/README.md](bench/README.md) — index of all 47 core executable benchmark crates with pre-generated DOT graphs (`callgraph.dot`, `petrinet*.dot`, `stategraph.dot`, `incident_*_slice.dot`, local `mir/*.dot`) and multi-format reports (`report.{txt,html,sarif,json}`, `cir.txt`, `points_to_report.txt`), plus the `bench/real-bugs/` and `bench/pta/` sub-suites.

License: [MIT](LICENSE)
