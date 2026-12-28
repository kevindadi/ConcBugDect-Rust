# ConcBugDect-Rust

[![Release](https://img.shields.io/github/v/release/kevindadi/ConcBugDect-Rust?label=CLI)](https://github.com/kevindadi/ConcBugDect-Rust/releases/latest)
[![Toolchain](https://img.shields.io/badge/rustc-nightly--2026--11--30-orange)](rust-toolchain.toml)
[![License: MIT](https://img.shields.io/badge/license-MIT-blue.svg)](LICENSE)

> Language: **English** | [简体中文](README.zh-CN.md)

**ConcBugDect-Rust** (`pn` / `cargo pn`) is a Petri-net-based static concurrency bug detector and temporal model checker for Rust. Running as a `rustc_private` compiler wrapper, it extracts a compiler-independent Concurrency IR (`CirProgram`) and whole-program k-CFA pointer analysis (`PointsToIndex`) directly from Rust MIR, compiles synchronous and async concurrency primitives into a bounded Place/Transition (P/T) Petri net, and verifies reachability, liveness, soundness, boundedness, and custom temporal-logic specifications (`PN001`–`PN050`).

---

## Highlights

- **Strict Two-Tier Architecture**: Compiler-coupled MIR extraction and k-CFA pointer analysis (`src/`) are strictly isolated from the pure-Rust formal verification backend (`crates/`), communicating exclusively via serializable `CirProgram` + `DiagnosticDb`.
- **Whole-Program Field- & Context-Sensitive Pointer Analysis (`k`-CFA)**: Supports fixed-size array `ConstIndex` with sound wildcard `Index` watchers, union flattening, canonical `CoroutineSavedLocal` layouts, context-sensitive `async fn` environment binding, `<Pin<Box<dyn Future>> as Future>::poll` virtual dispatch, intra-procedural pointer SSA, and incremental SCC/LCD Andersen solving.
- **Formal Petri-Net Verification Engine**: Combines modular `Pure`/`OpaqueWrapper`/`InlineLeaf`/`InlineGraph` function summaries, property-preserving net reduction, property-tailored static POR (`PorMode`), P-semiflow/LP reachability pruning, structural Siphon/Trap deadlock proofs, and lightweight lazy-predicate CEGAR refinement.
- **Actionable Offline Reports**: Emits terminal diagnostics (`ariadne`), 100% offline self-contained interactive `report.html`, SARIF 2.1.0 (`report.sarif`), structured `summary.json`, Foata-minimized counterexample traces, and Graphviz DOT slices (`incident_<k>_slice.dot`).

---

## Installation & Quick Start

### 1. Prerequisites

ConcBugDect-Rust links against `rustc_private` and pins its toolchain in [`rust-toolchain.toml`](rust-toolchain.toml):

```bash
rustup toolchain install nightly-2026-11-30 --component rustc-dev --component rust-src
```

### 2. Install the CLI (`pn` & `cargo-pn`)

**Option A — Install from GitHub tag (`v0.3.0`) via Cargo:**

```bash
cargo +nightly-2026-11-30 install --git https://github.com/kevindadi/ConcBugDect-Rust --tag v0.3.0 --locked
```

**Option B — Build & install from a local clone:**

```bash
git clone https://github.com/kevindadi/ConcBugDect-Rust.git
cd ConcBugDect-Rust
cargo install --path . --locked
```

**Option C — Prebuilt Release Archive:**

Download the latest release archive from [GitHub Releases](https://github.com/kevindadi/ConcBugDect-Rust/releases/latest) (e.g. `conc-bug-dect-v0.3.0-x86_64-pc-windows-msvc.zip`), extract `cargo-pn` and `pn` into a directory on your `PATH`, and ensure the matching `nightly-2026-11-30` toolchain (`rustc-dev`) is installed via `rustup`.

Verify the installation:

```bash
cargo pn --version
cargo pn --help
```

> **Runtime library note**: `cargo pn` automatically locates sibling `pn` binaries and configures the `rustc` sysroot dynamic library path (`LD_LIBRARY_PATH` on Linux, `DYLD_LIBRARY_PATH` on macOS, `PATH` on Windows). If you invoke `pn` directly, add `$(rustc --print sysroot)/lib` (Linux/macOS) or `$(rustc --print sysroot)\bin` (Windows) to your library path.

### 3. Run Analysis on a Rust Crate

ConcBugDect-Rust analyzes **executable targets** (`fn main()` binaries or `--examples` / `--example <NAME>`); workspace sibling libraries are expanded automatically under the default `--expand-scope workspace`.

```bash
# Default deadlock detection on an executable crate
cargo pn -p my_crate

# Full verification suite with POR, timer deadline ordering, and multi-format reports
cargo pn -p my_crate -m all --por --timer-order --format text,html,sarif

# Analyze a specific example binary (auto-expands the package's own library crate)
cargo pn -p my_crate --example server_demo -m deadlock,async

# Verify custom temporal specifications (INV / CTL / LTL / Fair-CTL / Fair-LTL)
cargo pn -p my_crate -m check --spec "INV: !deadlocked"
cargo pn -p my_crate -m check --spec "CTL: AG(EF(finished))"

# Tune k-CFA pointer analysis depth and expand a third-party dependency crate
cargo pn -p my_crate -m all --pta-k 2 --expand-crates my_sync_dep --pn-analysis-dir tmp/out

# Batch-analyze benchmark directories
./detect.sh bench/tokio-async -m all --pn-analysis-dir=tmp/tokio          # Linux / macOS
.\detect.ps1 bench\tokio-async -m all --pn-analysis-dir tmp\tokio         # Windows PowerShell
```

Outputs are written to `<pn-analysis-dir>/<crate_name>/`:
- `report.txt` — human-readable diagnostics with source spans and minimized interleaving traces
- `report.html` — self-contained offline interactive report (zero external network URLs)
- `report.sarif` — SARIF 2.1.0 report for IDE / CI code-scanning integration
- `summary.json` / `report.json` — machine-readable verification stats and findings
- `incident_<k>_slice.dot` — Graphviz counterexample Petri-net slice for finding `#k`

---

## CLI Reference

### Analysis Modes (`-m` / `--mode`, comma-separated or repeated)

| Mode | Description |
| --- | --- |
| `deadlock` *(default)* | Global, cyclic, partial deadlocks, re-entrant `DoubleLock`, and `LostWakeup` (`PN001`–`PN005`) |
| `datarace` | Shared-memory data races with P-invariant mutex proofs (`PN010`) |
| `atomic` | Atomicity violations (`AV1`–`AV3`, cross-`.await`, SC `WeakMP`) (`PN020`) |
| `async` | Sync lock across `.await`, closed-channel send, `select!` cancel safety, blocking in async, shutdown hangs (`PN040`–`PN044`) |
| `starvation` | Fair-CTL starvation detection (`PN006`) |
| `order` | Lock/unlock order violations & double-unlock over-release (`PN030`–`PN031`) |
| `soundness` | BSCC livelocks, WF-net resource leaks, and orphaned background tasks (`PN007`–`PN009`) |
| `boundedness` | Capacity overflow, token pumps, and $L_0$-dead sync transitions (`PN011`–`PN012`) |
| `check` | Custom temporal specifications supplied via `--spec` or `#[pn::spec]` (`PN050`) |
| `all` | Runs `deadlock`, `datarace`, `atomic`, `async`, `starvation`, `order`, and `soundness` |
| `pointsto` | Runs pointer analysis and emits `points_to_report.txt` without Petri-net exploration |

### Key Options

| Category | Flags |
| --- | --- |
| **Target & Output** | `-p, --pn-crate <NAME>`, `--examples`, `--example <NAME>`, `--pn-analysis-dir <PATH>`, `--format text,html,sarif,json`, `--config <FILE>` |
| **Pointer Analysis** | `--pta-k <N>` *(default `1`, `0` = insensitive)*, `--alias-unknown-policy <conservative\|optimistic>` |
| **Cross-Crate Scope** | `--expand-scope <workspace\|local>`, `--expand-crates <CRATES>`, `-l, --crate-whitelist <CRATES>`, `-b, --crate-blacklist <CRATES>`, `--full`, `--no-concurrent-roots` |
| **Model Checking** | `--state-limit <N>` *(default `50000`, `0` = unlimited)*, `--threads <N>`, `--por`, `--timer-order`, `--cegar-iters <N>` *(default `4`)*, `--no-cegar`, `--no-summaries`, `--no-reduce`, `--no-state-eq-prune`, `--symbolic-check`, `--spec <FORMULA>` |
| **Debug & Viz Taps** | `--stop-after <mir\|callgraph\|pointsto\|petrinet\|stategraph>`, `--viz-mir`, `--viz-callgraph`, `--viz-pointsto`, `--viz-cir`, `--dump-cir-json`, `--dump-net-json`, `--export-unipn <json\|pnml\|tina\|lola>`, `--unipn-profile <lpn\|data>`, `--viz-petrinet`, `--viz-stategraph` |

---

## Detection Rules (`PN001`–`PN050`)

| Rule | Finding Kind | Modes |
| --- | --- | --- |
| `PN001`–`PN004` | Global deadlock, cycle deadlock, partial deadlock, `DoubleLock` | `deadlock`, `all` |
| `PN005` / `PN006` | `LostWakeup` (`Condvar` / `Notify`), `Starvation` | `deadlock` / `starvation`, `all` |
| `PN007`–`PN009` | `Livelock` (BSCC lasso), `ResourceLeak` (WF-net proper termination), `OrphanedTask` | `soundness`, `all` |
| `PN010` / `PN020` | `DataRace` (raw pointers, `Cell`/`RefCell`/`Rc`/`ptr::*` + P-invariant proofs), `AtomicityViolation` (`AV1`–`AV3` / `.await` / SC `WeakMP`) | `datarace` / `atomic`, `all` |
| `PN011` / `PN012` | `CapacityOverflow` (over-release, unbounded channel token pumps, `FuncStart(1)` contact), `DeadSyncTransition` ($L_0$-dead) | `boundedness` |
| `PN030` / `PN031` | `OrderViolation` (`unlock_before_lock`), `OverRelease` (double unlock) | `order`, `all` |
| `PN040`–`PN044` | `SyncLockAcrossAwait`, `ChannelClosedSendOrDeadlock`, `CancelSafetyViolation` (`select!`), `BlockingInAsync`, `ChannelShutdownHang` | `async`, `all` |
| `PN050` | `SpecViolation` (`INV:` / `CTL:` / `LTL:` / `FAIR(...) =>` / `#[pn::spec]`) | `check` or `--spec` |

---

## Supported Concurrency Primitives

- **Synchronous**: `std::sync::{Mutex, RwLock, Condvar, Barrier, Once, OnceLock, LazyLock}`, `parking_lot`, `spin`, `std::thread::{spawn, scope}`, `rayon`, `std::sync::mpsc`, `std::sync::atomic::Atomic*` (including `AtomicPtr`), raw pointers (`*const`/`*mut`, `core::ptr::*`), and interior mutability (`Cell`, `RefCell`, `Rc::clone`) via the extensible `SharedMemRecognizerRegistry`.
- **Tokio Async**: `tokio::spawn`, `JoinHandle`, `tokio::join!`, `tokio::select!` (mid-suspend cancellation & `CoroutineDrop`), `tokio::time::{sleep, sleep_until, interval, timeout}` (opt-in `--timer-order`), `tokio::sync::{Mutex, RwLock, Semaphore, Barrier, Notify, mpsc, oneshot}`, and cancel-unsafe async I/O (`read_exact`, `read_until`, `read_line`, `write_all`, `flush`).

---

## Architecture Overview

```mermaid
flowchart LR
    SRC["Rust Crate / MIR"] -->|"src/ (rustc_private)"| CIR["pn-ir (CirProgram + PointsToIndex)"]
    CIR -->|"pn-model (7 PrimitiveModel)"| NET["CompiledNet"]
    NET -->|"pn-engine (Reduce / POR / BFS)"| SG["CsrStateGraph"]
    SG -->|"pn-check (LP / Siphon / CEGAR / CTL / LTL)"| FIND["PN001-PN050 Findings"]
    FIND -->|"pn-report (Foata / ariadne)"| OUT["text / html / sarif / json / slice.dot"]
```

| Tier | Path | Compiler Dependency | Responsibilities |
| --- | --- | --- | --- |
| **Driver & MIR Frontend** | [`src/`](src/) | `rustc_private` (`nightly-2026-11-30`) | `pn` (`RUSTC_WRAPPER`), `cargo-pn`, `PTACallbacks`, `CallGraph`, `CoroutineLayoutResolver`, `BlockingCollector`, `mir_to_cir`, extensible `SharedMemRecognizerRegistry`, whole-program selective k-CFA `pta/` |
| **Formal Analysis Backend** | [`crates/`](crates/) | Pure Rust *(no `rustc_private`)* | `pn-ir` (IR & `DiagnosticDb`), `pn-model` (`AllocId` resource plan, modular function summaries, 7 primitive plugins), `pn-engine` (bit-packed markings, net reduction, `PorMode` POR, parallel BFS), `pn-check` (P-semiflow/LP pruning, Siphon/Trap prover, lazy CEGAR, CTL/LTL/ptLTL/DFAs), `pn-report` (Foata refinement, offline HTML, SARIF 2.1.0) |

---

## Benchmarks & Empirical Evaluation

ConcBugDect-Rust ships with three complementary executable benchmark suites:

| Suite | Coverage | Latest Verified Results |
| --- | --- | --- |
| **Real-World Bug Suite** ([`bench/real-bugs/`](bench/real-bugs/README.md)) | **39** real-world concurrency bugs (`31` core protocol bugs + `8` stretch RustSec/lock-free cases) | **`25/31`** core `DETECTED_CLEAN`, `2` `DETECTED_NOISY`, `4` `MISSED`, `0` errors/timeouts |
| **Pointer Analysis (PTA) Suite** ([`bench/pta/`](bench/pta/README.md)) | **35** executable crates across **8** categories (field, k-CFA, ownership/flow, containers/summary, indirect/virtual calls, scalability, **5 soundness edge cases**, **7 async/Tokio coroutine crates**) | `--strict-soundness` **100% PASS** (`k=0,1,2`): **`64/64`** Must-Alias, **`75/75`** Summary, **`4/4`** Indirect; **`34/35` EXACT** at `k=1` (`97.6%` precision) & `k=2` (`98.8%` precision) in **`16.0 ms`** total pure PTA time |
| **Core Verification Artifacts** ([`bench/`](bench/README.md)) | **47** executable crates across deadlock, data-race, atomic-violation, tokio-async, and workspace-deadlock | **`47/47`** succeeded with pre-generated DOT graphs and multi-format reports |

---

## Scope & Known Boundaries

- **Executable Targets Only**: Requires `tcx.entry_fn(())` (`fn main()` binary or `--examples` / `--example <NAME>`). Standalone library crates and `--test` harnesses are skipped cleanly; analyze library code via an executable caller + `--expand-scope workspace` / `--expand-crates`.
- **MIR-Faithful Static Topology**: Every MIR function/closure compiles to a single static subnet (`FuncStart(1)` -> blocks -> `FuncEnd(1)`), with sound modular inlining only for small acyclic non-coroutine helper leaves (`--no-summaries` to disable).
- **Sequentially Consistent (SC) Semantics**: Hardware weak-memory store-buffer reorderings are out of scope; `PN020` inspects Release/Acquire annotations over SC interleaving traces.
- **Configuration & Output Paths**: `pn` auto-loads `./pn.toml` from the current working directory if `--config` is omitted. Avoid passing `/build/` inside `--pn-analysis-dir` (reserved for skipping Cargo build scripts).

---

## Development & Tests

```bash
# 1. Fast backend unit tests (pure Rust, no rustc_private runtime DLL needed)
cargo test -p pn-ir -p pn-model -p pn-engine -p pn-check -p pn-report

# 2. Frontend unit tests, white-box MIR-to-Net conformance & E2E regressions
#    (Linux: export LD_LIBRARY_PATH="$(rustc --print sysroot)/lib:$LD_LIBRARY_PATH")
#    (Windows PowerShell: $env:PATH = "$(rustc --print sysroot)\bin;$env:PATH")
cargo test --lib
cargo test --test mir_to_net -- --nocapture
cargo test --test regression -- --nocapture

# 3. Pointer Analysis 35-crate benchmark suite (strict soundness gate)
./bench/pta/run_pta_bench.sh --k 0,1,2 --strict-soundness       # Linux / macOS
.\bench\pta\run_pta_bench.ps1 --k 0,1,2 --strict-soundness      # Windows PowerShell
```

---

## Documentation & Guides

- **Design & Analysis Docs**: [docs/README.md](docs/README.md) ([简体中文文档](docs/zh-CN/README.md)) — [Architecture](docs/architecture.md), [MIR & PTA Frontend](docs/mir-frontend-and-pta.md), [Petri Net Modeling](docs/petri-net-modeling.md), [Verification & Reporting](docs/verification-and-reporting.md), [False Positives & Negatives](docs/false-positives-and-negatives.md), and `docs/diagrams/*.mmd`.
- **AI Agent / Contributor Guides**: [AGENTS.md](AGENTS.md), [src/AGENTS.md](src/AGENTS.md), [crates/AGENTS.md](crates/AGENTS.md).

License: [MIT](LICENSE)
