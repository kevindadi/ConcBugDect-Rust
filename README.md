# SPN (`ConcBugDect-Rust`)

Nightly `rustc_driver` MIR Petri-net analyzer and `ConcIR` stuttering-refinement extractor (`spn`), built on [`UniPN`](https://github.com/kevindadi/UniPN). Analyzes Cargo crates via `RUSTC_WRAPPER=spn`, detects Rust concurrency bugs via state-space reachability, and exports `concir-impl-net/1` models for MIR-level equivalence & purity checking.

## Analysis Pipeline

```mermaid
flowchart LR
    MIR["rustc_driver Callback (Post-Analysis MIR)"]
    CG["Call Graph and Sync Registry (Mutex, RwLock, Condvar, Atomic, MpscChannel, CountingSemaphore, Spawn/Join)"]
    PTA["k-CFA Pointer Analysis and Context-Aware Lock Grouping"]
    PN["UniPN PtNet Translation and Loop/Guard Reduction"]
    SG["State-Space Reachability Graph"]
    OUT1["Deadlock / Wait-Point Diagnostics + DOT Visualizations"]
    OUT2["concir-impl-net/1 Export (--export-concir-net, --codegen-map, --focus-module)"]

    MIR --> CG
    CG --> PTA
    PTA --> PN
    PN --> SG
    SG --> OUT1
    SG --> OUT2
```

## Requirements & Build

Uses `rustc_private` via [`rust-toolchain.toml`](rust-toolchain.toml):

```bash
cargo build --release
cargo test
```

## Quick Start

### Export MIR Sync Net for ConcPlanVerify (`--export-concir-net`)

```bash
RUSTC_WRAPPER=/path/to/spn \
SPN_FLAGS="--export-concir-net impl_net.json --codegen-map codegen_filled.json [--focus-module M]" \
cargo check --offline --no-default-features
```

### Standalone Deadlock Analysis

```bash
RUSTC_WRAPPER=/path/to/spn \
SPN_FLAGS="-m deadlock -p my_crate --pn-analysis-dir ./tmp --viz-petrinet" \
cargo check
```

## Key Flags (`SPN_FLAGS`)

| Flag | Purpose |
| --- | --- |
| `--export-concir-net <FILE>` | Emit `concir-impl-net/1` JSON (places, transitions, states, edges, completed functions) |
| `--codegen-map <FILE>` | Resolve `Shared` resource FQNs & attribute `O1` violations to `hole_ranges`, `fn_hole_ranges`, and `type_hole_ranges` |
| `--focus-module <MOD>` | Project external module transitions to silent `tau` for modular refinement |
| `-m, --mode deadlock` | Run built-in deadlock & blocking diagnostics |
| `--state-limit <N>` | Bound explored states (`0` = unlimited) |
| `--no-reduce` / `--por` | Disable net reduction / toggle partial-order reduction |
| `--alias-unknown-policy <conservative\|optimistic>` | Control aliasing merge behavior on unresolved receivers |

## Source Layout

| Path | Role |
| --- | --- |
| `src/bin/spn.rs`, `src/callback.rs` | `rustc_driver` entrypoint & compiler callback |
| `src/analysis/` | Call graph, `k`-CFA pointer analysis (`memory/pta/`), lock grouping, `sync_registry` (`Mutex`, `RwLock`, `MpscChannel`, `CountingSemaphore`) |
| `src/translate/` | MIR-to-`PtNet` lowering (`resources/`, `lower/`, `construct/`) |
| `src/pipeline/` & `src/net/` | Reachability exploration, net reduction & DOT output |
| `src/report/concir_net.rs` | Canonical `concir-impl-net/1` serializer & hole/anchor span attribution |

## License

See [LICENSE](LICENSE).
