# Pointer Analysis (PTA) Benchmark Suite (`bench/pta/`)

This directory contains a dedicated benchmark suite of **35 executable Rust crates** across **8 categories** (33 zero-dependency pure-`std` crates + 2 real Tokio async crates) designed to evaluate soundness, precision, async coroutine semantics, and whole-program k-CFA scaling of ConcBugDect-Rust's pointer analysis engine (`src/memory/pta/`).

Every crate has an executable `fn main()` entry point and uses `#[inline(never)]` probe functions (`probe_*`) so ground-truth alias pairs, summary classifications, and indirect-call targets are verified directly against exported `cir.json` (`PointsToIndex`), `diag.json` (`DiagnosticSnapshot`), and `points_to_report.txt` — completely independent of brittle MIR local numbering.

---

## 1. Layout & Categories (35 Crates)

```text
bench/pta/
├── catalog.toml                    # Ground-truth manifest (must_alias, must_not_alias, summary, indirect_calls)
├── eval_pta.py                     # RoaringBitmap CIR/PTA evaluator (`eval`, `summarize`, `compare`, `self-test`)
├── run_pta_bench.ps1               # Windows PowerShell runner across --k 0,1,2 (--strict-soundness)
├── run_pta_bench.sh                # Linux / macOS bash runner across --k 0,1,2 (--strict-soundness)
├── field-sensitivity/              # 4 crates: struct fields, nested fields, tuples/enums, depth > FIELD_DEPTH_CAP
├── context-sensitivity/            # 4 crates: 1-CFA factory, 2-CFA nested wrapper, passthrough & getter helpers
├── ownership-and-flow/             # 5 crates: Arc/thread closures, Box/raw ptr, Result/Option, Cell/RefCell, strong update
├── containers-and-summary/         # 4 crates: Vec summary, loop summary, constant array index, HashMap round-trip
├── indirect-calls/                 # 3 crates: fn pointers, closures in structs, &dyn Trait virtual dispatch
├── scalability/                    # 3 crates: cyclic rotation + 12-hop chain, 3-level k-CFA fanout, dense butterfly mesh
├── soundness-edge-cases/           # 5 crates: by-val Arc structs/FnOnce, `?`/vec![], mem::swap/AtomicPtr CAS, array const-vs-dyn, unions & depth-cap associativity
└── async-and-coroutines/           # 7 crates: 5 std::future (k-CFA async fn, cross-await saved locals, `?`, Pin<Box<dyn Future>>, combinators) + 2 Tokio (spawn/JoinHandle, mpsc/oneshot)
```

### Evaluation Metrics (`eval_pta.py`)

Each case is executed with `pn` flags:
`-m all --stop-after petrinet --dump-cir-json --dump-net-json --viz-pointsto --pta-k <k>`

| Dimension | Metric | Interpretation |
| --- | --- | --- |
| **Soundness (Recall)** | `must_alias` (`pass / total`), `indirect_recall` (`pass / total`) | Any failure (`UNSOUND_OR_MISS`) indicates a missed alias or unresolved indirect target. Enforced with `--strict-soundness`. |
| **Precision** | `must_not_alias` (`pass / total`), `indirect_spurious` | Failures (`IMPRECISE`) distinguish `pta_alloc_overlap` vs `type_param_fallback` vs `conservative_empty_pts`. |
| **Summary Classification** | `summary_probes` & `singleton_probes` (`pass / total`) | Loop and `Vec` elements must be tagged summary; outside singletons must stay non-summary. |
| **Graph & Timing Telemetry** | `total-locs`, `total-constraints`, `avg_pts_size`, `pta-build-us`, `pta-solve-us`, `pta-export-us` | Pure PTA microsecond breakdown decoupled from `cargo` / `rustc` startup time. |

---

## 2. Running & Comparing Optimizations

```powershell
# Windows PowerShell: run all 35 crates across k = 0, 1, 2 -> tmp/pta-results/results.json
.\bench\pta\run_pta_bench.ps1 --k 0,1,2 --strict-soundness

# Filter by category or case id
.\bench\pta\run_pta_bench.ps1 async-and-coroutines --k 0,1,2 --strict-soundness
.\bench\pta\run_pta_bench.ps1 soundness-edge-cases --k 1 --strict-soundness

# Save a baseline before optimizing src/memory/pta/, then diff against a new run
.\bench\pta\run_pta_bench.ps1 --k 0,1,2 --out-dir tmp\pta-before
# ... edit src/memory/pta/ ...
.\bench\pta\run_pta_bench.ps1 --k 0,1,2 --out-dir tmp\pta-after
python bench/pta/eval_pta.py compare --baseline tmp/pta-before/results.json --current tmp/pta-after/results.json

# Verify RoaringBitmap decoder unit self-test
python bench/pta/eval_pta.py self-test
```

```bash
# Linux / macOS
./bench/pta/run_pta_bench.sh --k 0,1,2 --strict-soundness
./bench/pta/run_pta_bench.sh async-and-coroutines --k 1 --strict-soundness --out-dir tmp/pta-async
python3 bench/pta/eval_pta.py compare --baseline tmp/pta-before/results.json --current tmp/pta-after/results.json
```

---

## 3. Empirical Results (`nightly-2026-11-30`, release `pn`)

### 3.1 Summary Across All 35 Crates (`k = 0, 1, 2`, 105 Runs, `--strict-soundness` 100% PASS)

| `k` | Exact Cases | Must-Alias (Recall) | Must-Not-Alias (Precision) | Summary Accuracy | Indirect Recall | Total Locs | Total Constraints | Pure PTA Build / Solve / Export |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `0` | `27 / 35` | `64 / 64` (`100%`) | `66 / 82` (`80.5%`) | `75 / 75` | `4 / 4` (`100%`) | `9,227` | `8,007` | `10.63 ms` / `3.41 ms` / `1.06 ms` (`15.10 ms`) |
| `1` | `34 / 35` | `64 / 64` (`100%`) | `80 / 82` (`97.6%`) | `75 / 75` | `4 / 4` (`100%`) | `11,604` | `10,207` | `11.17 ms` / `3.77 ms` / `1.06 ms` (`16.00 ms`) |
| `2` | `34 / 35` | `64 / 64` (`100%`) | `81 / 82` (`98.8%`) | `75 / 75` | `4 / 4` (`100%`) | `12,412` | `10,897` | `11.45 ms` / `3.97 ms` / `1.18 ms` (`16.60 ms`) |

Progression highlights (unthrottled pre-audit baseline -> current engine):
- **12 New Soundness & Async Benchmarks**: `0 / 12` EXACT on pre-audit baseline -> **`12 / 12` EXACT** at `k >= 1` (`31 / 31` `must_alias`, `33 / 33` `must_not_alias`, `33 / 33` `summary`).
- **Original 23 Crates (69 runs, `k = 0, 1, 2`, same unthrottled host clock)**: Pure PTA latency dropped from `118.55 ms` -> **`23.84 ms`** (**`-79.9%`**, **`4.97x` faster**; `k = 1` total locs `43,256` -> `4,754`, **`-89.0%`**), with `99 / 99` `must_alias` and `131 / 147` `must_not_alias` (`95.9%` at `k = 1`, `98.0%` at `k = 2`).
- **Source Breakdown of Speedup**:
  - **Enforcing `allows_def_for_cir` on PTA root seeding (`adapter.rs`)** eliminated 1,000+ unqueried stdlib/Tokio CGU mono items that were previously translated as disconnected islands (`hashmap-container-roundtrip`: `7,948 -> 107` locs, `5.51 ms -> 0.33 ms`, **`16.6x`**; `tokio-channel-arc-transfer` at `k = 0`: `32,906 -> 1,290` locs, unthrottled `40.28 ms -> 1.18 ms`, **`34.1x`**; `tokio-spawn-join-return-alias` at `k = 0`: `17,197 -> 795` locs, unthrottled `19.30 ms -> 0.94 ms`, **`20.5x`**).
  - **Algorithmic & data-structure optimizations** (direct pure-field `PlaceWalk`/`Rvalue::Ref` fast paths, prefix-trie `LocArena`, cached `CachedBodyAnalysis`, targeted incremental `Load`/`Store`/`Offset`, epoch-stamped online LCD, zero-copy `solve_in_place`, lazy `value_flow_succ`) cut user-code-heavy stress benchmarks by **`2.8x–3.3x`** (`dense-bipartite-solver-stress`: `3,062 -> 1,172` locs, `2.70 ms -> 0.97 ms`; `cyclic-alias-chain-stress`: `2,142 -> 664` locs, `1.73 ms -> 0.52 ms`).

### 3.2 Per-Case Matrix (`k = 0, 1, 2` Precision & `k = 1` Graph/Timing Telemetry)

| Case ID | Category | `k=0` | `k=1` | `k=2` | Locs (`k=1`) | Cons (`k=1`) | Avg PTS | Build / Solve / Export (`us`) |
| --- | --- | --- | --- | --- | ---: | ---: | ---: | --- |
| `disjoint-struct-fields` | `field-sensitivity` | `EXACT (2/2)` | `EXACT (2/2)` | `EXACT (2/2)` | 107 | 87 | 2.08 | `184 / 56 / 27` |
| `nested-struct-fields` | `field-sensitivity` | `EXACT (3/3)` | `EXACT (3/3)` | `EXACT (3/3)` | 157 | 130 | 2.01 | `226 / 64 / 24` |
| `tuple-and-enum-fields` | `field-sensitivity` | `EXACT (3/3)` | `EXACT (3/3)` | `EXACT (3/3)` | 191 | 164 | 2.02 | `235 / 61 / 27` |
| `deep-field-chain` | `field-sensitivity` | `EXACT (1/1)` | `EXACT (1/1)` | `EXACT (1/1)` | 196 | 170 | 1.82 | `250 / 82 / 26` |
| `k1-factory-callsites` | `context-sensitivity` | `IMP (0/1)` | `EXACT (1/1)` | `EXACT (1/1)` | 89 | 75 | 2.16 | `186 / 33 / 24` |
| `k2-nested-wrapper` | `context-sensitivity` | `IMP (0/1)` | `EXACT (1/1)` | `EXACT (1/1)` | 95 | 79 | 2.12 | `193 / 37 / 24` |
| `k1-identity-passthrough` | `context-sensitivity` | `IMP (0/2)` | `EXACT (2/2)` | `EXACT (2/2)` | 94 | 79 | 2.04 | `187 / 43 / 20` |
| `k1-shared-helper-ref` | `context-sensitivity` | `IMP (0/2)` | `EXACT (2/2)` | `EXACT (2/2)` | 152 | 137 | 1.26 | `173 / 42 / 30` |
| `arc-cross-thread-alias` | `ownership-and-flow` | `EXACT (2/2)` | `EXACT (2/2)` | `EXACT (2/2)` | 156 | 126 | 1.95 | `260 / 61 / 25` |
| `box-and-raw-ptr-flow` | `ownership-and-flow` | `EXACT (2/2)` | `EXACT (2/2)` | `EXACT (2/2)` | 75 | 62 | 1.04 | `156 / 34 / 32` |
| `result-option-unwrap-flow` | `ownership-and-flow` | `EXACT (2/2)` | `EXACT (2/2)` | `EXACT (2/2)` | 126 | 106 | 2.09 | `212 / 55 / 24` |
| `interior-mut-cell-refcell` | `ownership-and-flow` | `EXACT (4/4)` | `EXACT (4/4)` | `EXACT (4/4)` | 167 | 140 | 1.96 | `231 / 58 / 48` |
| `strong-update-reassign` | `ownership-and-flow` | `EXACT (3/3)` | `EXACT (3/3)` | `EXACT (3/3)` | 111 | 100 | 2.37 | `219 / 53 / 28` |
| `vec-container-summary` | `containers-and-summary` | `EXACT (2/2)` | `EXACT (2/2)` | `EXACT (2/2)` | 108 | 91 | 2.38 | `224 / 73 / 26` |
| `loop-alloc-summary` | `containers-and-summary` | `EXACT (1/1)` | `EXACT (1/1)` | `EXACT (1/1)` | 77 | 66 | 2.09 | `212 / 33 / 21` |
| `fixed-array-const-index` | `containers-and-summary` | `EXACT (1/1)` | `EXACT (1/1)` | `EXACT (1/1)` | 93 | 78 | 1.56 | `183 / 64 / 29` |
| `hashmap-container-roundtrip` | `containers-and-summary` | `EXACT (2/2)` | `EXACT (2/2)` | `EXACT (2/2)` | 107 | 88 | 2.14 | `248 / 63 / 22` |
| `fn-ptr-dispatch` | `indirect-calls` | `EXACT (3/3)` | `EXACT (3/3)` | `EXACT (3/3)` | 156 | 132 | 2.00 | `216 / 89 / 21` |
| `closure-in-struct` | `indirect-calls` | `EXACT (3/3)` | `EXACT (3/3)` | `EXACT (3/3)` | 158 | 130 | 2.16 | `257 / 68 / 20` |
| `dyn-trait-object-dispatch` | `indirect-calls` | `EXACT (2/2)` | `EXACT (2/2)` | `EXACT (2/2)` | 196 | 162 | 1.83 | `197 / 103 / 26` |
| `cyclic-alias-chain-stress` | `scalability` | `IMP (0/2)` | `EXACT (2/2)` | `EXACT (2/2)` | 664 | 595 | 1.55 | `372 / 128 / 21` |
| `wide-callgraph-k-cfa-stress` | `scalability` | `IMP (0/3)` | `IMP (1/3)` | `IMP (2/3)` | 307 | 265 | 1.73 | `279 / 83 / 25` |
| `dense-bipartite-solver-stress` | `scalability` | `IMP (0/2)` | `EXACT (2/2)` | `EXACT (2/2)` | 1,172 | 1,096 | 4.23 | `581 / 322 / 62` |
| `byval-arc-struct-and-fntrait` | `soundness-edge-cases` | `EXACT (3/3)` | `EXACT (3/3)` | `EXACT (3/3)` | 206 | 171 | 1.96 | `296 / 90 / 24` |
| `try-operator-and-vec-macro` | `soundness-edge-cases` | `EXACT (3/3)` | `EXACT (3/3)` | `EXACT (3/3)` | 219 | 181 | 2.03 | `383 / 105 / 38` |
| `mem-swap-take-and-atomic-cas` | `soundness-edge-cases` | `EXACT (3/3)` | `EXACT (3/3)` | `EXACT (3/3)` | 258 | 215 | 2.33 | `307 / 89 / 47` |
| `array-agg-const-vs-dyn-index` | `soundness-edge-cases` | `EXACT (3/3)` | `EXACT (3/3)` | `EXACT (3/3)` | 356 | 299 | 1.81 | `366 / 144 / 55` |
| `union-and-deep-depth-cap` | `soundness-edge-cases` | `EXACT (2/2)` | `EXACT (2/2)` | `EXACT (2/2)` | 437 | 382 | 1.80 | `348 / 84 / 47` |
| `async-fn-k1-callsites` | `async-and-coroutines` | `IMP (0/3)` | `EXACT (3/3)` | `EXACT (3/3)` | 814 | 732 | 1.66 | `509 / 229 / 25` |
| `async-cross-await-saved-locals` | `async-and-coroutines` | `EXACT (3/3)` | `EXACT (3/3)` | `EXACT (3/3)` | 517 | 466 | 1.36 | `422 / 131 / 23` |
| `async-return-value-and-try-op` | `async-and-coroutines` | `EXACT (1/1)` | `EXACT (1/1)` | `EXACT (1/1)` | 469 | 409 | 1.53 | `380 / 134 / 20` |
| `async-pin-box-dyn-future` | `async-and-coroutines` | `EXACT (3/3)` | `EXACT (3/3)` | `EXACT (3/3)` | 804 | 726 | 1.24 | `753 / 282 / 25` |
| `async-nested-combinator-and-thread-join` | `async-and-coroutines` | `EXACT (4/4)` | `EXACT (4/4)` | `EXACT (4/4)` | 472 | 408 | 1.63 | `406 / 135 / 45` |
| `tokio-spawn-join-return-alias` | `async-and-coroutines` | `EXACT (2/2)` | `EXACT (2/2)` | `EXACT (2/2)` | 1,008 | 941 | 2.22 | `627 / 330 / 32` |
| `tokio-channel-arc-transfer` | `async-and-coroutines` | `IMP (2/3)` | `EXACT (3/3)` | `EXACT (3/3)` | 1,290 | 1,119 | 1.54 | `889 / 315 / 49` |

---

## 4. Implemented PTA Architecture, Soundness Guarantees & Remaining Mathematical Bounds

1. **Core Soundness & Rust MIR Semantics**: Associative prefix truncation at `FIELD_DEPTH_CAP = 16` (`project(project(o, a), b) == project(o, a ++ b)`), union storage flattening & transparent `ManuallyDrop<T>` / `PinMacroHelper<T>` / `Box<T>.0` (`BoxDerefTransmute`) handling, prefix-inclusive aggregate param/return & projected-destination forwarding, `ShimKind::ClosureOnce` unwrapping, `Rvalue::{Reborrow, WrapUnsafeBinder, ThreadLocalRef}` and `AggregateKind::RawPtr` lowering, custom DST `Unsize` field offsets, and full stdlib `CallModel` coverage (`Try::branch`, `vec![]` `box_new_uninit`/`box_assume_init_into_vec_unsafe`, `mem::{swap, take}`, `ptr::{write*, copy*, replace}`, `AtomicPtr` / `Atomic<*mut T>` CAS & `fetch_update`, `Weak`, `OnceLock`/`LazyLock`, `RefCell::{replace, take, swap}`, `thread::spawn` / `tokio::spawn` / `JoinHandle`, and `std::sync::mpsc` / `tokio::sync::{mpsc, oneshot}` channels).
2. **Async Coroutine & Type-Erased `dyn Future` Semantics**: Canonical `CoroutineSavedLocal` (`COROUTINE_SAVED_FIELD_TAG | saved_local`) mapping in both `builder.rs` and `mir_utils.rs`, call-site-bound k-CFA closure/coroutine environment binding (`call_bound_closures` skipping context-insensitive Phase-2 merge), and wrapper virtual dispatch for `<Pin<Box<dyn Future>> as Future>::poll` / `<Box<dyn Future> as Future>::poll` / `<Pin<&mut dyn Future> as Future>::poll` feeding concrete coroutine targets back into `CallGraph`.
3. **Whole-Program Performance Engineering**: Strict `CrateExpansionPolicy::allows_def_for_cir` gating on PTA root seeding and indirect-call scanning, O(1) prefix-trie `LocArena::path_ext` (zero-alloc `extend_path`/`project`/`get_projected`), direct pure-field `PlaceWalk` / `store_value` / `Rvalue::Ref` fast paths, per-`Instance` `CachedBodyAnalysis` (`const_usize_locals` + `SsaPlan`), targeted incremental `Load`/`Store`/`Offset` firing in `SolverState`, zero-allocation epoch-stamped online LCD buffers, zero-copy `solve_in_place` across CallGraph+PTA rounds, lazy `OnceCell` `value_flow_succ`, incremental `unsize_sites` tracking, and selective k-CFA (pure-scalar tunneling + per-function context budget cap `MAX_CONTEXTS_PER_FUNC = 32`).
4. **Remaining Expected k-CFA Bound**: The sole remaining `IMPRECISE` case (`wide-callgraph-k-cfa-stress`: `0/3` at `k=0`, `1/3` at `k=1`, `2/3` at `k=2`) has a 3-level multi-caller fanout (`main -> layer_a -> layer_b -> leaf_alloc`, where every layer has `>= 2` static call sites), which mathematically requires `k >= 3` under pure call-site sensitivity.
