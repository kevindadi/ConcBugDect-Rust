# Pointer Analysis (PTA) Benchmark Suite (`bench/pta/`)

This directory contains a dedicated, standalone, zero-dependency (pure `std`) benchmark suite of **23 executable Rust crates** designed to evaluate, stress-test, and guide optimization of ConcBugDect-Rust's whole-program k-CFA pointer analysis (`src/memory/pta/`).

Every crate has an executable `fn main()` entry point and uses `#[inline(never)]` probe functions (`probe_*`) so ground-truth alias pairs, summary classifications, and indirect-call targets are verified directly against exported `cir.json` (`PointsToIndex`), `diag.json` (`DiagnosticSnapshot`), and `points_to_report.txt` — completely independent of brittle MIR local numbering.

---

## 1. Layout & Categories (23 Crates)

```text
bench/pta/
├── catalog.toml                    # Ground-truth manifest (must_alias, must_not_alias, summary, indirect_calls)
├── eval_pta.py                     # RoaringBitmap CIR/PTA evaluator (`eval`, `summarize`, `compare`, `self-test`)
├── run_pta_bench.ps1               # Windows PowerShell runner across --k 0,1,2
├── run_pta_bench.sh                # Linux / macOS bash runner across --k 0,1,2
├── field-sensitivity/              # 4 crates: struct fields, nested fields, tuples/enums, depth > FIELD_DEPTH_CAP
├── context-sensitivity/            # 4 crates: 1-CFA factory, 2-CFA nested wrapper, passthrough & getter helpers
├── ownership-and-flow/             # 5 crates: Arc/thread closures, Box/raw ptr, Result/Option, Cell/RefCell, strong update
├── containers-and-summary/         # 4 crates: Vec summary, loop summary, constant array index, HashMap round-trip
├── indirect-calls/                 # 3 crates: fn pointers, closures in structs, &dyn Trait virtual dispatch
└── scalability/                    # 3 crates: cyclic rotation + 12-hop chain, 3-level k-CFA fanout, dense butterfly mesh
```

### Evaluation Metrics (`eval_pta.py`)

Each case is executed with `pn` flags:
`-m all --stop-after petrinet --dump-cir-json --dump-net-json --viz-pointsto --pta-k <k>`

| Dimension | Metric | Interpretation |
| --- | --- | --- |
| **Soundness (Recall)** | `must_alias` (`pass / total`), `indirect_recall` (`pass / total`) | Any failure (`UNSOUND_OR_MISS`) indicates a missed alias or unresolved indirect target. |
| **Precision** | `must_not_alias` (`pass / total`), `indirect_spurious` | Failures (`IMPRECISE`) distinguish `pta_alloc_overlap` vs `type_param_fallback` vs `conservative_empty_pts`. |
| **Summary Classification** | `summary_probes` & `singleton_probes` (`pass / total`) | Loop and `Vec` elements must be tagged summary; outside singletons must stay non-summary. |
| **Graph & Timing Telemetry** | `total-locs`, `total-constraints`, `avg_pts_size`, `pta-build-us`, `pta-solve-us`, `pta-export-us` | Pure PTA microsecond breakdown decoupled from `cargo` / `rustc` startup time. |

---

## 2. Running & Comparing Optimizations

```powershell
# Windows PowerShell: run all 23 crates across k = 0, 1, 2 -> tmp/pta-results/results.json
.\bench\pta\run_pta_bench.ps1 --k 0,1,2

# Filter by category or case id
.\bench\pta\run_pta_bench.ps1 context-sensitivity --k 0,1,2
.\bench\pta\run_pta_bench.ps1 scalability --k 0,1,2 --out-dir tmp\pta-after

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
./bench/pta/run_pta_bench.sh --k 0,1,2
./bench/pta/run_pta_bench.sh indirect-calls --k 1 --out-dir tmp/pta-indirect
python3 bench/pta/eval_pta.py compare --baseline tmp/pta-before/results.json --current tmp/pta-after/results.json
```

---

## 3. Empirical Baseline (`nightly-2026-11-30`, release `pn`)

### 3.1 Aggregate Summary Across `k = 0, 1, 2` (69 Runs, 0 Errors)

| `k` | Exact Cases | Must-Alias (Recall) | Must-Not-Alias (Precision) | Summary Accuracy | Indirect Recall | Avg PTS Size | Pure PTA Build / Solve / Export |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `0` | `11 / 23` | `30 / 33` | `30 / 49` (`61.2%`) | `42 / 42` | `2 / 4` | `1.484` | `41.85 ms` / `11.78 ms` / `1.44 ms` (`55.07 ms`) |
| `1` | `14 / 23` | `30 / 33` | `36 / 49` (`73.5%`) | `42 / 42` | `2 / 4` | `1.435` | `48.79 ms` / `12.91 ms` / `1.88 ms` (`63.58 ms`) |
| `2` | `15 / 23` | `30 / 33` | `38 / 49` (`77.6%`) | `42 / 42` | `2 / 4` | `1.472` | `46.89 ms` / `14.78 ms` / `2.15 ms` (`63.82 ms`) |

### 3.2 Per-Case Baseline Matrix (`k = 0, 1, 2` Precision & `k = 1` Graph/Timing Telemetry)

| Case ID | Category | `k=0` | `k=1` | `k=2` | Locs (`k=1`) | Cons (`k=1`) | Avg PTS | Build / Solve / Export (`us`) |
| --- | --- | --- | --- | --- | ---: | ---: | ---: | --- |
| `disjoint-struct-fields` | `field-sensitivity` | `EXACT (2/2)` | `EXACT (2/2)` | `EXACT (2/2)` | 1,691 | 1,410 | 1.25 | `1818 / 359 / 36` |
| `nested-struct-fields` | `field-sensitivity` | `EXACT (3/3)` | `EXACT (3/3)` | `EXACT (3/3)` | 1,965 | 1,616 | 1.26 | `1542 / 408 / 57` |
| `tuple-and-enum-fields` | `field-sensitivity` | `EXACT (3/3)` | `EXACT (3/3)` | `EXACT (3/3)` | 1,865 | 1,553 | 1.26 | `1476 / 403 / 61` |
| `deep-field-chain` | `field-sensitivity` | `IMP (0/1)` | `IMP (0/1)` | `IMP (0/1)` | 1,717 | 1,470 | 1.19 | `1408 / 321 / 46` |
| `k1-factory-callsites` | `context-sensitivity` | `IMP (0/1)` | `EXACT (1/1)` | `EXACT (1/1)` | 1,603 | 1,338 | 1.22 | `1326 / 327 / 38` |
| `k2-nested-wrapper` | `context-sensitivity` | `IMP (0/1)` | `IMP (0/1)` | `EXACT (1/1)` | 1,587 | 1,332 | 1.22 | `1355 / 291 / 41` |
| `k1-identity-passthrough` | `context-sensitivity` | `IMP (0/2)` | `EXACT (2/2)` | `EXACT (2/2)` | 1,596 | 1,338 | 1.22 | `1438 / 349 / 37` |
| `k1-shared-helper-ref` | `context-sensitivity` | `IMP (0/2)` | `EXACT (2/2)` | `EXACT (2/2)` | 1,387 | 1,177 | 1.16 | `1328 / 306 / 67` |
| `arc-cross-thread-alias` | `ownership-and-flow` | `EXACT (2/2)` | `EXACT (2/2)` | `EXACT (2/2)` | 7,073 | 6,232 | 1.19 | `5886 / 1327 / 200` |
| `box-and-raw-ptr-flow` | `ownership-and-flow` | `EXACT (2/2)` | `EXACT (2/2)` | `EXACT (2/2)` | 516 | 431 | 1.17 | `563 / 125 / 25` |
| `result-option-unwrap-flow` | `ownership-and-flow` | `EXACT (2/2)` | `EXACT (2/2)` | `EXACT (2/2)` | 1,724 | 1,444 | 1.23 | `1834 / 361 / 51` |
| `interior-mut-cell-refcell` | `ownership-and-flow` | `EXACT (4/4)` | `EXACT (4/4)` | `EXACT (4/4)` | 1,915 | 1,629 | 1.24 | `1780 / 357 / 115` |
| `strong-update-reassign` | `ownership-and-flow` | `IMP (0/3)` | `IMP (0/3)` | `IMP (0/3)` | 1,576 | 1,321 | 1.35 | `1701 / 367 / 50` |
| `vec-container-summary` | `containers-and-summary` | `EXACT (2/2)` | `EXACT (2/2)` | `EXACT (2/2)` | 2,668 | 2,293 | 1.18 | `4448 / 911 / 71` |
| `loop-alloc-summary` | `containers-and-summary` | `EXACT (1/1)` | `EXACT (1/1)` | `EXACT (1/1)` | 1,555 | 1,302 | 1.19 | `1385 / 314 / 26` |
| `fixed-array-const-index` | `containers-and-summary` | `IMP (0/1)` | `IMP (0/1)` | `IMP (0/1)` | 912 | 757 | 1.28 | `877 / 202 / 27` |
| `hashmap-container-roundtrip` | `containers-and-summary` | `MISS (2/2)` | `MISS (2/2)` | `MISS (2/2)` | 8,626 | 8,193 | 1.14 | `6848 / 1704 / 155` |
| `fn-ptr-dispatch` | `indirect-calls` | `EXACT (3/3)` | `EXACT (3/3)` | `EXACT (3/3)` | 1,597 | 1,335 | 1.26 | `1139 / 609 / 54` |
| `closure-in-struct` | `indirect-calls` | `EXACT (3/3)` | `EXACT (3/3)` | `EXACT (3/3)` | 1,907 | 1,569 | 1.27 | `1405 / 315 / 56` |
| `dyn-trait-object-dispatch` | `indirect-calls` | `MISS (1/2)` | `MISS (1/2)` | `MISS (1/2)` | 1,675 | 1,401 | 1.18 | `1403 / 312 / 62` |
| `cyclic-alias-chain-stress` | `scalability` | `IMP (0/2)` | `IMP (0/2)` | `IMP (0/2)` | 2,641 | 2,356 | 1.48 | `1924 / 615 / 79` |
| `wide-callgraph-k-cfa-stress` | `scalability` | `IMP (0/3)` | `IMP (1/3)` | `IMP (2/3)` | 2,195 | 1,873 | 1.19 | `2091 / 432 / 56` |
| `dense-bipartite-solver-stress` | `scalability` | `IMP (0/2)` | `IMP (0/2)` | `IMP (0/2)` | 4,923 | 4,482 | 5.89 | `3816 / 2199 / 469` |

---

## 4. Concrete Optimization Targets Highlighted by Baseline

1. **Soundness — Stdlib Map Models (`hashmap-container-roundtrip`)**: `HashMap::insert` / `HashMap::get` lack dedicated `CallModel`s in `src/memory/pta/model/`, causing `probe_inserted` and `probe_fetched` to be reported disjoint (`0/1` must-alias).
2. **Soundness — Trait-Object Virtual Dispatch (`dyn-trait-object-dispatch`)**: `Unsize` coercions and `InstanceKind::Virtual` calls are not yet resolved to concrete `impl` methods (`0/2` indirect calls, `0/2` must-alias, and `type_param_fallback` false aliasing between `probe_a_virtual` and `probe_b_virtual`).
3. **Precision — Deep Call Chains & Recursion (`k2-nested-wrapper`, `wide-callgraph-k-cfa-stress`, `cyclic-alias-chain-stress`, `dense-bipartite-solver-stress`)**: Fixed call-site sensitivity (`k = 1` or `k = 2`) loses caller identity across 12-hop passthrough chains and recursive self-calls (`butterfly_round`). Receiver/object sensitivity, recursion-aware context policies, or selective context sensitivity address these directly.
4. **Precision — Constant Array Indexing (`fixed-array-const-index`)**: `ProjElem::Index` merges `arr[0]` and `arr[1]`.
5. **Precision — Field Depth Cap (`deep-field-chain`)**: Depth-10 nested structs exceed `FIELD_DEPTH_CAP = 8` in `src/memory/pta/loc.rs`.
6. **Precision — Flow Sensitivity (`strong-update-reassign`)**: Flow-insensitive Andersen merges `r = &m1; ...; r = &m2;`.
7. **Performance — Builder, Solver, and Export Scaling**:
   - **Builder (`~77%` of PTA time)**: `PtaAliasAnalysis::build` seeds every call-graph node under `Context::empty()` alongside k-CFA contexts, duplicating bodies and inflating `LocArena`.
   - **Solver (`~20%` of PTA time, `2.2 ms` on `dense-bipartite-solver-stress`)**: `Solver::solve` uses `FxHashSet<LocId>` with full-set re-propagation and no SCC cycle elimination or delta propagation.
   - **Export (`0.47 ms` on `dense-bipartite-solver-stress`)**: `var_nodes` and `collapsed_receiver_points_to` linearly scan `LocArena::iter_locs()` per `AliasKey` instead of indexing by `(func, base)`.
