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

## 3. Empirical Results (`nightly-2026-11-30`, release `pn`)

### 3.1 Before vs. After 4-Phase PTA Optimization Across `k = 0, 1, 2` (69 Runs, 0 Errors)

**Before (Pre-Optimization Baseline)**

| `k` | Exact Cases | Must-Alias (Recall) | Must-Not-Alias (Precision) | Summary Accuracy | Indirect Recall | Avg PTS Size | Pure PTA Build / Solve / Export |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `0` | `11 / 23` | `30 / 33` | `30 / 49` (`61.2%`) | `42 / 42` | `2 / 4` | `1.484` | `41.13 ms` / `10.73 ms` / `1.48 ms` (`53.34 ms`) |
| `1` | `14 / 23` | `30 / 33` | `36 / 49` (`73.5%`) | `42 / 42` | `2 / 4` | `1.435` | `44.76 ms` / `12.71 ms` / `1.85 ms` (`59.32 ms`) |
| `2` | `15 / 23` | `30 / 33` | `38 / 49` (`77.6%`) | `42 / 42` | `2 / 4` | `1.472` | `44.30 ms` / `13.41 ms` / `1.94 ms` (`59.65 ms`) |

**After (Current Engine — `--strict-soundness` 100% PASS)**

| `k` | Exact Cases | Must-Alias (Recall) | Must-Not-Alias (Precision) | Summary Accuracy | Indirect Recall | Avg PTS Size | Pure PTA Build / Solve / Export |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `0` | `16 / 23` | `33 / 33` (`100%`) | `36 / 49` (`73.5%`) | `42 / 42` | `4 / 4` (`100%`) | `1.494` | `26.74 ms` / `9.67 ms` / `0.51 ms` (`36.93 ms`) |
| `1` | `22 / 23` | `33 / 33` (`100%`) | `47 / 49` (`95.9%`) | `42 / 42` | `4 / 4` (`100%`) | `1.386` | `26.60 ms` / `10.15 ms` / `0.54 ms` (`37.29 ms`) |
| `2` | `22 / 23` | `33 / 33` (`100%`) | `48 / 49` (`98.0%`) | `42 / 42` | `4 / 4` (`100%`) | `1.384` | `26.23 ms` / `9.97 ms` / `0.48 ms` (`36.68 ms`) |

Aggregate delta across all 69 runs (`k = 0, 1, 2`):
- **Must-Alias Recall**: `90 / 99` -> `99 / 99` (**100% soundness**, 0 misses)
- **Indirect / Virtual Recall**: `6 / 12` -> `12 / 12` (**100% recall**, 0 spurious targets)
- **Must-Not-Alias Precision**: `104 / 147` (`70.7%`) -> `131 / 147` (`89.1%`; `95.9%` at `k = 1`, `98.0%` at `k = 2`)
- **Pure PTA Latency**: `172.31 ms` -> `110.89 ms` (**`-35.6%`**, `1.55x` faster; `k = 2` `59.65 ms -> 36.68 ms`, **`1.63x`** faster; `export` **`3.44x`** faster)

### 3.2 Per-Case Matrix (`k = 0, 1, 2` Precision & `k = 1` Graph/Timing Telemetry)

| Case ID | Category | `k=0` | `k=1` | `k=2` | Locs (`k=1`) | Cons (`k=1`) | Avg PTS | Build / Solve / Export (`us`) |
| --- | --- | --- | --- | --- | ---: | ---: | ---: | --- |
| `disjoint-struct-fields` | `field-sensitivity` | `EXACT (2/2)` | `EXACT (2/2)` | `EXACT (2/2)` | 1,266 | 1,139 | 1.27 | `950 / 328 / 11` |
| `nested-struct-fields` | `field-sensitivity` | `EXACT (3/3)` | `EXACT (3/3)` | `EXACT (3/3)` | 1,343 | 1,203 | 1.29 | `853 / 303 / 14` |
| `tuple-and-enum-fields` | `field-sensitivity` | `EXACT (3/3)` | `EXACT (3/3)` | `EXACT (3/3)` | 1,378 | 1,244 | 1.30 | `916 / 308 / 17` |
| `deep-field-chain` | `field-sensitivity` | `EXACT (1/1)` | `EXACT (1/1)` | `EXACT (1/1)` | 1,420 | 1,268 | 1.23 | `952 / 542 / 12` |
| `k1-factory-callsites` | `context-sensitivity` | `IMP (0/1)` | `EXACT (1/1)` | `EXACT (1/1)` | 1,235 | 1,119 | 1.24 | `951 / 282 / 10` |
| `k2-nested-wrapper` | `context-sensitivity` | `IMP (0/1)` | `EXACT (1/1)` | `EXACT (1/1)` | 1,245 | 1,127 | 1.24 | `857 / 296 / 12` |
| `k1-identity-passthrough` | `context-sensitivity` | `IMP (0/2)` | `EXACT (2/2)` | `EXACT (2/2)` | 1,255 | 1,134 | 1.24 | `830 / 255 / 11` |
| `k1-shared-helper-ref` | `context-sensitivity` | `IMP (0/2)` | `EXACT (2/2)` | `EXACT (2/2)` | 1,037 | 952 | 1.18 | `739 / 313 / 16` |
| `arc-cross-thread-alias` | `ownership-and-flow` | `EXACT (2/2)` | `EXACT (2/2)` | `EXACT (2/2)` | 5,601 | 5,119 | 1.24 | `3001 / 1050 / 19` |
| `box-and-raw-ptr-flow` | `ownership-and-flow` | `EXACT (2/2)` | `EXACT (2/2)` | `EXACT (2/2)` | 420 | 374 | 1.19 | `366 / 151 / 18` |
| `result-option-unwrap-flow` | `ownership-and-flow` | `EXACT (2/2)` | `EXACT (2/2)` | `EXACT (2/2)` | 1,337 | 1,205 | 1.26 | `1100 / 314 / 15` |
| `interior-mut-cell-refcell` | `ownership-and-flow` | `EXACT (4/4)` | `EXACT (4/4)` | `EXACT (4/4)` | 1,542 | 1,395 | 1.26 | `948 / 330 / 26` |
| `strong-update-reassign` | `ownership-and-flow` | `EXACT (3/3)` | `EXACT (3/3)` | `EXACT (3/3)` | 1,209 | 1,098 | 1.30 | `968 / 301 / 13` |
| `vec-container-summary` | `containers-and-summary` | `EXACT (2/2)` | `EXACT (2/2)` | `EXACT (2/2)` | 2,317 | 2,092 | 1.20 | `1438 / 416 / 16` |
| `loop-alloc-summary` | `containers-and-summary` | `EXACT (1/1)` | `EXACT (1/1)` | `EXACT (1/1)` | 1,254 | 1,134 | 1.21 | `764 / 281 / 10` |
| `fixed-array-const-index` | `containers-and-summary` | `EXACT (1/1)` | `EXACT (1/1)` | `EXACT (1/1)` | 640 | 581 | 1.23 | `484 / 159 / 24` |
| `hashmap-container-roundtrip` | `containers-and-summary` | `EXACT (2/2)` | `EXACT (2/2)` | `EXACT (2/2)` | 7,948 | 7,894 | 1.16 | `3721 / 1499 / 17` |
| `fn-ptr-dispatch` | `indirect-calls` | `EXACT (3/3)` | `EXACT (3/3)` | `EXACT (3/3)` | 1,262 | 1,142 | 1.28 | `862 / 344 / 13` |
| `closure-in-struct` | `indirect-calls` | `EXACT (3/3)` | `EXACT (3/3)` | `EXACT (3/3)` | 1,320 | 1,186 | 1.30 | `858 / 280 / 15` |
| `dyn-trait-object-dispatch` | `indirect-calls` | `EXACT (2/2)` | `EXACT (2/2)` | `EXACT (2/2)` | 1,364 | 1,224 | 1.25 | `919 / 392 / 18` |
| `cyclic-alias-chain-stress` | `scalability` | `IMP (0/2)` | `EXACT (2/2)` | `EXACT (2/2)` | 2,142 | 2,000 | 1.33 | `1035 / 726 / 18` |
| `wide-callgraph-k-cfa-stress` | `scalability` | `IMP (0/3)` | `IMP (1/3)` | `IMP (2/3)` | 1,661 | 1,512 | 1.22 | `1048 / 453 / 22` |
| `dense-bipartite-solver-stress` | `scalability` | `IMP (0/2)` | `EXACT (2/2)` | `EXACT (2/2)` | 3,062 | 3,062 | 4.45 | `2041 / 824 / 192` |

---

## 4. Implemented PTA Optimizations & Remaining Mathematical Bounds

1. **Builder, Indexing & Caching (Phase 1)**: Interned `ContextId` (`AbstractLoc: Copy`), O(1) `(func, base)` `var_empty_index` in `LocArena`, pure-scalar & opaque-stdlib leaf pruning with `LeafFieldCache`, `ModelRegistry` match caching (`CallSig`), `loop_bbs_cache`, exact closure upvar counts, two-stage root seeding without redundant `Context::empty()` cloning, and incremental `extend_from_callgraph` without discarding built state.
2. **Soundness — Collections & Virtual Dispatch (Phase 2)**: Indexed element-slot (`H_container[*]`) models for `HashMap`, `BTreeMap`, `Vec`, `VecDeque`, slices, `Entry` APIs, and stdlib iterators (preserving exact reference indirection and outer-mutex isolation), plus `PointerCoercion::Unsize` + `InstanceKind::Virtual` trait-object dispatch with trait/const/HRTB/supertrait compatibility filtering, promoted/ZST `&dyn Trait` materialization, bounded CallGraph+PTA fixed-point expansion, and deferred virtual fallbacks.
3. **Solver Kernel & Incremental Solving (Phase 3)**: Adaptive `PtsSet` (zero-allocation inline sorted `SmallVec<[LocId; 4]>` upgrading to `RoaringBitmap` for dense hubs), delta/difference propagation, offline iterative Tarjan SCC cycle collapse with topological wave seeding, online Lazy Cycle Detection (LCD) for dynamic Load/Store cycles, and persistent incremental `SolverState` across indirect/virtual-call rounds.
4. **Precision Upgrades (Phase 4)**: Recursion-preserving k-CFA + single-callsite context tunneling (`KCallSite::extend_for_callee`), element-precise `ProjElem::ConstIndex` for bounded fixed-size arrays with sound dynamic `ProjElem::Index` wildcard watchers, `FIELD_DEPTH_CAP = 16` / `FLATTEN_DEPTH = 12`, and intra-procedural SSA renaming for non-address-taken multi-def `Ref`/`RawPtr` locals.
5. **Remaining Expected k-CFA Bound**: The sole remaining `IMPRECISE` case (`wide-callgraph-k-cfa-stress`: `0/3` at `k=0`, `1/3` at `k=1`, `2/3` at `k=2`) has a 3-level multi-caller fanout (`main -> layer_a -> layer_b -> leaf_alloc`, where every layer has `>= 2` static call sites), which mathematically requires `k >= 3` under pure call-site sensitivity.
