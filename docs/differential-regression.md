# Differential Regression Reference

> Language: **English** | [简体中文](zh-CN/differential-regression.md)

This document is the canonical differential regression baseline comparing ConcBugDect-Rust **before UniPN integration** (`20d5f16`) against the **current consolidated `pn-backend` + UniPN v0.5.0 (`1c238a8`) engine** on branch `fix/diff-regression-once-lp-and-docs` (based on `a2aa23f`), including the two regression/performance fixes landed alongside this baseline (`Once::call_once` initializer call-graph edge and sparse large-net state-equation LP).

All measurements were collected on `nightly-2026-11-30` (Windows, release `pn.exe`, `--strict-soundness` on PTA).

---

## 1. Executive Scorecard

| Suite | Pre-UniPN Baseline (`20d5f16`) | Current (`pn-backend` + UniPN v0.5.0 + fixes) | Verdict |
| --- | --- | --- | --- |
| **Cargo test suites** (`pn-backend`, `--lib`, `mir_to_net`, `regression`) | N/A (6-crate workspace) | **311 / 311 pass** (`0` warnings): `pn-backend` 172 unit + 9 `adapter` + 4 `snapshots`; driver 113 `--lib` + 8 `mir_to_net` + 5 `regression` | PASS (`+1` `once-reentrant-zero-capture-deadlock-bug`, `+1` sparse LP unit test) |
| **Core concurrency benchmarks** (`bench/{deadlock,data-race,atomic-violation,tokio-async,workspace-deadlock}`) | **47 / 47** (`0` failures, `0` truncations) | **47 / 47 exact match** in bug count, rule set, and truncation (`0` diffs vs `20d5f16`) | **PASS (0 regressions)** |
| **Real-world bugs — Core tier** (`bench/real-bugs/`, 31 binary drivers) | `24` `DETECTED_CLEAN`, `2` `DETECTED_NOISY`, `1` `DETECTED_WRONG_SITE`, `4` `MISSED` (`26/31` expected-rule hits) | `24` `DETECTED_CLEAN`, `2` `DETECTED_NOISY`, `1` `DETECTED_WRONG_SITE`, `4` `MISSED` (`26/31` expected-rule hits) | **PASS** (`+1` recovered `lazy-static-issue95`; `-1` intentional `tikv-issue4686` unwind removal) |
| **Real-world bugs — Stretch tier** (`bench/real-bugs/`, 8 binary drivers) | `2` `DETECTED_CLEAN`, `3` `DETECTED_WRONG_SITE`, `1` `DETECTED_OTHER`, `1` `MISSED`, `1` `TIMEOUT` | `2` `DETECTED_CLEAN`, `4` `DETECTED_WRONG_SITE`, `1` `DETECTED_OTHER`, `1` `MISSED`, **`0` `TIMEOUT`** | **IMPROVED** (`tokio-rustsec-2021-0124` no longer times out) |
| **PTA benchmark suite** (`bench/pta/`, 35 crates, `k=0,1,2`) | Untouched in `pn-backend` migration | `k=0`: `27/35` `EXACT`; `k=1`: **`34/35` `EXACT`** (`64/64` must-alias, `80/82` `97.6%` must-not-alias, `75/75` summary, `4/4` indirect); `k=2`: **`34/35` `EXACT`** (`81/82` `98.8%`) | **PASS (100% parity post-fix at `k=1`)** |

---

## 2. Root-Cause Audit of Observed Deltas

| Case | Delta (`20d5f16` → Current) | Root Cause & Disposition |
| --- | --- | --- |
| `tikv-issue4686` (`FN-F2`, real-bugs core) | `DETECTED_CLEAN` (`1`, `PN001`) → `MISSED` (`0`) | **Intentional scope change (`2d6d80c`)**: MIR `unwind`, `panic`, and `cleanup` blocks are strictly pruned during MIR→CIR lowering so LPN semantics align with UniPN. `UnwindFlusher::drop` re-acquires the lock exclusively on panic unwind (the normal path calls `std::mem::forget(flusher)`). |
| `lazy-static-issue95` (`FN-M2`, real-bugs core) | `MISSED` (`0`) → `DETECTED_CLEAN` (`2`, `PN001,PN003`) | **Fixed pre-existing bug**: `CallSiteCollector::visit_terminator` (`src/frontend/callgraph.rs`) omitted `args[1]` for `Once::call_once` / `OnceLock::get_or_init`, so zero-capturing initializer closures (`Operand::Constant` with no `LocalDecl`) were pruned by `compute_reachable_instances`. Guarded by `once-reentrant-zero-capture-deadlock-bug` in `tests/regression.rs`. |
| `tokio-rustsec-2021-0124` (real-bugs stretch) | `TIMEOUT` (`180,095 ms`) → `DETECTED_WRONG_SITE` (`119`, `7,393 ms`, `9,300` states, untruncated) | **Fixed LP blowup**: `unipn::check_net_state_equation_reachability` rebuilds dense `P × T` incidence (`2286 × 2120` per call), and `count_algebraic_race_free_pairs` queried it uncached across ~2,000 `SharedMem` pairs. Added a sparse `LinearProgram` path above `256` places in `StateEquationPruner` (`crates/pn-backend/src/check/algebraic.rs`), memoized pairs, and gated LP fallback for the telemetry counter to `<= 256` places (`crates/pn-backend/src/check/detectors.rs`). |
| `tikv-wrapper` (core bench) | `1` (`PN001`) → `1` (`PN001`) *(vs `2`, `PN001,PN004` in older `bench/README.md`)* | **No UniPN regression**: identical to pre-UniPN `20d5f16`; the change from pre-audit `1b8b6cf` occurred earlier in `28fd54b`/`4d7fd9e` (before UniPN integration). |
| `crossbeam-channel-451`, `crossbeam-deque-rustsec-2021-0093`, `oneshot-rustsec-2026-0005` | Same status & rule sets (`29→42`, `32→40`, `16→9` findings) | **Unwind pruning effect (`2d6d80c`)**: removing unwind/cleanup subnets reduced place/transition counts (`1449/1645→1151/1239`, `230/258→191/212`, `272/295→199/189`), shifting explored interleavings under the `50,000` state cap (or complete graph for `oneshot`). |

---

## 3. Core Concurrency & Verification Benchmarks (47 Crates)

Exact comparison of `20d5f16` vs current (`pn-backend` + UniPN v0.5.0 + fixes). All 47 runs finished with `truncated = false` and `0` failures.

| Category | Benchmark | Mode | `20d5f16` Bugs / Rules | Current Bugs / Rules | `20d5f16` `P/T/S` | Current `P/T/S` | `PInv` (`20d5f16`→Cur) | Verdict |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `deadlock` | `async-deadlock` | `deadlock` | `3` / `PN001,PN003` | `3` / `PN001,PN003` | `76/72/688` | `69/66/688` | `8→7` | MATCH |
| `deadlock` | `async-no-deadlock` | `deadlock` | `0` / `-` | `0` / `-` | `69/66/391` | `62/60/391` | `7→6` | MATCH |
| `deadlock` | `call-no-deadlock` | `deadlock` | `0` / `-` | `0` / `-` | `51/63/41` | `20/17/17` | `5→4` | MATCH |
| `deadlock` | `condvar-closure` | `deadlock` | `16` / `PN001,PN003,PN005` | `16` / `PN001,PN003,PN005` | `264/257/765` | `199/172/567` | `0→0` | MATCH |
| `deadlock` | `condvar-struct` | `deadlock` | `16` / `PN001,PN003,PN005` | `16` / `PN001,PN003,PN005` | `311/295/1109` | `248/212/871` | `0→0` | MATCH |
| `deadlock` | `conflict` | `deadlock` | `4` / `PN001,PN003` | `4` / `PN001,PN003` | `71/59/2504` | `61/50/2504` | `18→17` | MATCH |
| `deadlock` | `conflict-inter` | `deadlock` | `3` / `PN001,PN003` | `3` / `PN001,PN003` | `31/26/79` | `30/26/79` | `9→8` | MATCH |
| `deadlock` | `correlated-enum-cegar-ok` | `deadlock` | `0` / `-` | `0` / `-` | `60/67/449` | `53/60/449` | `9→8` | MATCH |
| `deadlock` | `correlated-flag-no-deadlock` | `deadlock` | `0` / `-` | `0` / `-` | `45/46/186` | `38/39/186` | `6→5` | MATCH |
| `deadlock` | `custom-drop-lock-deadlock` | `deadlock` | `1` / `PN001` | `1` / `PN001` | `18/14/7` | `15/12/7` | `5→4` | MATCH |
| `deadlock` | `fn-ptr-indirect-deadlock` | `deadlock` | `1` / `PN001` | `1` / `PN001` | `26/22/15` | `21/18/15` | `9→8` | MATCH |
| `deadlock` | `inter` | `deadlock` | `6` / `PN001,PN004` | `6` / `PN001,PN004` | `136/131/30` | `133/129/30` | `36→35` | MATCH |
| `deadlock` | `intra` | `deadlock` | `8` / `PN001,PN004` | `8` / `PN001,PN004` | `61/55/41` | `53/48/41` | `15→14` | MATCH |
| `deadlock` | `invalid-free` | `deadlock` | `0` / `-` | `0` / `-` | `4/2/3` | `3/2/3` | `2→1` | MATCH |
| `deadlock` | `issue71` | `deadlock` | `3` / `PN001,PN003` | `3` / `PN001,PN003` | `38/38/57` | `21/17/50` | `8→6` | MATCH |
| `deadlock` | `lock-closure` | `deadlock` | `3` / `PN001,PN003` | `3` / `PN001,PN003` | `88/89/139` | `56/46/119` | `19→16` | MATCH |
| `deadlock` | `panic` | `deadlock` | `0` / `-` | `0` / `-` | `24/19/6` | `8/6/7` | `9→2` | MATCH |
| `deadlock` | `recursive-no-deadlock` | `deadlock` | `0` / `-` | `0` / `-` | `16/13/13` | `15/13/13` | `3→2` | MATCH |
| `deadlock` | `shared-helper-summary-ok` | `deadlock` | `0` / `-` | `0` / `-` | `21/16/51` | `20/16/51` | `5→4` | MATCH |
| `deadlock` | `static-ref` | `deadlock` | `2` / `PN001,PN004` | `2` / `PN001,PN004` | `30/24/29` | `27/22/29` | `6→5` | MATCH |
| `deadlock` | `tikv-wrapper` | `deadlock` | `1` / `PN001` | `1` / `PN001` | `36/29/23` | `32/26/23` | `15→14` | MATCH |
| `deadlock` | `vec-mutex-shards-ok` | `deadlock` | `0` / `-` | `0` / `-` | `14/11/9` | `10/8/9` | `2→1` | MATCH |
| `deadlock` | `wait-lock-no-deadlock` | `deadlock` | `0` / `-` | `0` / `-` | `8/5/6` | `7/5/6` | `3→2` | MATCH |
| `data-race` | `unsafe-read-read-ok` | `datarace` | `0` / `-` | `0` / `-` | `16/12/28` | `15/12/28` | `4→3` | MATCH |
| `data-race` | `unsafe-write-read` | `datarace` | `1` / `PN010` | `1` / `PN010` | `16/12/28` | `15/12/28` | `4→3` | MATCH |
| `data-race` | `unsafe-write-write` | `datarace` | `1` / `PN010` | `1` / `PN010` | `16/12/28` | `15/12/28` | `4→3` | MATCH |
| `atomic-violation` | `av1-load-store-store` | `atomic` | `1` / `PN020` | `1` / `PN020` | `20/14/34` | `19/14/34` | `6→5` | MATCH |
| `atomic-violation` | `av2-store-store-load` | `atomic` | `1` / `PN020` | `1` / `PN020` | `20/14/34` | `19/14/34` | `6→5` | MATCH |
| `atomic-violation` | `av3-load-store-load` | `atomic` | `1` / `PN020` | `1` / `PN020` | `20/14/34` | `19/14/34` | `6→5` | MATCH |
| `atomic-violation` | `weak-mp-relaxed` | `atomic` | `1` / `PN020` | `1` / `PN020` | `24/17/51` | `23/17/51` | `8→7` | MATCH |
| `tokio-async` | `cross-domain-thread-task-deadlock` | `all` | `3` / `PN001,PN003` | `3` / `PN001,PN003` | `76/81/413` | `44/37/112` | `9→8` | MATCH |
| `tokio-async` | `cross-domain-thread-task-ok` | `all` | `0` / `-` | `0` / `-` | `76/81/381` | `44/37/104` | `10→8` | MATCH |
| `tokio-async` | `tokio-blocking-sleep-in-async` | `all` | `1` / `PN043` | `1` / `PN043` | `13/9/8` | `12/9/8` | `4→3` | MATCH |
| `tokio-async` | `tokio-loop-bounded-mpsc-deadlock` | `all` | `1` / `PN001` | `1` / `PN001` | `29/26/31` | `28/26/31` | `5→4` | MATCH |
| `tokio-async` | `tokio-mpsc-bounded-deadlock` | `all` | `2` / `PN001,PN003` | `2` / `PN001,PN003` | `50/47/26` | `49/47/26` | `7→6` | MATCH |
| `tokio-async` | `tokio-mutex-deadlock` | `all` | `3` / `PN001,PN003` | `3` / `PN001,PN003` | `123/132/600` | `106/116/600` | `10→9` | MATCH |
| `tokio-async` | `tokio-mutex-ok` | `all` | `0` / `-` | `0` / `-` | `109/116/337` | `94/102/337` | `10→9` | MATCH |
| `tokio-async` | `tokio-notify-lost-wakeup` | `all` | `2` / `PN001,PN005` | `2` / `PN001,PN005` | `70/74/99` | `69/74/99` | `8→7` | MATCH |
| `tokio-async` | `tokio-orphan-sender-hang` | `all` | `3` / `PN001,PN005,PN044` | `3` / `PN001,PN005,PN044` | `53/51/45` | `52/51/45` | `7→6` | MATCH |
| `tokio-async` | `tokio-rwlock-writer-sandwich-deadlock` | `all` | `3` / `PN001,PN003` | `3` / `PN001,PN003` | `88/84/860` | `82/79/860` | `7→6` | MATCH |
| `tokio-async` | `tokio-select-branch-deadlock` | `all` | `3` / `PN001,PN003` | `3` / `PN001,PN003` | `193/198/1474` | `156/163/1474` | `9→8` | MATCH |
| `tokio-async` | `tokio-select-cancel-release-ok` | `all` | `0` / `-` | `0` / `-` | `159/170/347` | `120/125/337` | `9→7` | MATCH |
| `tokio-async` | `tokio-select-cancel-unsafe` | `all` | `1` / `PN042` | `1` / `PN042` | `119/118/186` | `102/103/186` | `10→8` | MATCH |
| `tokio-async` | `tokio-sync-lock-across-await` | `all` | `1` / `PN040` | `1` / `PN040` | `39/34/34` | `35/31/34` | `7→6` | MATCH |
| `tokio-async` | `tokio-timer-order-deadlock` | `all --timer-order` | `3` / `PN001,PN003` | `3` / `PN001,PN003` | `128/134/1107` | `108/113/1107` | `6→7` | MATCH |
| `tokio-async` | `tokio-timer-order-ok` | `all --timer-order` | `0` / `-` | `0` / `-` | `118/124/452` | `99/104/452` | `6→7` | MATCH |
| `workspace-deadlock` | `workspace-deadlock` | `deadlock` | `3` / `PN001,PN003` | `3` / `PN001,PN003` | `33/26/99` | `32/26/99` | `9→8` | MATCH |

---

## 4. Real-World Concurrency Bugs (39 Binary Drivers)

Executed via `bench/real-bugs/run_real_bugs.ps1` with `--timeout 180` and strict target-symbol SARIF evaluation (`eval_sarif.py`).

| Case ID | Tier | Category | Mode | Expected | `20d5f16` Status / Bugs / Rules | Current Status / Bugs / Rules | `P/T/S` (`20d5f16`→Cur) | Trunc | Verdict |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `openethereum-pr289` | `core` | `double-lock` | `deadlock` | `PN004` | `DETECTED_CLEAN` / `2` / `PN001,PN004` | `DETECTED_CLEAN` / `2` / `PN001,PN004` | `42/41/41→37/37/41` | `false` | MATCH |
| `winit-pr1579` | `core` | `double-lock` | `deadlock` | `PN004` | `DETECTED_CLEAN` / `2` / `PN001,PN004` | `DETECTED_CLEAN` / `2` / `PN001,PN004` | `17/14/13→16/14/13` | `false` | MATCH |
| `qdrant-issue724` | `core` | `double-lock` | `deadlock` | `PN001` | `DETECTED_CLEAN` / `2` / `PN001,PN003` | `DETECTED_CLEAN` / `2` / `PN001,PN003` | `38/30/107→35/28/107` | `false` | MATCH |
| `grin-pr3337` | `core` | `double-lock` | `deadlock` | `PN001` | `DETECTED_CLEAN` / `2` / `PN001,PN003` | `DETECTED_CLEAN` / `2` / `PN001,PN003` | `30/23/73→29/23/73` | `false` | MATCH |
| `teaclave-pr269` | `core` | `double-lock` | `deadlock` | `PN001` | `DETECTED_CLEAN` / `2` / `PN001,PN003` | `DETECTED_CLEAN` / `2` / `PN001,PN003` | `54/56/273→30/24/79` | `false` | MATCH |
| `lighthouse-pr1241` | `core` | `double-lock` | `deadlock` | `PN001` | `DETECTED_CLEAN` / `2` / `PN001,PN003` | `DETECTED_CLEAN` / `2` / `PN001,PN003` | `27/21/69→24/19/69` | `false` | MATCH |
| `parity-ethereum-pr11764` | `core` | `conflict-lock` | `deadlock` | `PN001` | `DETECTED_CLEAN` / `3` / `PN001,PN003` | `DETECTED_CLEAN` / `3` / `PN001,PN003` | `30/22/95→29/22/95` | `false` | MATCH |
| `grin-pr3340` | `core` | `conflict-lock` | `deadlock` | `PN001` | `DETECTED_CLEAN` / `3` / `PN001,PN003` | `DETECTED_CLEAN` / `3` / `PN001,PN003` | `37/29/109→36/29/109` | `false` | MATCH |
| `solana-pr10466` | `core` | `conflict-lock` | `deadlock` | `PN001` | `DETECTED_CLEAN` / `3` / `PN001,PN003` | `DETECTED_CLEAN` / `3` / `PN001,PN003` | `59/46/191→48/37/151` | `false` | MATCH |
| `crossbeam-channel-451` | `core` | `atomicity-violation` | `atomic` | `PN020` | `DETECTED_WRONG_SITE` / `29` / `PN020` | `DETECTED_WRONG_SITE` / `42` / `PN020` | `1449/1645/50000→1151/1239/50000` | `true` | SAME STATUS/RULES |
| `rand-911` | `core` | `atomicity-violation` | `atomic` | `PN020` | `MISSED` / `0` / `-` | `MISSED` / `0` / `-` | `11/8/17→10/8/17` | `false` | MATCH |
| `firecracker-issue2486` | `core` | `atomicity-violation` | `atomic` | `PN020` | `DETECTED_CLEAN` / `2` / `PN020` | `DETECTED_CLEAN` / `2` / `PN020` | `29/24/71→28/24/71` | `false` | MATCH |
| `servo-issue44778` | `core` | `double-lock` | `deadlock` | `PN001` | `DETECTED_CLEAN` / `1` / `PN001` | `DETECTED_CLEAN` / `1` / `PN001` | `68/74/29→32/26/15` | `false` | MATCH |
| `lazy-static-issue95` | `core` | `double-lock` | `deadlock` | `PN001` | `MISSED` / `0` / `-` | `DETECTED_CLEAN` / `2` / `PN001,PN003` | `18/13/13→28/22/12` | `false` | **FIXED (+1)** |
| `tikv-issue4686` | `core` | `double-lock` | `deadlock` | `PN001` | `DETECTED_CLEAN` / `1` / `PN001` | `MISSED` / `0` / `-` | `56/63/41→17/13/14` | `false` | **INTENTIONAL (`2d6d80c`)** |
| `qdrant-issue5512` | `core` | `conflict-lock` | `deadlock` | `PN001` | `DETECTED_CLEAN` / `3` / `PN001,PN003` | `DETECTED_CLEAN` / `3` / `PN001,PN003` | `30/23/105→29/23/105` | `false` | MATCH |
| `qdrant-issue11452` | `core` | `channel-deadlock` | `all` | `PN001` | `DETECTED_NOISY` / `7` / `PN001,PN003,PN005,PN044` | `DETECTED_NOISY` / `7` / `PN001,PN003,PN005,PN044` | `104/104/222→91/92/222` | `false` | MATCH |
| `tokio-issue5585` | `core` | `channel-deadlock` | `all` | `PN044` | `DETECTED_NOISY` / `3` / `PN001,PN005,PN044` | `DETECTED_NOISY` / `3` / `PN001,PN005,PN044` | `66/63/47→65/63/47` | `false` | MATCH |
| `sled-issue1152` | `core` | `channel-deadlock` | `deadlock` | `PN001` | `DETECTED_CLEAN` / `3` / `PN001,PN003` | `DETECTED_CLEAN` / `3` / `PN001,PN003` | `42/38/32→41/38/32` | `false` | MATCH |
| `vector-issue15952` | `core` | `channel-deadlock` | `all` | `PN041` | `DETECTED_CLEAN` / `1` / `PN041` | `DETECTED_CLEAN` / `1` / `PN041` | `72/71/692→71/71/692` | `false` | MATCH |
| `axum-issue438` | `core` | `async-lock-and-blocking` | `async` | `PN040` | `DETECTED_CLEAN` / `1` / `PN040` | `DETECTED_CLEAN` / `1` / `PN040` | `65/70/26→61/67/26` | `false` | MATCH |
| `tokio-issue5024` | `core` | `async-lock-and-blocking` | `async` | `PN040` | `DETECTED_CLEAN` / `1` / `PN040` | `DETECTED_CLEAN` / `1` / `PN040` | `41/36/38→37/33/38` | `false` | MATCH |
| `tokio-issue7892` | `core` | `async-lock-and-blocking` | `async` | `PN043` | `DETECTED_CLEAN` / `1` / `PN043` | `DETECTED_CLEAN` / `1` / `PN043` | `33/29/30→32/29/30` | `false` | MATCH |
| `tokio-issue4246` | `core` | `async-lock-and-blocking` | `deadlock` | `PN001` | `DETECTED_CLEAN` / `3` / `PN001,PN003` | `DETECTED_CLEAN` / `3` / `PN001,PN003` | `79/76/499→68/66/499` | `false` | MATCH |
| `tikv-issue18214` | `core` | `condvar-notify-liveness` | `deadlock` | `PN005` | `DETECTED_CLEAN` / `2` / `PN001,PN005` | `DETECTED_CLEAN` / `2` / `PN001,PN005` | `36/28/68→35/28/68` | `false` | MATCH |
| `tokio-issue3757` | `core` | `condvar-notify-liveness` | `deadlock` | `PN005` | `DETECTED_CLEAN` / `2` / `PN001,PN005` | `DETECTED_CLEAN` / `2` / `PN001,PN005` | `53/48/182→52/48/182` | `false` | MATCH |
| `tokio-issue6450` | `core` | `condvar-notify-liveness` | `deadlock` | `PN001,PN003` | `MISSED` / `0` / `-` | `MISSED` / `0` / `-` | `68/66/499→67/66/499` | `false` | MATCH |
| `rust-issue2873-barrier` | `core` | `condvar-notify-liveness` | `deadlock` | `PN001` | `DETECTED_CLEAN` / `1` / `PN001` | `DETECTED_CLEAN` / `1` / `PN001` | `36/30/95→35/30/95` | `false` | MATCH |
| `omicron-issue9259` | `core` | `cancel-safety` | `all` | `PN001,PN003` | `MISSED` / `0` / `-` | `MISSED` / `0` / `-` | `187/199/1567→154/157/1455` | `false` | MATCH |
| `tokio-issue6493` | `core` | `cancel-safety` | `all` | `PN042` | `DETECTED_CLEAN` / `2` / `PN001,PN042` | `DETECTED_CLEAN` / `2` / `PN001,PN042` | `110/110/806→95/94/806` | `false` | MATCH |
| `tokio-issue5684` | `core` | `cancel-safety` | `async` | `PN042` | `DETECTED_CLEAN` / `1` / `PN042` | `DETECTED_CLEAN` / `1` / `PN042` | `88/83/1746→87/83/1746` | `false` | MATCH |
| `heapless-rustsec-2026-0575` | `stretch` | `atomicity-violation` | `atomic` | `PN020` | `DETECTED_WRONG_SITE` / `1` / `PN020` | `DETECTED_WRONG_SITE` / `1` / `PN020` | `55/46/491→54/46/491` | `false` | MATCH |
| `spin-rustsec-2019-0013` | `stretch` | `atomicity-violation` | `atomic` | `PN020,PN010` | `MISSED` / `0` / `-` | `MISSED` / `0` / `-` | `46/37/51→33/26/51` | `false` | MATCH |
| `crossbeam-deque-rustsec-2021-0093` | `stretch` | `data-race` | `all` | `PN010,PN020` | `DETECTED_WRONG_SITE` / `32` / `PN001,PN010,PN020` | `DETECTED_WRONG_SITE` / `40` / `PN001,PN010,PN020` | `230/258/50000→191/212/50000` | `true` | SAME STATUS/RULES |
| `heapless-rustsec-2026-0580` | `stretch` | `data-race` | `all` | `PN010,PN020` | `DETECTED_OTHER` / `2` / `PN001` | `DETECTED_OTHER` / `2` / `PN001` | `98/83/4760→97/83/4760` | `false` | MATCH |
| `lock-api-rustsec-2020-0070` | `stretch` | `data-race` | `datarace` | `PN010` | `DETECTED_CLEAN` / `4` / `PN010` | `DETECTED_CLEAN` / `4` / `PN010` | `61/62/49→36/28/29` | `false` | MATCH |
| `tokio-rustsec-2021-0124` | `stretch` | `async-hazard` | `all` | `PN010,PN020` | `TIMEOUT` (`180,095 ms`) | `DETECTED_WRONG_SITE` / `119` / `PN001,PN004,PN005,PN020,PN030` (`7,393 ms`) | `—→2286/2120/9300` | `false` | **IMPROVED (no timeout)** |
| `oneshot-rustsec-2026-0005` | `stretch` | `async-hazard` | `all` | `PN042,PN010,PN020` | `DETECTED_WRONG_SITE` / `16` / `PN001,PN010,PN020` | `DETECTED_WRONG_SITE` / `9` / `PN001,PN010,PN020` | `272/295/6398→199/189/1661` | `false` | SAME STATUS/RULES |
| `futures-intrusive-rustsec-2020-0072` | `stretch` | `async-hazard` | `all` | `PN010` | `DETECTED_CLEAN` / `3` / `PN010` | `DETECTED_CLEAN` / `3` / `PN010` | `121/124/120→62/56/72` | `false` | MATCH |

---

## 5. Pointer Analysis (PTA) Soundness & Precision Baseline (`bench/pta/`, 35 Crates)

| Revision / `k` | `EXACT` | Must-Alias (Recall) | Must-Not-Alias (Precision) | Summary | Indirect | `AvgPts` | Locs / Cons | Build / Solve / Export (`ms`) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | --- |
| `a2aa23f`, `k=0` | `27 / 35` | `64 / 64` | `66 / 82` (`80.5%`) | `75 / 75` | `4 / 4` | `2.045` | `9,218 / 8,000` | `11.85 / 3.21 / 1.35` (`16.41`) |
| `a2aa23f`, `k=1` | `34 / 35` | `64 / 64` | `80 / 82` (`97.6%`) | `75 / 75` | `4 / 4` | `1.918` | `11,613 / 10,216` | `11.53 / 3.34 / 1.22` (`16.08`) |
| `a2aa23f`, `k=2` | `34 / 35` | `64 / 64` | `81 / 82` (`98.8%`) | `75 / 75` | `4 / 4` | `1.908` | `12,421 / 10,906` | `11.72 / 3.64 / 1.31` (`16.67`) |
| Post-fix, `k=1` | `34 / 35` | `64 / 64` | `80 / 82` (`97.6%`) | `75 / 75` | `4 / 4` | `1.918` | `11,613 / 10,216` | `31.01 / 8.28 / 3.62` (`42.91`)* |

*\*Post-fix `k=1` PTA run executed concurrently alongside the 39 real-world and 47 core benchmark suites, inflating wall-clock timings; graph sizes, `AvgPts`, and all precision/soundness counts match `a2aa23f` identically. The sole `IMPRECISE` case (`wide-callgraph-k-cfa-stress`) is the expected mathematical 3-level k-CFA bound.*

---

## 6. Reproducing Future Differential Runs

> **Path Pitfall**: Never pass a `--pn-analysis-dir` containing `/build/` (`PTACallbacks::after_analysis` skips Cargo build-script paths matching `/build/`).

### Windows PowerShell 5.1

```powershell
$sysroot = (rustc --print sysroot).Trim()
$env:PATH = "$sysroot\bin;$env:PATH"

# 1. Cargo test suites (backend + frontend + MIR-to-Net + E2E regression + UniPN export)
cargo test -p pn-backend
cargo build --release --bin pn --bin cargo-pn
cargo test --lib
cargo test --test mir_to_net -- --nocapture
cargo test --test regression -- --nocapture

# 2. Real-world concurrency bug suite (pass -Filter "" before --out-dir)
$env:PN_BIN = (Resolve-Path target\release\pn.exe).Path
.\bench\real-bugs\run_real_bugs.ps1 -Filter "" --out-dir "$env:TEMP\pn-diff\real-bugs-cur" --timeout 180

# 3. PTA benchmark suite (strict soundness)
.\bench\pta\run_pta_bench.ps1 --k 0,1,2 --strict-soundness --out-dir "$env:TEMP\pn-diff\pta-cur"

# 4. Archiving an older commit for apples-to-apples differential runs (use -o, avoid PowerShell binary piping)
git archive -o "$env:TEMP\pn-base.tar" 20d5f16
mkdir "$env:TEMP\pn-base" | Out-Null
tar -xf "$env:TEMP\pn-base.tar" -C "$env:TEMP\pn-base"
```

### Linux / macOS

```bash
export LD_LIBRARY_PATH="$(rustc --print sysroot)/lib:$LD_LIBRARY_PATH" # DYLD_LIBRARY_PATH on macOS
cargo test -p pn-backend
cargo build --release --bin pn --bin cargo-pn
cargo test --lib
cargo test --test mir_to_net -- --nocapture
cargo test --test regression -- --nocapture
./bench/real-bugs/run_real_bugs.sh --out-dir /tmp/pn-diff/real-bugs-cur --timeout 180
./bench/pta/run_pta_bench.sh --k 0,1,2 --strict-soundness --out-dir /tmp/pn-diff/pta-cur
```
