# src/AGENTS.md — Compiler Driver, MIR Frontend & k-CFA PTA

This directory contains everything that links against `rustc_private` (pinned to `nightly-2026-11-30` in [`../rust-toolchain.toml`](../rust-toolchain.toml)). Its sole purpose is to extract a compiler-independent `pn_ir::CirProgram` and `pn_ir::DiagnosticDb`, then drive the `crates/` analysis pipeline.

---

## 1. Module Map

| File / Dir | Key Entry Points | Role |
| --- | --- | --- |
| `src/bin/pn.rs`, `src/lib.rs` | `run()` | `RUSTC_WRAPPER` binary; injects `--sysroot` and `-Zalways-encode-mir`, parses `PN_FLAGS`, enters `rustc_driver` |
| `src/bin/cargo-pn.rs` | `in_cargo_pta()`, `extract_target_mode()` | `cargo pn` subcommand; dispatches `cargo build`, `cargo build --examples`, or `cargo build --example <NAME>`, configures sysroot shared-lib env (`PATH`/`LD_LIBRARY_PATH`/`DYLD_LIBRARY_PATH`), and normalizes `--pn-analysis-dir` |
| `src/callback.rs` | `PTACallbacks` | Compiler callbacks: forces `OptLevel::No` + `DebugInfo::None`; strictly requires `tcx.entry_fn(()).is_some()` and rejects `--test` harnesses (`tcx.sess.opts.test`), enables automatic `CARGO_PKG_NAME` expansion for example binaries, and drives the single whole-program analysis + CEGAR loop |
| `src/options.rs`, `src/config.rs` | `Options`, `PnConfig`, `ApiPatternsConfig`, `TargetKindFilter` | CLI flag parsing (`--examples`, `--example <NAME>`, `--expand-scope`, `--expand-crates`, `-l/--crate-whitelist`, `-b/--crate-blacklist`, etc.), `targets_invocation()` (rejecting `!has_entry_fn || is_test_crate`), `analysis_output_dir_for()`, and `pn.toml` deserialization (including `[api_patterns.*]` rules) |
| `src/frontend/crate_scope.rs` | `CrateExpansionPolicy`, `discover_workspace_crates()`, `should_ignore_function()` | Layered cross-crate MIR expansion policy across Cargo workspace members and `::tests::` / formatting function filtering |
| `src/util/mod.rs` | `safe_instantiate_mir_ty()`, `safe_normalize_ty()`, `safe_resolve_instance()` | Panic-free normalization and instance resolution helpers |
| `src/frontend/callgraph.rs` | `CallGraph` | Monomorphized CGU `MonoItem::Fn` BFS gated by `CrateExpansionPolicy`, spawn/join classification (`classify_async_join_by_ty` on `JoinHandle::poll`), nested callable discovery, policy-aware custom `Drop` glue discovery, bounded CallGraph+PTA indirect/virtual callee expansion |
| `src/frontend/coroutine_layout.rs` | `CoroutineLayoutResolver` | Maps coroutine `(*state as variant#N).field` via `tcx.coroutine_layout` into `COROUTINE_SAVED_FIELD_TAG` (`0x8000_0000`) canonical slots (requiring `seen_deref` to avoid enum downcast collisions) and inspects `body.coroutine_drop()` |
| `src/frontend/blocking.rs` | `BlockingCollector` | Detects sync `MutexGuard` / `RwLock*Guard` / `Condvar` (`std` and `parking_lot`, peeling `TyKind::Ref`, excluding async/tokio/loom paths), walks guard-forwarding chains (`unwrap`, `Condvar::wait`, moves, projected coroutine slots), and records the acquiring call's `arg0` place (`AliasId` + optional PTA SSA `site_bb`) directly without syntactic receiver collapsing |
| `src/frontend/mir_to_cir.rs` | `extract_mir_cir()` | Entry-rooted reachability scoping, 3-pass 2-hop Tokio Future tracking (with slot-sensitive `assign_forward_from_slot` and `Result`/`Option`/`Try` unwrap forwarding), `select!`/`join!` `poll_fn` lowering, `DetectedChannelBounds` & tracked-local EOF discovery, `Barrier::new` / `Semaphore::new` / `condvar_wait_results` tracking, `CycleRetentionPolicy`, `PredicateFlag` bool tracking, selective on-demand sync-primitive & `SharedMemAccess` `AliasKey` collection (`place_alias_key` + `shared_mem_alias_keys`), & guarded atomic lowering |
| `src/frontend/shared_mem.rs` | `SharedMemEvent`, `SharedMemRecognizer`, `SharedMemRecognizerRegistry` | Extensible code-plugin registry for `DataRace` recognition (`RawPtrDerefRecognizer` preserving post-`Deref` `AliasPath` including inner `Deref`s, `InteriorMutCallRecognizer`, `RawPtrCallRecognizer`) |
| `src/frontend/api_regex.rs`, `mir_utils.rs` | `KeyApiRegex`, `ChannelCtorKind`, `ChannelEndpointFamily`, `atomic_api_from_name`, `place_to_alias_path` | Config-driven (`pn.toml` `[api_patterns.*]`) MIR path/type regex classifiers and MIR-to-`AliasPath` conversion sharing PTA's `const_indexable_array_len` predicate |
| `src/memory/pointsto.rs`, `alias_engine.rs` | `AliasId`, `AliasEngine` | Selective on-demand PTA facade (`extend_from_callgraph`, `finalize_virtual_fallbacks`, `resolve_indirect_callees`, `resolve_virtual_callees`, `export_points_to_index`) over `PtaAliasAnalysis` |
| `src/memory/ownership.rs` | `is_arc_or_rc_clone`, `is_lock_acquire`, `is_index`, etc. | Path-string recognizers used by `BlockingCollector` and PTA models |
| `src/memory/pta/` | `PointerAnalysis`, `PtaAliasAnalysis`, `ConstraintBuilder`, `SolverState`, `PtsSet`, `ExportObjKey`, `export_points_to_index()` | Andersen inclusion k-CFA pointer analysis (`builder.rs`, `analysis.rs`, `solver.rs`, `loc.rs`, `context.rs`, `typeutil.rs`, `model/*.rs`, `adapter.rs`); features O(1) prefix-trie `LocArena::path_ext`, interned `ContextId`, O(1) `var_empty_index`, associative `FIELD_DEPTH_CAP = 16` / `FLATTEN_DEPTH = 12` truncation, direct pure-field `PlaceWalk`/`store_value`/`Rvalue::Ref` fast paths, cached per-`Instance` `CachedBodyAnalysis`, adaptive inline-small/`RoaringBitmap` `PtsSet` incremental solver with targeted `Load`/`Store`/`Offset` firing + offline Tarjan SCC wave seeding + epoch-stamped zero-alloc online LCD + zero-copy `solve_in_place`, selective k-CFA (`KCallSite::extend_for_callee` + pure-scalar tunneling + `MAX_CONTEXTS_PER_FUNC = 32`), bounded `ProjElem::ConstIndex` with sound wildcard `ProjElem::Index` watchers, canonical `CoroutineSavedLocal` projections + call-site-bound k-CFA closure/coroutine env binding (`call_bound_closures`), union flattening & transparent `ManuallyDrop`/`PinMacroHelper`/`Box.0` handling, intra-procedural SSA (`ssa_term_ver`), lazy `OnceCell` `value_flow_succ`, read-only multi-projection `collapsed_receiver_objects`, `PointerCoercion::Unsize` (including custom DST field offsets) + `InstanceKind::Virtual` + `<Pin<Box<dyn Future>> as Future>::poll` virtual dispatch, and `CallSig`-cached stdlib/collection/channel/spawn/atomic/try/vec-macro `CallModel`s strictly gated by `CrateExpansionPolicy::allows_def_for_cir` on both call expansion and root seeding |

---

## 2. Critical Contracts & Known Traps When Editing `src/`

1. **Compiler Settings**: `PTACallbacks::config` sets `OptLevel::No` and `DebugInfo::None`. Because `OptLevel::No` emits `TerminatorKind::Assert` on arithmetic/bounds checks, `mir_to_cir.rs` retains `SharedMemAccess` statements inside `Assert` blocks and requires `ProjectionElem::Deref` on `dest.projection` for raw-pointer writes.
2. **Indirect & Virtual Call Expansion Ordering**: `callback.rs` constructs `AliasEngine` once, runs a bounded `0..8` CallGraph+PTA fixed-point loop discovering `FnPtr` / `Fn*` / virtual targets via PTA (`extend_from_callgraph`), and then calls `finalize_virtual_fallbacks()` once expansion converges so unresolved virtual sites receive sound `UnknownModel` fallback without polluting earlier rounds. Any change to `CallGraph` reachability must happen before `extract_mir_cir`.
3. **Coroutine Environment vs Closure Environment**: In `src/memory/pta/analysis.rs`, `bind_callee` binds call-site-reached closures (`_1` / `_1.prefix` via `Copy + Load` from `args[0]`) and coroutines (`_1.0` via `Copy` for spawned coroutines or `1 + future_extra_derefs` chained `Load`s for `Future::poll` / `<Pin<Box<dyn Future>> as Future>::poll`), recording them in `call_bound_closures` so Phase-2 `closure_envs` fallback only applies to uncalled stragglers/ZSTs and k-CFA isolates distinct call sites.
4. **Coroutine Guard Encoding**: `CoroutineLayoutResolver` encodes saved locals with `COROUTINE_SAVED_FIELD_TAG = 0x8000_0000` so they never collide with upvar indices (`0, 1, 2, ...`).
5. **POR Gating**: `callback.rs` disables POR (`PorMode::Off`) whenever `--por` is off or `needs_shared_mem_for_race` (`DataRace` / `All`) is active; otherwise it selects `PorMode::Branching` when `CTL` specs or `Deadlock` / `Starvation` / `Async` / `Check` are active, and `PorMode::Liveness` for the remaining modes (`Atomic` / `Order` / non-CTL `--spec`). Verification uses SC interleaving semantics only (no hardware weak-memory store-buffer modeling).
6. **CEGAR & Specs Replay**: `PTACallbacks` takes a `DiagnosticDb::checkpoint()` before the `0..=cegar_max_iters` loop, activates `CirPredicateDecl { lazy: true }` predicates flagged by `find_spurious_predicates`, and protects custom `--spec` observables via `collect_spec_observables` before reduction and POR exploration.
7. **Known Frontend/PTA Limitations**: Before diagnosing unexpected analysis results or modifying `mir_to_cir.rs` / `pta/`, check Sections 2.1 and 3.1 of [`../docs/false-positives-and-negatives.md`](../docs/false-positives-and-negatives.md) (e.g., `seen_defs` monomorphization dedup, `Mutex<Vec<T>>` field-insensitive element collapse, and remaining external-FFI approximations).

---

## 3. Testing `src/`

Ensure the `rustc` sysroot library directory is on `PATH` / `LD_LIBRARY_PATH` / `DYLD_LIBRARY_PATH`:
```bash
cargo test --lib
cargo test --test regression -- --nocapture
```
Use `cargo test --test regression` after any change to `src/` — it builds `pn` and runs end-to-end checks across `bench/deadlock/`, `bench/data-race/`, `bench/atomic-violation/`, and `bench/tokio-async/`.
