# Remaining Unresolved Tasks

Only open, unimplemented engineering items belong here (for historical async design details, see `docs/`).

- [ ] **Mid-suspend `select!` cancellation (`CoroutineDrop`)**
  - Currently `tokio::select!` models all branches and cancels sibling branch-end tokens via `Reset` arcs when a branch wins, without yet lowering fine-grained `CoroutineDrop` cleanup for guards/permits held inside a losing suspended branch.
  - **Goal**: Lower `TerminatorKind::CoroutineDrop` per suspended variant so losing `select!` branches deterministically release any locks/permits held across `.await`.

- [ ] **Exact coroutine state layout mapping (`tcx.coroutine_layout`)**
  - Coroutine guard/upvar tracking in `src/frontend/mir_to_cir.rs` currently combines field-projection matching with normalized place types on `Drop`.
  - **Goal**: Map captured locals and suspend-point fields directly using `tcx.coroutine_layout(def_id)` to remove remaining heuristic slot matching on deeply nested async state machines.

- [ ] **Cross-domain (`std::thread` + `tokio::spawn`) shared-lock benchmarks**
  - Guard aliasing across synchronous OS threads and Tokio tasks relies on unified `AliasUnifier` groups, but dedicated mixed-domain regression crates have not been added under `bench/tokio-async/`.
  - **Goal**: Add mixed `std::thread` + `tokio::spawn` lock-order deadlock and safe baselines to `tests/regression.rs`.

- [ ] **Explicit timer and deadline ordering semantics (`sleep` / `interval`)**
  - `tokio::time::timeout` models nondeterministic completion vs timeout elapsed, while arbitrary relative deadlines across `sleep` / `interval` are not ordered temporally.
  - **Goal**: Introduce optional abstract timer-epoch ordering tokens when checking timing-sensitive async protocols without exploding the reachable state space.
