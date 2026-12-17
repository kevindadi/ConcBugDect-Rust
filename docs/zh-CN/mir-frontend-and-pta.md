# MIR 前端与全程序 k-CFA 指针分析

> Language: [English](../mir-frontend-and-pta.md) | **简体中文**

本文档详述 `src/frontend/` 与 `src/memory/` 如何从 `rustc` 的 MIR（Mid-level IR）中提取单态化调用图、识别同步与异步并发原语、求解指针别名，并最终产出编译器无关的 `CirProgram` 与 `DiagnosticDb`。

独立源文件：[diagrams/frontend-pta.mmd](../diagrams/frontend-pta.mmd)

```mermaid
flowchart TD
    subgraph CALLGRAPH["1. CallGraph & Scope Selection (src/frontend/callgraph.rs)"]
        MONO_FN["CGU MonoItem::Fn (local bodies)"]
        CS["CallSiteCollector: Direct, Spawn/Join, collect_nested_callables, collect_local_custom_drop_defs"]
        IND_CG["1-Round PTA Indirect Expansion (FnPtr & Fn/FnMut/FnOnce)"]
        SCOPE["Reachability Filter: entry_reachable + translate_concurrent_roots - should_ignore_function - seen_defs"]
        MONO_FN --> CS --> IND_CG --> SCOPE
    end

    subgraph MEMORY["2. Whole-Program k-CFA PTA (src/memory/pta/)"]
        BUILDER["ConstraintBuilder: AddressOf / Copy / Load / Store / Offset (FIELD_DEPTH_CAP=8, FLATTEN_DEPTH=6)"]
        MODELS["Library Models: Box/Arc/Rc::new, Clone, ArcRcDeref, Index, AtomicPtr, Unknown"]
        SUMMARY_TAG["Summary Tagging: compute_mir_loop_bbs + IndexModel -> summary_nodes"]
        SOLVER["PointerAnalysis::solve(): KCallSite (pta_k), Context-Insensitive Heap, 2-Round Indirect Call Resolution"]
        EXPORT["PtaAliasAnalysis::export_points_to_index() -> PointsToIndex (RoaringBitmap + type_param_groups + summary_allocs)"]
        BUILDER --> MODELS --> SUMMARY_TAG --> SOLVER --> EXPORT
    end

    subgraph LOWERING["3. MIR -> CirProgram Lowering (src/frontend/mir_to_cir.rs)"]
        CORO_RES["CoroutineLayoutResolver (tcx.coroutine_layout, COROUTINE_SAVED_FIELD_TAG, coroutine_drop)"]
        FUT["3-Pass 2-Hop Future Provenance (Tokio locks, Notify, mpsc, oneshot, sleep/interval/timeout, CancelUnsafeIo)"]
        BLK["BlockingCollector (Sync Mutex/RwLock guards & Condvar receiver tracing)"]
        PRED["populate_bool_predicates (PredicateFlag) & populate_channel_recv_eof_targets"]
        LOOP["apply_cfg_cycle_policy (BreakAll / ResourceTouching / KeepAll)"]
        OUT_CIR["CirProgram + DiagnosticDb (with ApproximationWarning)"]
        CORO_RES --> FUT --> BLK --> PRED --> LOOP --> OUT_CIR
    end

    CS --> BUILDER
    SCOPE --> CORO_RES
    EXPORT --> OUT_CIR
```

---

## 1. 调用图构建与翻译范围选择（`src/frontend/callgraph.rs`）

1. **单态化条目与广度展开**：`CallGraph::analyze` 从当前 crate 所有 CGU 的 `MonoItem::Fn` 启动工作队列（跳过 promoted MIR）。仅当被调函数 `def_id.is_local() && tcx.is_mir_available(def_id)` 时将其展开为 `CallGraphNode::WithBody`，外部 crate 函数记为 `WithoutBody`。
2. **并发控制与嵌套可调用对象识别**：
   - `CallSiteCollector::visit_terminator` 调用 `classify_thread_control`（匹配 `#[pn::pn_spawn|pn_join|...]`、`RAYON_JOIN_PATTERNS` 与 `KeyApiRegex`）及 `classify_async_join_by_ty`（因 `.await` 经由 `core::future::Future::poll` 泛化实现，需检查被 poll 参数类型是否为 `tokio::task::JoinHandle`）。
   - `handle_spawn_call` 检查前 2 个参数中的 `Closure`、`Coroutine`、`CoroutineClosure`（经 `tcx.coroutine_for_closure` 解析）与 `FnDef` 并记录在 `spawn_calls` 中。
   - `visit_local_decl` 对非参数/返回值局部变量执行 `collect_nested_callables`（最大深度 4，剥离引用、裸指针、`Pin`、`MaybeDone`、`PollFn`、`Timeout`、`__tokio_select_util` 等组合器），把嵌套协程/闭包拉入 `CallGraph`。
3. **自定义 `Drop` 胶水解析**：
   - 在 `TerminatorKind::Drop` 处，`collect_local_custom_drop_defs`（最大递归深度 3）检查当前 crate 内的 `Adt::destructor(tcx)` 以及结构体/枚举字段/元组/数组元素的局部自定义 `Drop::drop`，并将其加入调用图边。
   - 在 `mir_to_cir.rs` 中，每个 `Drop` 终止符会为找到的**第一个**局部自定义析构函数生成 `CirTerminator::DropGlueCall`。
4. **基于 PTA 的一轮间接调用展开**：
   - `collect_indirect_callees_via_pta` 扫描 `TyKind::FnPtr` 与 `Fn::call` / `FnMut::call_mut` / `FnOnce::call_once`，查询 `AliasEngine::resolve_indirect_callees`。
   - `resolve_indirect_callees_via_pta` 将解析目标写入 `indirect_call_targets[(caller_def, bb_idx)]` 并补全调用图，随后 `callback.rs` 重建一轮 `AliasEngine`。
5. **函数过滤与去重（`mir_to_cir.rs`）**：
   - `compute_reachable_instances` 合并 `entry_reachable`（从 `entry_fn` BFS）与 `translate_concurrent_roots`（所有包含 `BlockingCollector` 卫兵/条件变量或 `body_uses_concurrency_apis` 匹配的本地函数及其可达被调函数）。
   - 过滤掉 `should_ignore_function`（含 `::fmt::`、`::test::`、`::tests::`、`::bench`、`serialize`/`deserialize` 等）及不符合 `crate_filter_match` 的函数，并按 `DefId`（`seen_defs`）去重，即同一泛型函数通常只翻译首个单态化实例。

---

## 2. 全程序 k-CFA 指针分析（`src/memory/`）

### 2.1 层次结构

- `src/memory/pointsto.rs`：定义外部查询词汇 `AliasId { instance_id, local, array_index, field }` 与 `ApproximateAliasKind::{Probably, Possibly, Unlikely, Unknown}`。
- `src/memory/alias_engine.rs`：对 `PtaAliasAnalysis` 的轻量封装。
- `src/memory/pta/`：核心 Andersen 包含式约束求解器（`Constraint::{AddressOf, Copy, Load, Store, Offset}`），核心求解逻辑（`intern`、`context`、`loc`、`constraint`、`solver`、`result`、`interproc`）完全独立于 `rustc_private`。

### 2.2 上下文敏感、域敏感与协程布局处理

- **k-CFA 上下文**：`KCallSite` 保留最近 `pta_k`（默认 `1`，`--pta-k`）个 `CallSite { func, bb }`。但需注意：**堆分配点（`LocArena::heap`）使用 `Context::empty()`（上下文不敏感）**，且 `PtaAliasAnalysis::build` 会将调用图全部节点同时作为 `Context::empty()` 根注入求解器；查询阶段 `collapsed_receiver_points_to` 会将所有上下文下的指向集合并折叠为上下文无关的 `CiKey`。
- **域敏感**：`PlaceWalk` 将 `Field(f)` 转为 `Constraint::Offset` 交由求解器在 `LocArena::project` 上动态投影（上限 `FIELD_DEPTH_CAP = 8`）；`Index`、`ConstantIndex`、`Subslice`、`Downcast` 等均折叠为 `ProjKind::Index`。`typeutil::leaf_field_paths` 在 `FLATTEN_DEPTH = 6` 内展开结构体、元组、闭包、枚举（合并各变体字段并去重叶子路径）与数组/切片；`expand_aggregate_copy` 跳过解引用源并按 `src_prefix · leaf_path` 顺序拼接字段路径。
- **闭包与协程环境绑定（`builder.rs` + `analysis.rs`）**：
  - 构造闭包/协程聚合体时，将最多 `MAX_UPVAR_FIELDS = 32` 个捕获字段绑定到 `clo_heap`。
  - 阶段 2 环境绑定对 `tcx.is_coroutine(def_id)` 区分处理：普通闭包绑定 `_1.field_i ⊇ clo_heap.field_i`；**协程**绑定状态指针 `_1.0`（`Pin<&mut State>`）指向 `clo_heap`，从而使协程体内 `(*_1.0 as variant#N).k` 的投影访问能够正确命中外部 `Arc<Mutex<T>>` 等并发对象。
- **内部两轮间接调用求解**：`PointerAnalysis::solve` 在约束不动点循环中最多执行 2 轮 `resolve_indirect_callees`，识别 `fn_item_global` 与局部非泛型闭包堆。

### 2.3 标准库模型、摘要资源与导出

- **内建库调用模型（`pta/builder.rs` & `pta/model/`）**：
  - `Box::new` / `Arc::new` / `Rc::new`：分配堆对象并将入参叶子字段拷贝到堆字段。
  - `Box::into_raw`、`CloneModel`（`Arc/Rc::clone`、`ptr::read`）、`ArcRcDerefModel`、`IndexModel`（`::index`）、`AtomicPtrStoreModel` + `AtomicPtrLoadModel`（对 `store`/`load`/`swap` 同时发射 `Store`/`Load` 与 `Copy`）以及 `UnknownModel`（通过 `mut_ref_args` 追踪 `&mut` / `*mut` 形参，除拷贝入参至返回值外还会把其他指针入参与 `fresh_heap` 保守 `Store` 写回可变引用目标）。
- **Must-Singleton vs Summary 资源分类**：
  - `compute_mir_loop_bbs` 检测单函数内 MIR 回边所在循环体，循环内部生成的堆分配节点加入 `summary_nodes`。
  - `IndexModel`（容器索引访问）将目标结果与容器节点一并加入 `summary_nodes`。
  - 导出 `PointsToIndex` 时，`compute_summary_cikeys` 将上述节点及指向目标的 `CiKey` 写入 `PointsToIndex::summary_allocs`（`RoaringBitmap`）。
- **`PointsToIndex` 导出（`pta/adapter.rs`）**：为所有前端收集到的 `AliasKey` 导出 `points_to` 位图、`type_param_groups`（同位置同类型参数分组）与 `summary_allocs`。

---

## 3. MIR → `CirProgram` 关键降低机制

### 3.1 协程状态字段映射（`src/frontend/coroutine_layout.rs`）

- `CoroutineLayoutResolver` 从协程 `_1`（`Pin<&mut State>`）剥离引用，读取 `tcx.coroutine_layout(cid, coro_args)`（或 `coroutine_layout_raw()`）。
- 将 MIR 中 `(*state as variant#v).field_f` 通过 `layout.variant_fields[v][f]` 映射为规范的 `CoroutineSavedLocal`，并以高位标志 `COROUTINE_SAVED_FIELD_TAG = 0x8000_0000` 编码为 `field` 索引，与外部捕获变量（`0, 1, 2, ...`）区分开。
- `collect_variant_drop_saved_locals` 分析 `body.coroutine_drop()` 中的 `SwitchInt` 与 `Drop` 路径，为 `build_coroutine_drop_variants` 提取跨挂起点存活的同步/异步锁卫兵与信号量许可，生成 `CirTerminator::CoroutineDrop`。

### 3.2 Tokio 异步 Future 溯源与组合器（`src/frontend/mir_to_cir.rs`）

- **3 遍扫描 + 2 跳前向追踪**：在 `extract_single_func` 中对 `future_origins` 进行过程内数据流传播，穿透 `Ref`、`CopyForDeref`、`Use`、`IntoFuture::into_future`、`Pin::{new_unchecked, as_mut}` 与 `DerefMut::deref_mut`：
  - 识别 `tokio::sync::{Mutex::lock*, RwLock::{read*, write*}, Semaphore::acquire*, Notify::notified, mpsc::{send, recv}}`、`tokio::time::{sleep, sleep_until, Interval::tick, timeout}`、`tokio::io::{read_exact, read_until, read_line, write_all, flush}`（`CancelUnsafeIo`）以及 `JoinHandle`。
  - 在 `::poll` 调用点，从 `poll` 的 `Poll<T>` 目标局部变量沿赋值链向前 BFS，匹配后续受保护的 `tokio_guards` / `sem_permits` 规范槽位。
  - 将已知 `FutureState` 降低为对应 `CirTerminator`；对普通异步子协程则生成 `CirTerminator::Call`；在返回 `Poll::Pending` 的 `Return` 块自动定位 `SwitchInt` 的恢复块作为 `suspend_resume_bb`。
- **`tokio::select!` 与 `tokio::join!`**：识别 `poll_fn` 及其闭合元组类型，抽出 `CirSelectBranch::{Coroutine, Timer { duration_ns }, ExternalReady}`；若分支为空则将 `degraded = true` 并记录 `ApproximationWarning::DegradedSelectMacro`。对于 `__tokio_select_util` 生成的禁用分支 panic 块（8 跳内直达 `core::panic*` / `UnwindTerminate`），在 `SwitchInt` 目标中予以剪枝。
- **定时器与阻塞调用**：解析 `Duration::{from_secs, from_millis, from_micros, from_nanos, new}` 与 12 字节 `ConstValue::Indirect` 常量；按 `KeyApiRegex::blocking_syscall` 识别异步体内的同步阻塞系统调用，生成 `CirTerminator::BlockingSyscall`。

### 3.3 同步锁、通道、裸指针与原子操作

- **同步锁与条件变量（`src/frontend/blocking.rs`）**：`BlockingCollector` 根据类型路径（`std`、`parking_lot`/`lock_api`、`spin`、`#[pn::pn_*]` 属性，排除含 `async`/`tokio`/`future`/`loom` 的路径）收集卫兵与 `Condvar`，并沿赋值/借用链逆向追溯接收器锁对象（`lock_objects`）；若卫兵存储在协程保存字段中，则调用 `register_projected_guard`。
- **通道识别与 EOF 发现（`mir_to_cir.rs`）**：
  - `classify_channel_local` 基于 `(ChannelKind, elem_ty)` 合成 `pair_key`（如 `"tokio_mpsc:i32"`）；`detect_mpsc_bound` 提取 crate 内发现的首个有界容量常量并应用于同类有界通道。
  - 追踪 `Sender::clone`（`ChannelClone`），并对非 cleanup 的 `Sender`/`Receiver` `Drop`/`::drop` 与 `Receiver::close` 生成 `ChannelClose { is_receiver, .. }`；`populate_channel_recv_eof_targets` 沿 `ChannelRecv` 向下最多 8 跳查找 `Poll::Ready` 后的 `Option::None` 分支并记录为 `eof_target`。
- **裸指针、原子操作与信号量**：局部 `TyKind::RawPtr` 变量标为 `RawPtrOrShared`；在非 cleanup 基本块中（含 `OptLevel::No` 生成的 `Assert` 块），带 `Deref` 的右值读取记为 `SharedMemAccess { is_write: false }`，而仅当目标投影包含 `ProjectionElem::Deref` 时记为 `is_write: true`。原子类型按 `::sync::atomic::` 识别，操作按函数末段名匹配；`tokio::sync::Semaphore` 会提取 `new`/`const_new` 初始许可数及 `acquire_many` 许可参数。

### 3.4 循环回边、布尔谓词与 Unwind 清理

- **自然循环策略（`apply_cfg_cycle_policy`）**：构建 CIR CFG 并识别 DFS 回边；在默认 `CycleRetentionPolicy::ResourceTouching` 下，若自然循环体内任意基本块涉及 `SharedMemAccess`、并发/定时器/阻塞/`DropGlueCall`、`Poll::Pending` 挂起或已知 `Call`，则保留该回边，否则切断纯计算循环。
- **需求驱动与惰性 CEGAR 谓词（`populate_bool_predicates`, `collect_predicate_decls`）**：对并发函数内直接条件切换的**未投影 `bool` 局部变量**急切生成 `CirPredicateDecl`、`PredicateAssign` 与 `Switch.predicate_guard`；并对取反布尔、`2..=8` 变体 `enum` 判别式以及跨 `.await` 保存在协程状态字段中的 `bool` 发射 `CirPredicateDecl { lazy: true }`，按需由轻量级 CEGAR（`--cegar-iters`）激活。
- **Unwind 与 Cleanup**：前端虽保留 `is_cleanup` 基本块并记录 `LockAcquire`/`Call`/`DropGlueCall` 的 `unwind` 字段，但 `Assert`、`Panic`、`Drop` 等终止符的 unwind 目标会被丢弃，且 `src/callback.rs` 当前将 `model_unwind_cleanup` 固定为 `false`。
