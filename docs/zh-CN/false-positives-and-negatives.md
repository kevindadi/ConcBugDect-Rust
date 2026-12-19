# 误报（False Positives）与漏报（False Negatives）分析手册

> Language: [English](../false-positives-and-negatives.md) | **简体中文**

本文档基于当前源码实现，系统梳理 ConcBugDect-Rust 从 MIR 前端、k-CFA 指针分析、Petri 网建模、状态空间探索到检测器与报告层全链路中所有已知的**误报（FP）**与**漏报（FN）**根因，并给出排查调优指南。

---

## 1. 理论基准：无时间 P/T 网的 Soundness 模型与边界

ConcBugDect-Rust 的基础形式化模型是**无时间 Place/Transition（P/T）Petri 网**，其设计基准遵循：
1. **调度时间过近似（Sound Over-Approximation of Timing）**：执行速度、调度延迟与线程抢占被建模为无约束非确定交错（$[0, +\infty)$），不依赖经验性超时或调度启发式。
2. **值无关分支过近似（Value-Insensitive Branching）**：默认不跟踪通用算术值与堆形状。理论上，值无关分支会引入**误报（FP）**，但只要并发控制边与资源身份完备，就不应产生**漏报（FN）**。
3. **工程现实中的偏离**：在实际实现中，为控制状态空间（如默认容量钳位、`state_limit` 截断、单实例函数建模）、启用未知指针保守别名合并或简化尚未补全的语言特性（如默认关闭的 unwind 路径、部分外部 FFI 近似），当前管线仍存在下文详列的**结构性 FP** 与 **不完备导致的 FN**。

---

## 2. 误报（False Positive）来源全览

### 2.1 MIR 前端与 k-CFA 指针分析（`src/frontend/`, `src/memory/`）

| 编号 | 机制与源码位置 | 误报表现 | 精确根因 |
| --- | --- | --- | --- |
| **FP-F1** | 基于类型的参数别名启发式过宽（`src/memory/pta/adapter.rs:75-137, 205-210, 304-327`） | 独立锁/原子变量合并，触发假死锁或假竞争 | `type_param_groups` 将不同函数同索引、同类型参数视为可能别名；在 `same_func == true` 时更跳过索引检查，直接将同函数的两个同类型参数（如 `fn f(a: &Mutex<T>, b: &Mutex<T>)`）合并。 |
| **FP-F2** | k-CFA 堆分配上下文不敏感（`src/memory/pta/loc.rs:110-116`、`builder.rs:985-992`） | 工厂函数创建的多把锁合并成一把锁 | 即使 `pta_k >= 1`，`LocArena::heap` 始终使用 `Context::empty()`；多次调用 `make_mutex()` 生成的堆对象全部指向同一摘要节点之外的单例堆，造成自死锁。 |
| **FP-F3** | 数组/切片索引折叠与投影深度上限（`src/memory/pta/builder.rs:410-420`、`model/index.rs:28-35`、`loc.rs:20`） | `arr[0]` 与 `arr[1]` 混淆，引发假读写锁死锁或数据竞争 | `Index`/`ConstantIndex`/`Subslice` 统一折叠为 `ProjKind::Index`；`IndexModel` 直接将容器复制给返回值；`FIELD_DEPTH_CAP = 8` 截断更深路径。此外 `RwLock` 即使被标为摘要资源也未放宽写锁权重。 |
| **FP-F4** | 过程内循环检测漏掉跨函数工厂调用（`src/memory/pta/builder.rs:299-357`） | 循环内调用工厂构造多把锁时出现假自死锁 | `compute_mir_loop_bbs` 仅标记**当前函数循环块内部直接分配**的堆为 `summary_nodes`，在 `for` 循环中调用辅助构造函数不会置位 `is_summary_resource`（容量保持为 `1`）。 |
| **FP-F5** | 通道仅按 `(ChannelKind, elem_ty)` 配对及全局首个容量（`mir_to_cir.rs:214-252, 3197-3289`） | 无关通道混用令牌，或大缓冲通道被限流死锁 | `pair_key` 仅由通道种类与元素类型拼接（如 `"tokio_mpsc:i32"`），忽略 PTA 身份；`detect_mpsc_bound` 取整个 crate 内找到的**第一个**常量容量全局套用。 |
| **FP-F6** | 未建模的算术值比较与复杂表达式（`mir_to_cir.rs`） | 复杂整数/堆状态分支仍可能探索不可行路径 | 取反布尔、`2..=8` 变体 `enum` 判别式以及跨 `.await` 保存在协程状态中的 `bool` 现已按惰性谓词提取并接入 CEGAR（`--cegar-iters`，默认 `4`）；其余通用算术值仍抽象为非确定分支。 |
| **FP-F7** | `BarrierWait` 硬编码 `parties: 2`（`mir_to_cir.rs:2665-2676`） | `Barrier::new(1)` 必报假死锁 | 前端未提取 `Barrier::new(n)` 的实际参数，统一硬编码为 2 参与方。 |
| **FP-F8** | 单字段投影截断（`src/frontend/blocking.rs:373-379`、`src/memory/pointsto.rs:53-61`） | 嵌套结构体锁（如 `self.a.mu` 与 `self.b.mu`）误合并 | `DefSource::Borrow` 只保留最后一个 `Field` 索引，而 `AliasId::from_place` 只保留第一个，深层嵌套字段辨识度丢失。 |
| **FP-F9** | `UnknownModel` 全参污染返回值与 `&mut` 形参（`src/memory/pta/model/unknown.rs:29-55`） | 外部未知调用导致无关指针与 `&mut` 参数发生别名 | 保守将所有参数拷贝至返回值 `dest ⊇ arg_i`，并将兄弟指针参数与 `fresh_heap` `Store` 写回 `mut_ref_args`。 |
| **FP-F10** | `spawn_blocking` 误匹配为 `TokioTask`（`src/config.rs:231`、`mir_to_cir.rs:2837`） | `spawn_blocking` 内阻塞操作触发 `PN043` 误报 | `default_async_spawn` 正则 `tokio...::spawn` 缺少词尾边界，将 `tokio::task::spawn_blocking` 归类为 `SpawnKind::TokioTask`。 |
| **FP-F11** | 循环内 `Interval::tick()` 恒取 `duration_ns = 0`（`mir_to_cir.rs:948-956`） | `--timer-order` 下周期滴答始终抢占其他定时器 | `interval_tick_site_ord` 按 `(iv_slot, bb_idx)` 计数，循环内单处调用点永远处于 `ord == 0`。 |
| **FP-F12** | 裸名匹配原子操作 & `compare_exchange` 错取 `failure_ord`（`mir_utils.rs:10-19`、`mir_to_cir.rs:2934-2944`） | 非原子类型函数误标或合法 CAS 报弱内存违例 | `atomic_api_from_name` 仅比对路径末段（如 `mem::swap`）；`ReadWrite` 取末参导致 `compare_exchange` 读取 `failure_ord` 而非 `success_ord`。 |
| **FP-F13** | `select!` 非协程/非 `Sleep` 分支降级为 `ExternalReady`（`mir_to_cir.rs:2768-2812, 3743-3773`） | 永久阻塞的 `mpsc::recv` / `Notify` 分支在 `select!` 中无条件获胜 | 未识别为子协程或 `Sleep` 的分支无阻塞前置，可任意抢先取消其余分支。 |

### 2.2 Petri 网建模层（`crates/pn-model/`）

| 编号 | 机制与源码位置 | 误报表现 | 精确根因 |
| --- | --- | --- | --- |
| **FP-M1** | 递归/组合子/重复 spawn 闭包的单实例 `CirFunc`（`plugin.rs`、`tasks.rs`） | 同一闭包被 spawn 两次或递归/组合子辅助函数仍共享 `FuncStart(1)` | 纯函数、无环分支图（`InlineGraph`）、`InlineLeaf` 与可重入 `OpaqueWrapper` 辅助函数现已由模块化摘要（`summary.rs`，可用 `--no-summaries` 关闭）在调用点就地展开；其余函数仍共用单实例 `FuncStart(cap=1)` / `FuncEnd(cap=1)`。 |
| **FP-M2** | 摘要 `RwLock` 写权重不减半 & 摘要 `Mutex` 上限 2（`sync_locks.rs:60-89`、`tokio_async.rs:73-95`） | 集合中同时锁定 2 把 `RwLock` 或 $\ge 3$ 把 `Mutex` 仍报假死锁 | 摘要 `RwLock` 写仍消耗全额 10 令牌；摘要 `Mutex` 容量仅设为 `2`。 |
| **FP-M3** | `Drop` 忽略结构体字段卫兵 & `LockRelease` 缺少兜底查表（`sync_locks.rs:230, 271`） | 保存在结构体字段中的 `MutexGuard` 析构未归还锁 | `CirTerminator::Drop { local }` 仅查询 `field: None`；`LockRelease` 未查 `lock_receiver_lookup`。 |
| **FP-M4** | `ScopedThread` 延后至 `FuncReturn` 才 join（`tasks.rs:69-90`） | 条件 spawn 线程分支导致函数返回阻塞，或作用域外假竞争 | 将所有作用域线程的 `c_end` 挂到 `ensure_return_exit`，而非作用域退出点。 |
| **FP-M5** | 循环内 `Vec<JoinHandle>` 仅弹出首个句柄（`tasks.rs:104-110`） | 循环 `for h in handles { h.await }` 误报死锁 | `vec_spawn_ends.pop_front()` 在降维期静态执行一次，循环体仅绑定第一个子任务 `c_end`。 |
| **FP-M6** | 单线程协作式异步与 `select!` 分支抢占交错（`tokio_async.rs:751-930`） | 单线程执行器上仅在 `.await` 间持有的同步锁被判竞争或假死锁 | 模型假定所有并发单元和 `select!` 分支均可在任意变迁处抢占交错，无单线程非抢占调度约束。 |
| **FP-M7** | `--timer-order` 死锁误报（`plugin.rs:1256-1262, 1310-1335`） | 阻塞在满通道、`Barrier` 或写者优先 `RwLock` 读锁上的任务卡死慢定时器 | 这些阻塞点未重置 `TimerEpoch`；`PendingContendYield` 未检查 `WriterWaiting`，且遗漏了 `TokioRwLockWrite` 的 `ParkedWaiter` 输入。 |
| **FP-M8** | `AsyncTimeout` 未中止悬挂子 Future & `UncommittedEffect` 过度标记（`tokio_async.rs:689-722`、`plugin.rs:1655-1707`） | `timeout(d, hang_fut)` 仍报死锁；最后 `.await` 之后才发生的副作用误报 `PN042` | `timeout` 分支要么完整执行 `inner_func` 要么直接跳过；`attach_uncommitted_effects_for_unit` 按单元全局判断 `has_suspend` 而非副作用之后的路径可达性。 |
| **FP-M9** | 跨函数未知别名的保守合并（`alias_unifier.rs`） | 在 `--alias-unknown-policy conservative` 下，无 PTA 信息的跨函数同类原语被合并 | 当不存在 `field` / `array_idx` 冲突时合并不同函数内的未知来源键（可用 `--alias-unknown-policy optimistic` 关闭）。 |
| **FP-M10** | 无界通道在 16 处饱和、空 `CoroutineDrop` 死角与 `by_local`/`by_alloc` 过合并 | 发送 >16 条消息后接收端卡死；空析构成终结死点；同局部跨字段传递合并 | `DEFAULT_CHANNEL_CAPACITY = 16`；`CoroutineDrop` 空释放列表无出边；`unify_alias_keys` 的 `by_local` 未投影键（`field: None`）会传递桥接不同字段。 |

### 2.3 状态空间引擎、检测器与报告层（`pn-engine/`, `pn-check/`, `pn-report/`）

| 编号 | 机制与源码位置 | 误报表现 | 精确根因 |
| --- | --- | --- | --- |
| **FP-E1** | `remove_pure_self_loops` 对其余未约束环的影响（`reduce.rs`） | *（纯忙等自环死锁误报已缓解）* | 非空 `NoopControl` 自环现仅当所有输入库所均有其他非删除出边时才允许移除。 |
| **FP-E2** | 非线性净网约简边界（`reduce.rs`、`eval_ctx.rs`） | *（`Reset`/`BroadcastTo` 融合误报与 `--spec` 误约简已缓解）* | `fuse_linear_sequences` 已禁止跨越含 `Reset`/`BroadcastTo` 的 `t_in`、保留 `cir_trace_tags`，且 `collect_spec_observables` 在约简与探索前保护 `--spec` 引用的库所与变迁。 |
| **FP-C1** | `PN020` `AV1`–`AV3` 与 `WeakMP` 纯语法 DFA 误报（`trace_automata.rs:174-706`） | 合法 CAS 循环、无依赖原子读/写或受锁保护的变量触发 `PN020` | `AV1`–`AV3` 无数据流依赖检验、不重置状态机阶段，且将 `AtomicRmw`（如 `compare_exchange`）视作 `Store`；`WeakMP` 忽略互斥锁、栅栏、通道和 `Spawn`/`Join` 同步，任意两线程分别读写两个 `Relaxed` 原子变量即命中。 |
| **FP-C2** | `PN041` / `PN044` / `PN005` / `PN030` 触发条件过宽（`detectors.rs`） | 已处理的 `SendError` 仍报 `PN041`；无关死锁滞留 `Sender` 误报 `PN044`；`PN005` 与 `PN001` 重复；外部预持锁触发 `PN030` | `PN041` 未识别调用方是否检查了 `Err` 返回值；`PN044` 扫描所有全局 `deadlock_states`；`PN005` 未剔除全局死锁；`PN030` 未建模调用前已持有锁。 |
| **FP-C3** | `--spec` 名称子串匹配（`eval_ctx.rs:360-402`） | `--spec` 中 `"t1"` 误匹配 `"t10"` | `UnitRef`/`ResRef`/`PlaceRef` 按 `contains` 子串匹配，而非精确符号标识。 |

---

## 3. 漏报（False Negative）来源全览

### 3.1 MIR 前端与 k-CFA 指针分析（`src/frontend/`, `src/memory/`）

| 编号 | 机制与源码位置 | 漏报表现 | 精确根因 |
| --- | --- | --- | --- |
| **FN-F1** | **`std::sync::Mutex::lock().unwrap()` 跨 `.await` 漏登记投影卫兵**（`src/frontend/blocking.rs:423-461`） | 标准库 `MutexGuard` 经 `.unwrap()` 存入协程状态后漏掉 `Drop` 释放或 `PN040` | `lock()` 返回 `LockResult` 而非卫兵；后续 `Result::unwrap()` 写入协程状态字段时被 `destination.projection.is_empty()` 条件跳过。 |
| **FN-F2** | **Unwind / Cleanup 路径未接通**（`callback.rs:614-618`、`mir_to_cir.rs:2071-2077`、`plugin.rs:486-500`） | Panic 栈展开期间在 `Drop` 中二次加锁或释放 `Sender` 的缺陷漏报 | `unwind_enabled_compat()` 硬编码返回 `false`；前端仅保留部分 `unwind` 字段且抑制 cleanup 内 `ChannelClose`；`pn-model` 会发出 `CleanupPathSimplified` 警告但不连出 `unwind` 迁移边。 |
| **FN-F3** | **按 `DefId` 单态化去重与多态泛型边界**（`mir_to_cir.rs`、`callback.rs`） | 泛型辅助函数第 2 个及以上实例被丢弃；纯多态模式下 trait 约束回调、泛型 `T::drop` 及泛型 `async fn<T>` 协程布局不可解析 | `seen_defs.insert(def_id)` 仅保留第 1 个单态化 `Instance`。独立 `lib` 现已默认补充 `tcx.mir_keys(())` 多态泛型 MIR（可用 `--no-polymorphic-lib` 关闭，经 `safe_*` 安全归一化/解析并跳过非具体参数的 `coroutine_layout`），同时支持通过 `--tests` / `--examples` / `--example <NAME>` 利用真实单态化测试与示例目标进行高精度验证。 |
| **FN-F4** | **间接调用与动态分发覆盖有限**（`callgraph.rs`、`pta/builder.rs`、`analysis.rs`） | `dyn Trait` 虚表方法、泛型函数指针、外部闭包的跨调用回调漏报 | 已支持经 `Instance::try_resolve` 解析具体 trait 实现、`std::thread::Scope::spawn`、本地 `Fn*` 闭包元组解包及 4 轮求解器推导；但 `dyn Trait` 虚表、泛型函数指针及非本地/泛型项仍会跳过。 |
| **FN-F5** | **`BlockingCollector` 单路径返回 & 残留别名识别缺口**（`blocking.rs`、`ownership.rs`、`pta/builder.rs`） | 条件分支选择锁、`&Condvar`、`parking_lot::Condvar`、`IndexMut` 漏识别 | 已补齐 `Arc::clone` / `core::clone` 接收者链路追踪、聚合返回值/参数前缀字段传播、投影闭包捕获字段及 `mem::replace`/`ptr::read` PTA；`resolve_guard_receiver` 仍只取首条链，`Condvar` 仍跳过引用与 `parking_lot`。 |
| **FN-F6** | **复合结构体多自定义 `Drop` 仅取首个 & 深度上限 3**（`mir_to_cir.rs`、`callgraph.rs`） | 第 2 个及以上字段上的自定义 `Drop::drop` 锁操作漏报 | 循环发现首个可展开析构器即 `return`；`--expand-scope workspace` 下同 workspace 成员析构器已可自动展开，未通过 `--expand-crates` / `-l` 显式穿透的第三方依赖析构器仍被跳过。 |
| **FN-F7** | **共享内存与原子/通道/外部 crate 覆盖缺口** | 直接 `static mut`、原始 `UnsafeCell::get`、`NonNull`、`compare_exchange_weak`/`fence`/`fetch_update`、`flume`/`broadcast`/`watch`、>32 个捕获字段、以及未显式展开的第三方依赖内部并发逻辑 | `Cell`、`RefCell`、`Rc::clone`、`core::ptr::{read*,write*,replace,swap}` 与 `std::thread::Scope::spawn`/`join` 已接通，且默认 `--expand-scope workspace` 自动展开同 workspace 成员（遇建模原语 API 边界停止，亦可通过 `--expand-crates` / `-l` 穿透第三方 crate 并以 `-b` 排除）；其余路径仍未建模或被 `should_ignore_function` 跳过。 |

### 3.2 Petri 网建模层（`crates/pn-model/`）

| 编号 | 机制与源码位置 | 漏报表现 | 精确根因 |
| --- | --- | --- | --- |
| **FN-M1** | **锁/条件变量/通道仅取首个 alias 匹配**（`sync_locks.rs:145`、`tokio_async.rs:238`、`condvar_sync.rs:194`、`channels.rs:301`） | 多目标 may-alias 场景（如条件选锁 `if c { &m1 } else { &m2 }`）漏掉第 2 个目标竞争 | 使用 `.find_matches(...).into_iter().next()` 只取首个资源，未像 `AtomicModel`/`SharedMemModel` 那样扇出非确定分支。 |
| **FN-M2** | **单阶段 `Barrier` 不重置 & `OnceCall` 无闭包体**（`condvar_sync.rs`） | 第 2 轮 `Barrier` 死锁与 `Once` 重入死锁漏报 | `Barrier` 使用 `Read(parties)` 不消耗令牌；`OnceCall` 原子步过，未展开初始化闭包体。 |
| **FN-M3** | **摘要 `Mutex` 容量 2 & `sync_channel(0)` 钳位 1**（`sync_locks.rs:72`、`channels.rs:61`） | 集合内**同一个**元素上的 2 线程 AB-BA/自死锁或零容量交会通道死锁漏报 | 容量 `2` 允许两线程同时持同一把摘要互斥锁；交会通道容量 `1` 允许无接收方先发 1 条。 |
| **FN-M4** | **单实例并发闭包 & `AsyncTimeout` 未入可取消集**（`plugin.rs:342-360, 702`） | 同一工作闭包被 spawn 两次时的自竞争漏报；`timeout` 内的 `PN042` 漏报 | `FuncStart(cap=1)` 无法实例化同一闭包的两个并行副本；`prepare_select_cancellable_resources` 未将 `AsyncTimeout::inner_func` 纳入 `cancellable_funcs`。 |
| **FN-M5** | **`UncommittedEffect` 漏掉子协程挂起与 `AcquireTry` 挂起**（`plugin.rs:1664-1688`） | 副作用在父分支而 `.await` 在子函数或仅 `Mutex::lock().await` 时漏报 `PN042` | 仅检查本函数体是否含 `SuspendAwait`/`TimerWait`/`WaitPark`。 |
| **FN-M6** | **缺少 `RuntimeWorkerPool` & 不透明回退** | Tokio/Rayon 线程池耗尽死锁漏报 | 尚未对执行器工作线程数建模（未知调用与未解析 `Join` 现已发出 `OpaqueCalleeSkipped` / `UnresolvedJoinTarget` 警告）。 |
| **FN-M7** | **`--timer-order` 时间语义简化 & `Relaxed` RMW 不入写缓冲** | 顺序 `sleep` 累加超时、主任务前置定时器及 `Relaxed` RMW 弱内存发布漏报 | `--timer-order` 比较单次字面时长而非累计墙钟截止时间，`main` 前置定时器置 `pre_armed=true` 而未武装；`StoreBuffer` 仅拦截 `AtomicOpKind::Store`；`CoroutineDrop` 多释放路径并行放行 `func_end`。 |

### 3.3 状态空间引擎、检测器与报告层（`pn-engine/`, `pn-check/`, `pn-report/`）

| 编号 | 机制与源码位置 | 漏报表现 | 精确根因 |
| --- | --- | --- | --- |
| **FN-E1** | `state_limit` 截断（`explore.rs`、`symbolic.rs`） | 大状态空间下深层非死锁性质仍受截断影响（`PN003`/`PN005` 抑制可达截断前沿的路径） | 默认上限 `50_000` 会停止显式 BFS；当开启死锁检查且在截断时未发现死锁（或开启 `--symbolic-check`）时，`analyze_deadlock_structurally` 会在 `N*` 上给出结构化 Siphon/Trap 结论（>256 库所或含特殊弧时记为 `Inconclusive`）。 |
| **FN-E2** | **弱饱和容量丢令牌 & `Weight == 0` 边界**（`explore.rs:122, 295-317`） | 上界溢出的重释放/写缓冲丢失，无法检测缓冲区超限 | 超出 `cap` 及 `BroadcastTo` 目标容量上限时静默饱和截断。 |
| **FN-E3** | 开启 `--por` 时的局部约简受限（`por.rs`） | 含非标准弧时会回退放弃部分 Ample 收缩 | 性质定制 `PorMode` 现已为 `Branching` 补齐单元素 C4 条件、为 `Branching`/`Liveness` 实施强 C3 环路条件，并将 Sleep-set 限定在 `Safety` 模式。 |
| **FN-C1** | **`PN001` 抑制 `PN002` & `PN003` 单证过滤**（`detectors.rs:393, 478, 533`） | 存在任意全局死锁时 `PN002`（以及同含全局死锁的 `PN003`）漏报 | 命中 `deadlock_states` 直接跳过 `PN002`；`PN002` 找到首个 `ContendWait` 即 `break`；`PN004` 忽略写者优先 RwLock 读-读重入。 |
| **FN-C2** | **`EvalContext` 单次访问 BFS 覆盖替代持锁路径**（`eval_ctx.rs:196-321`） | 多路径汇聚到同一状态时，第 2 条路径携带的锁漏报 `PN004` / `PN040` | `held_locks[d]` 仅记录 BFS 首次到达时的锁集合。 |
| **FN-C3** | **`PN044` 仅扫全局死锁 & `PN020`/`PN030` 覆盖局限**（`detectors.rs`、`trace_automata.rs`） | 局部通道挂起（有其他活跃任务）、多组原子违例、SB/LB 弱内存、跨线程释放漏报 | `PN044` 只检查 `deadlock_states`；`AsyncAwaitAV` 忽略 `CombinatorBranch`；`WeakMP` 仅检查 2 线程 MP；`PN030` 的 `O(lock)` 不区分执行单元与重入次数。 |
| **FN-C4** | GBA/ptLTL 上限与 Fair-CTL 状态原子局限（`ltl.rs`、`ctl.rs`） | Fair-CTL 边公平性与超限 `--spec` 公式被跳过 | `ltl.rs` 中 `Nnf::X` 未写入 `old` 集合的缺陷已修复；Fair-CTL 仍仅支持状态原子命题，且 GBA（>512 状态、>48 `U`/`F`）/ ptLTL（>64 节点或混合过去/将来算子）超限时仍会跳过并警告。 |
| **FN-R1** | **Foata 反例精化重排跨库所关键步**（`refiner.rs:128-160`） | `report.txt`/`report.html` 中的 `AsyncAwaitAV`/`WeakMP` 反例顺序失真且 state ID 断档 | `commute_for_min_switches` 仅基于 Petri 网库所静态独立性交换相邻步，既未更新 `from_state`/`to_state`，也可能重排涉及其它资源库所的关键因果事件。 |

---

## 4. 误报 / 漏报快速诊断与调优指南

当怀疑检测结果存在误报或漏报时，建议按以下顺序排查：

| 现象 | 首选诊断命令 / 参数 | 排查要点 |
| --- | --- | --- |
| 怀疑分支不可行导致**死锁/竞争误报** | `--viz-cir --viz-petrinet` | 检查 `cir.txt` 中对应 `Switch` 是否有 `predicate_guard`，或是否属于 `Select` 的 `ExternalReady` 分支。 |
| 怀疑两把独立锁/指针**误合并（误报）** | `--viz-pointsto -m pointsto` | 查看 `points_to_report.txt`，确认是否触发了 `type_param_groups`、`UnknownAliasConservative`（可尝试 `--alias-unknown-policy optimistic`）或 `Index` 容器折叠。 |
| 怀疑 `--timer-order` 引入的**误报/漏报** | 对比关闭 `--timer-order` 的结果 | 检查是否因通道满/`Barrier`/`RwLock` 写等待未重置 `TimerEpoch`，或循环内 `Interval::tick` 恒为 0ns。 |
| **深度死锁或竞争漏报**，或 `summary.json` 显示 `truncated: true` | `--state-limit 0 --threads 4`（或 `--por` 仅限纯全局死锁） | 消除 `50_000` 状态上限截断；注意不要在 `DataRace`/`CTL`/`Starvation` 下同时依赖 `--por`。 |
| **函数/库代码未进入模型（漏报）** | `--full --viz-callgraph` | 检查 `callgraph.dot` 是否缺失动态分发目标、外部 crate 封装或被 `should_ignore_function` 过滤的函数。 |
| 怀疑 net 约简误删 `--spec` 库所 | `--no-reduce --viz-petrinet` | 对比 `petrinet_raw.dot` 与 `petrinet.dot`，确认被引用 `Control` 库所是否被 `PropertyPreservingReducer` 融合消除。 |
