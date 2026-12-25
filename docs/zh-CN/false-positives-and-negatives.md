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
| **FP-F1** | `type_param_groups` / `may_alias_via_type_param`（`src/memory/pta/adapter.rs`） | *（已缓解）* 仅限未解析的多态参数 | `type_param_groups` 现已限制仅对指向为空/未解析局部生效，且保留 `Arc`/`Rc`/`Box` 包装内层 ADT 名；`collapsed_receiver_points_to` 仅在 `base_pointees.is_empty()` 时回退 `stored_into`。无具体指向对象的多态泛型辅助函数仍可能合并同位置参数。 |
| **FP-F2** | k-CFA 堆分配上下文深度上限（`src/memory/pta/loc.rs`、`builder.rs`） | *（在 `pta_k` 深度内已缓解）* 嵌套深度 `> pta_k` 的工厂链仍合并锁 | `LocArena::heap_ctx` 现已为堆分配附带 `self.ctx`（并在 `CiKey::Heap { ctx: ContextId, .. }` 中保留），在 `pta_k`（默认 `1`）深度内可区分不同调用点经工厂函数创建的独立锁；超过 `pta_k` 层的工厂链仍保守合并。 |
| **FP-F3** | 数组/切片索引折叠与投影深度上限（`builder.rs:410-420`、`model/index.rs:28-35`、`loc.rs:20`） | `arr[0]` 与 `arr[1]` 混淆，引发假读写锁死锁或数据竞争 | `Index`/`ConstantIndex`/`Subslice` 统一折叠为 `ProjKind::Index`；`IndexModel` 直接将容器复制给返回值；`FIELD_DEPTH_CAP = 8` 截断更深路径。 |
| **FP-F4** | 过程内循环检测漏掉跨函数工厂调用（`src/memory/pta/builder.rs:299-357`） | 循环内调用工厂构造多把锁时出现假自死锁 | `compute_mir_loop_bbs` 仅标记当前函数循环体内部直接分配的堆为 `summary_nodes`，工厂返回的锁容量保持为 `1`。 |
| **FP-F5** | 通道按 `(ChannelKind, elem_ty)` 配对与分家族容量（`mir_to_cir.rs`） | 相同元素类型的独立通道混用令牌 | `detect_mpsc_bound` 现已区分 `tokio_mpsc`、`std_sync` 与 `has_std_unbounded`（忽略 `crossbeam_channel` 并用 `u16::try_from` 饱和转换），但 `pair_key` 仍基于 `(ChannelKind, elem_ty)` 而非 PTA 分配身份。 |
| **FP-F6** | 未建模的算术值比较与复杂表达式（`mir_to_cir.rs`） | 关联整数/堆条件（如 `Condvar` 的 `while !*started`）仍可能探索不可行路径 | 取反布尔、`2..=8` 变体 `enum` 判别式以及跨 `.await` 保存在协程状态中的 `bool` 现已按惰性谓词提取并接入 CEGAR（`--cegar-iters`，默认 `4`）；受锁保护的数据条件仍过近似为非确定分支。 |
| **FP-F7** | 动态 `Barrier::new(n)` 参与方（`mir_to_cir.rs`、`condvar_sync.rs`） | *（常量 `n` 已缓解）* | 常量 `Barrier::new(n)` 参与方现已传播至 `PrimitiveLocalTag::Barrier` 与 `BarrierWait`（分组内取 `.max().unwrap_or(2).max(1)`）；动态/运行时 `n` 仍默认按 `2` 建模。 |
| **FP-F8** | 单字段投影截断（`src/frontend/blocking.rs:373-379`、`src/memory/pointsto.rs:53-61`） | 嵌套结构体锁（如 `self.a.mu` 与 `self.b.mu`）误合并 | `DefSource::Borrow` 只保留最后一个 `Field` 索引，而 `AliasId::from_place` 只保留第一个。 |
| **FP-F9** | `UnknownModel` 将指针实参传播到返回值与兄弟 `&mut` 形参（`pta/model/unknown.rs`） | 无关实参污染返回值或 `&mut` 指向集 | 将指针实参拷贝至 `dest`、把兄弟指针实参写回 `mut_ref_args`，并通过专用 `CallNodes::fresh_ptr` 写入 `fresh_heap`（避免了 `nodes.dest` 自环回流）。 |
| **FP-F10** | `spawn_blocking` 归类（`src/config.rs`） | *（已修复）* | `default_async_spawn` 现匹配 `tokio...::spawn(?:_local)?\b`，不再将 `tokio::task::spawn_blocking` 误判为 `TokioTask`（`PN043`）。 |
| **FP-F11** | 循环内 `Interval::tick()` 恒取 `duration_ns = 0`（`mir_to_cir.rs`） | `--timer-order` 下周期滴答始终抢占其他定时器 | 按 `(iv_slot, bb_idx)` 计数，循环体内单处 `.tick().await` 永远处于 `tick_ord == 0`。 |
| **FP-F12** | 原子操作匹配与 `compare_exchange` 内存序（`mir_utils.rs`、`mir_to_cir.rs`） | *（已修复）* | Step 10 现要求 `::atomic::` 或 `is_atomic_ty` 接收者，5 参 `compare_exchange` 在 `ord_idx = 3` 读取 `success` 序；并已覆盖 `compare_exchange_weak` 与 `fetch_max`/`min`/`nand`/`update`。 |
| **FP-F13** | 其余非协程/非 `Sleep`/非 `Barrier` 的 `select!` 分支降级为 `ExternalReady`（`mir_to_cir.rs`） | 阻塞的 `mpsc::recv` / `Notify` 分支无条件获胜 | `select!` 现已精确建模 `Coroutine`、`BarrierWait` 与 `Timer`（`Sleep`）分支；其余未建模分支仍降级为无阻塞前置的 `ExternalReady`。 |

### 2.2 Petri 网建模层（`crates/pn-model/`）

| 编号 | 机制与源码位置 | 误报表现 | 精确根因 |
| --- | --- | --- | --- |
| **FP-M1** | 递归/组合子/重复 spawn 闭包的单实例 `CirFunc`（`plugin.rs`、`tasks.rs`） | 同一闭包被 spawn 两次或递归/组合子辅助函数仍共享 `FuncStart(1)` | 纯函数、无环分支图（`InlineGraph`）、`InlineLeaf` 与可重入 `OpaqueWrapper` 辅助函数现已由模块化摘要（`summary.rs`，可用 `--no-summaries` 关闭）在调用点就地展开；其余函数仍共用单实例 `FuncStart(cap=1)` / `FuncEnd(cap=1)`。 |
| **FP-M2** | 摘要 `RwLock` 写权重不减半 & 摘要 `Mutex` 上限 2（`sync_locks.rs:60-89`、`tokio_async.rs:73-95`） | 集合中同时锁定 2 把 `RwLock` 或 $\ge 3$ 把 `Mutex` 仍报假死锁 | 摘要 `RwLock` 写仍消耗全额 10 令牌；摘要 `Mutex` 容量仅设为 `2`。 |
| **FP-M3** | `Drop` 忽略结构体字段卫兵 & `LockRelease` 缺少兜底查表（`sync_locks.rs:230, 271`） | 保存在结构体字段中的 `MutexGuard` 析构未归还锁 | `CirTerminator::Drop { local }` 仅查询 `field: None`；`LockRelease` 未查 `lock_receiver_lookup`。 |
| **FP-M4** | `ScopedThread` 延后至 `FuncReturn` 才 join（`tasks.rs:69-90`） | 条件 spawn 线程分支导致函数返回阻塞，或作用域外假竞争 | 将所有作用域线程的 `c_end` 挂到 `ensure_return_exit`，而非作用域退出点。 |
| **FP-M5** | 循环内 `Vec<JoinHandle>` 仅弹出首个句柄（`tasks.rs:104-110`） | 循环 `for h in handles { h.await }` 误报死锁 | `vec_spawn_ends.pop_front()` 在降维期静态执行一次，循环体仅绑定第一个子任务 `c_end`。 |
| **FP-M6** | 单线程协作式异步与 `select!` 分支抢占交错（`tokio_async.rs:751-930`） | 单线程执行器上仅在 `.await` 间持有的同步锁被判竞争或假死锁 | 模型假定所有并发单元和 `select!` 分支均可在任意变迁处抢占交错，无单线程非抢占调度约束。 |
| **FP-M7** | `--timer-order` 死锁误报（`plugin.rs:1443-1486`） | 阻塞在满通道或 `Barrier` 上的任务卡死慢定时器；`TokioRwLockWrite` yield 遗漏 `ParkedWaiter` | 通道与 `Barrier` 等待未重置 `TimerEpoch`；`PendingContendYield` 现已接入 `writer_waiting_in`/`writer_waiting_inhibitor`，但仍遗漏 `TokioRwLockWrite` 的 `ParkedWaiter` 输入。 |
| **FP-M8** | `AsyncTimeout` 与 `UncommittedEffect`（`tokio_async.rs`、`plugin.rs`） | *（已缓解）* 非超时路径仍按无墙钟期限探索 `inner_func` | `AsyncTimeout` 现经 `PendingSelectCancel`/`SelectWinCancel` 与合成定时器竞速（可中段取消 `inner_func` 并释放卫兵）；`attach_uncommitted_effects_for_unit` 改用前向 BFS 检查副作用后是否可达挂起点，消除末次 `.await` 之后写入的 `PN042` 误报。 |
| **FP-M9** | 跨函数未知别名的保守合并（`alias_unifier.rs`） | 在 `--alias-unknown-policy conservative` 下，无 PTA 信息的跨函数同类原语被合并 | 当不存在 `field` / `array_idx` 冲突时合并不同函数内的未知来源键（可用 `--alias-unknown-policy optimistic` 关闭）。 |
| **FP-M10** | 无界通道在 16 处饱和 & `by_local` 字段规则 | >16 条未消费发送丢失 | `DEFAULT_CHANNEL_CAPACITY = 16`。空 `CoroutineDrop` 现直接发出 noop 连至 `func_end` 且以 `Inhibitor` 跳过弧串联 `step_p`；`by_local` 已禁止 `field: None` 桥接多个不同 `Some(f)` 字段。 |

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
| **FN-F1** | **`std::sync::Mutex::lock().unwrap()` 跨 `.await`**（`blocking.rs`） | *（已修复）* | 投影 `Assign` 移动（`!place.projection.is_empty()`）现入队 `pending_projected`，待全部基本块填充 `def_source` 后统一解析。 |
| **FN-F2** | **Unwind / Cleanup 覆盖不完整**（`callback.rs`、`mir_to_cir.rs`、`plugin.rs`） | `Assert` / 普通 `Drop` 隐式 panic 展开边与非锁 cleanup 路径被跳过 | 显式 `Panic`、`Call`、`LockAcquire`、`DropGlueCall` 现已保留 `unwind`，`plugin.rs` 对显式 panic、`can_unwind_funcs` 及含 `DropGlueCall`/`LockAcquire`/`LockRelease` 的 cleanup 块自动接通清理路径与 `func_unwind_ends`（`tikv-issue4686` 已修复）。`UnwindCompat::unwind_enabled_compat()` 仍默认返回 `false`，故 `Assert`/`Drop` 隐式展开与其余 cleanup 块仍被简化（发出 `CleanupPathSimplified`）。 |
| **FN-F3** | **按 `DefId` 单态化去重与多态泛型边界**（`mir_to_cir.rs`、`callback.rs`） | 泛型辅助函数第 2 个及以上实例被丢弃；纯多态模式下 trait 约束回调、泛型 `T::drop` 及泛型 `async fn<T>` 协程布局不可解析 | `seen_defs.insert(def_id)` 仅保留第 1 个单态化 `Instance`。独立 `lib` 现已默认补充 `tcx.mir_keys(())` 多态泛型 MIR（可用 `--no-polymorphic-lib` 关闭，经 `safe_*` 安全归一化/解析并跳过非具体参数的 `coroutine_layout`），同时支持通过 `--tests` / `--examples` / `--example <NAME>` 利用真实单态化测试与示例目标进行高精度验证。 |
| **FN-F4** | **间接调用与动态分发覆盖有限**（`callgraph.rs`、`pta/builder.rs`、`analysis.rs`） | 非 `Fn*` 的 `dyn Trait` 虚表方法、泛型函数指针、外部闭包的跨调用回调漏报 | 已支持经 `Instance::try_resolve` 解析具体 trait 实现、`std::thread::Scope::spawn`、本地 `Fn*` 闭包元组解包及 4 轮 PTA 间接求解；但 `dyn Trait` 虚表、泛型函数指针及非本地/泛型项仍会跳过。 |
| **FN-F5** | **`BlockingCollector` 单接收者链 & 残留别名缺口**（`blocking.rs`、`ownership.rs`、`pta/builder.rs`） | 条件分支选择锁、`IndexMut` 漏识别 | 已补齐 `Arc::clone` / `core::clone` 接收者追踪、聚合返回值/参数前缀字段传播、投影闭包捕获字段、`mem::replace`/`ptr::read` PTA，以及 `&Condvar` / `parking_lot::Condvar`（剥离 `TyKind::Ref`）；`resolve_guard_receiver` 仍只取首条链。 |
| **FN-F6** | **复合结构体 `Drop` 深度上限 8 & 第三方析构器**（`mir_to_cir.rs`、`callgraph.rs`） | 第三方 crate 析构器（或嵌套 > 深度 8）默认跳过 | `collect_custom_drop_defs_matching`（`MAX_CUSTOM_DROP_DEPTH = 8`）现遍历所有复合字段（并接入 `core::mem::drop`/`std::mem::drop`，生成 `DropGlueCall { callee_funcs: Vec<u32> }`）；`--expand-scope workspace` 下同 workspace 成员析构器已自动展开，第三方依赖析构器仍需 `--expand-crates` / `-l` 穿透。 |
| **FN-F7** | **共享内存与原子/通道/外部 crate 覆盖缺口** | 直接 `static mut`、原始 `UnsafeCell::get`、`NonNull`、`compare_exchange_weak`/`fence`/`fetch_update`、`flume`/`broadcast`/`watch`、>32 个捕获字段、以及未显式展开的第三方依赖内部并发逻辑 | `Cell`、`RefCell`、`Rc::clone`、`core::ptr::{read*,write*,replace,swap}` 与 `std::thread::Scope::spawn`/`join` 已接通，且默认 `--expand-scope workspace` 自动展开同 workspace 成员（遇建模原语 API 边界停止，亦可通过 `--expand-crates` / `-l` 穿透第三方 crate 并以 `-b` 排除）；其余路径仍未建模或被 `should_ignore_function` 跳过。 |

### 3.2 Petri 网建模层（`crates/pn-model/`）

| 编号 | 机制与源码位置 | 漏报表现 | 精确根因 |
| --- | --- | --- | --- |
| **FN-M1** | **多目标 may-alias 锁与 Tokio 接线**（`plugin.rs`、`sync_locks.rs`、`tokio_async.rs`） | *（锁与信号量已缓解）* | `multi_guard_held` / `multi_permit_held` 现跨 `LockAcquire`/`LockRelease`/`SemaphoreAcquire`/`SemaphoreRelease`/`Drop` 与 `select!` 取消跟踪多目标/兜底加解锁；`Condvar` / `Channel` 在部分路径仍取首个匹配。 |
| **FN-M2** | **可复用 `Barrier` 与 `OnceCall::init_func`**（`condvar_sync.rs`、`lib_audit.rs`） | *（常量/可解析情形已修复）* 动态 `Barrier::new(n)` 默认为 `2` | `Barrier` 现实现可复用多阶段重置语义（`arrived`/`released` + `trip_t`）并使用提取的常量 `parties`；`OnceCall` 展开 `init_func` 且在初始化期间阻塞重入调用，并纳入 `lib_audit` 可达性。 |
| **FN-M3** | **摘要 `Mutex` 容量 2 & 零容量/已关闭通道**（`sync_locks.rs`、`channels.rs`） | 集合内**同一个**元素上的 2 线程 AB-BA 死锁漏报 | 零容量 `sync_channel(0)` / `bounded(0)` 现已实现真交会握手（`rendezvous_ack`）并带有接收端关闭非阻塞边 `closed_t`（`Read(closed_flag, 1)`）；摘要 `Mutex` 容量 `2` 仍允许两线程同时持有同一索引元素锁。 |
| **FN-M4** | **单实例并发闭包 & `AsyncTimeout`**（`plugin.rs`、`summary.rs`、`tokio_async.rs`） | 同一工作闭包被 spawn 两次时的自竞争漏报 | `AsyncTimeout::inner_func` 现与合成定时器竞速并支持中段 `SelectWinCancel` 取消（`PN042` 已修复）；未摘要闭包仍共享 `FuncStart(cap=1)`。 |
| **FN-M5** | **`select!` 中 `UncommittedEffect` 覆盖**（`plugin.rs`、`tokio_async.rs`、`mir_to_cir.rs`） | *（`tokio::sync::Barrier::wait()` 已修复）* `CancelUnsafeIo`/`BarrierWait`/锁之外的其他取消不安全 Future 仍需显式前端建模 | `tokio::sync::Barrier::wait()` 现已接入异步降维（含 `select!` 内 `CirSelectBranch::BarrierWait`），跨 `BarrierArrive -> WaitWake` 追踪 `UncommittedEffect` 并在取消时清理 `ParkedWaiter`（`tokio-issue6493` 已稳定检出 `PN042` 与 `PN001`）。 |
| **FN-M6** | **缺少 `RuntimeWorkerPool` & 不透明回退** | Tokio/Rayon 线程池耗尽死锁漏报 | 尚未对执行器工作线程数建模（未知调用与未解析 `Join` 现已发出 `OpaqueCalleeSkipped` / `UnresolvedJoinTarget` 警告）。 |
| **FN-M7** | **`--timer-order` 时间语义简化与仅 SC 原子语义** | 顺序 `sleep` 累加超时、主任务前置定时器及硬件弱内存重排不在范围内 | `--timer-order` 比较单次字面时长而非累计墙钟截止时间；工具仅验证 SC 交错语义，已移除硬件弱内存写缓冲建模。 |

### 3.3 状态空间引擎、检测器与报告层（`pn-engine/`, `pn-check/`, `pn-report/`）

| 编号 | 机制与源码位置 | 漏报表现 | 精确根因 |
| --- | --- | --- | --- |
| **FN-E1** | `state_limit` 截断（`explore.rs`、`symbolic.rs`） | 大状态空间下深层非死锁性质仍受截断影响（`PN003`/`PN005` 抑制可达截断前沿的路径） | 默认上限 `50_000` 会停止显式 BFS；当开启死锁检查且在截断时未发现死锁（或开启 `--symbolic-check`）时，`analyze_deadlock_structurally` 会在 `N*` 上给出结构化 Siphon/Trap 结论（>256 库所或含特殊弧时记为 `Inconclusive`）。 |
| **FN-E2** | **弱饱和容量丢令牌 & `Weight == 0` 边界**（`explore.rs:122, 295-317`） | 上界溢出的重释放/写缓冲丢失，无法检测缓冲区超限 | 超出 `cap` 及 `BroadcastTo` 目标容量上限时静默饱和截断。 |
| **FN-E3** | 开启 `--por` 时的局部约简受限（`por.rs`） | 含非标准弧时会回退放弃部分 Ample 收缩 | 性质定制 `PorMode` 现已为 `Branching` 补齐单元素 C4 条件、为 `Branching`/`Liveness` 实施强 C3 环路条件，并将 Sleep-set 限定在 `Safety` 模式。 |
| **FN-C1** | **`PN001` 抑制 `PN002` & `PN003` 单证过滤**（`detectors.rs:393, 478, 533`） | 存在任意全局死锁时 `PN002`（以及同含全局死锁的 `PN003`）漏报 | 命中 `deadlock_states` 直接跳过 `PN002`；`PN002` 找到首个 `ContendWait` 即 `break`；`PN004` 忽略写者优先 RwLock 读-读重入。 |
| **FN-C2** | **`EvalContext` 有界多路径 `held_locks` BFS**（`eval_ctx.rs`） | *（每状态最多 16 组锁集合内已修复）* 同一状态超过 16 种不同持锁组合时舍弃超出部分 | `EvalContext::build` 现改为在 `(state, held_locks)` 乘积空间执行 BFS（每状态上限 `MAX_HELD_SETS_PER_STATE = 16`），并为 `PN004` / `PN040` 保存精确 `witness_prefix` 路径。 |
| **FN-C3** | **`PN020`/`PN030` 覆盖局限**（`detectors.rs`、`trace_automata.rs`） | SB/LB 硬件弱内存、按单元区分的次序违例漏报 | `PN044` 现已扩展 `AG(waiting -> EF(!waiting))` 扫描且 `run_async_await_av_dfa` 要求 `op2` 严格在挂起之后；`WeakMP` 仅在 SC 迹上检查 2 线程 MP 的 Release/Acquire 标注；`PN030` 的 `O(lock)` 不区分执行单元与重入次数。 |
| **FN-C4** | GBA/ptLTL 上限与 Fair-CTL 状态原子局限（`ltl.rs`、`ctl.rs`） | Fair-CTL 边公平性与超限 `--spec` 公式被跳过 | `ltl.rs` 中 `Nnf::X` 未写入 `old` 集合的缺陷已修复；Fair-CTL 仍仅支持状态原子命题，且 GBA（>512 状态、>48 `U`/`F`）/ ptLTL（>64 节点或混合过去/将来算子）超限时仍会跳过并警告。 |
| **FN-R1** | **Foata `commute_for_min_switches` 迹失真**（`refiner.rs`） | *（已修复）* | 绝不交换两个可观测事件，并在 `graph` 上重放重排后的序列验证边存在性与同步更新 `(from_state, to_state)`。 |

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
