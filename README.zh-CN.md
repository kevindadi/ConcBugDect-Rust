# ConcBugDect-Rust

[![Release](https://img.shields.io/github/v/release/kevindadi/ConcBugDect-Rust?label=CLI)](https://github.com/kevindadi/ConcBugDect-Rust/releases/latest)
[![Toolchain](https://img.shields.io/badge/rustc-nightly--2026--11--30-orange)](rust-toolchain.toml)
[![License: MIT](https://img.shields.io/badge/license-MIT-blue.svg)](LICENSE)

> Language: [English](README.md) | **简体中文**

**ConcBugDect-Rust**（`pn` / `cargo pn`）是面向 Rust 的基于 Petri 网的静态并发缺陷检测器与时序模型检验工具。它作为 `rustc_private` 编译器包装器直接从 Rust MIR 提取编译器无关的并发中间表示（`CirProgram`）与全程序 k-CFA 指针指向索引（`PointsToIndex`），将同步与异步并发原语编译为有界 Place/Transition（P/T）Petri 网，并自动验证死锁、数据竞争、原子性违例、异步隐患、程序健全性、有界性及自定义时序逻辑规约（`PN001`–`PN050`）。

---

## 核心特性

- **严格双层隔离架构**：依赖 `rustc_private` 的 MIR 前端与指针分析引擎（`src/`）与纯 Rust 形式化验证后端（`crates/`）彻底解耦，所有编译器信息均通过可序列化的 `CirProgram` + `DiagnosticDb` 跨边界传递。
- **全程序域敏感 + 上下文敏感指针分析（`k`-CFA）**：支持定长数组 `ConstIndex` 与完备通配符 `Index` 监听、`union` 槽位折叠、基于 `CoroutineLayout` 的规范化 `CoroutineSavedLocal` 布局、上下文敏感的 `async fn` 协程环境绑定、`<Pin<Box<dyn Future>> as Future>::poll` 虚派发、过程内指针 SSA 以及增量 SCC/LCD Andersen 求解。
- **形式化 Petri 网验证引擎**：集成模块化函数摘要（`Pure`/`OpaqueWrapper`/`InlineLeaf`/`InlineGraph`）、保性质净网约简、性质敏感静态偏序约简（`PorMode`）、P-半流/LP 状态方程剪枝、结构化 Siphon/Trap 死锁证明与轻量级惰性谓词 CEGAR 精化。
- **可落地的离线多格式报告**：支持终端源码高亮（`ariadne`）、100% 离线自包含交互式 `report.html`、SARIF 2.1.0（`report.sarif`）、结构化 `summary.json`、Foata 最小化交错反例以及 Graphviz DOT 切片（`incident_<k>_slice.dot`）。

---

## 安装与快速开始

### 1. 前置工具链

工具依赖 `rustc_private`，工具链版本固定在 [`rust-toolchain.toml`](rust-toolchain.toml)：

```bash
rustup toolchain install nightly-2026-11-30 --component rustc-dev --component rust-src
```

### 2. 安装最新 CLI（`pn` 与 `cargo-pn`）

**方式 A — 通过 Cargo 直接从 GitHub Release 标签（`v0.3.0`）安装：**

```bash
cargo +nightly-2026-11-30 install --git https://github.com/kevindadi/ConcBugDect-Rust --tag v0.3.0 --locked
```

**方式 B — 从本地源码构建并安装：**

```bash
git clone https://github.com/kevindadi/ConcBugDect-Rust.git
cd ConcBugDect-Rust
cargo install --path . --locked
```

**方式 C — 下载预编译 CLI 压缩包：**

从 [GitHub Releases](https://github.com/kevindadi/ConcBugDect-Rust/releases/latest) 下载最新版本压缩包（如 `conc-bug-dect-v0.3.0-x86_64-pc-windows-msvc.zip`），解压 `cargo-pn` 与 `pn` 到 `PATH` 目录，并确保本机已通过 `rustup` 安装匹配的 `nightly-2026-11-30` 工具链（含 `rustc-dev`）。

验证安装：

```bash
cargo pn --version
cargo pn --help
```

> **动态库路径提示**：`cargo pn` 会自动查找同目录 `pn` 可执行文件并配置 `rustc` sysroot 动态库路径（Linux `LD_LIBRARY_PATH`、macOS `DYLD_LIBRARY_PATH`、Windows `PATH`）。若直接调用 `pn`，需手动将 `$(rustc --print sysroot)/lib`（Linux/macOS）或 `$(rustc --print sysroot)\bin`（Windows）加入动态库路径。

### 3. 运行并发检测

ConcBugDect-Rust 分析**可执行目标**（含 `fn main()` 的二进制或 `--examples` / `--example <NAME>`）；默认 `--expand-scope workspace` 会自动跨 crate 展开同工作区成员库。

```bash
# 对指定可执行 crate 执行默认死锁检测
cargo pn -p my_crate

# 开启全部检测模式、静态 POR、定时器截止期排序及多格式报告
cargo pn -p my_crate -m all --por --timer-order --format text,html,sarif

# 检测指定 example 示例二进制（自动展开同包库 crate）
cargo pn -p my_crate --example server_demo -m deadlock,async

# 验证自定义时序规约（支持 INV / CTL / LTL / Fair-CTL / Fair-LTL）
cargo pn -p my_crate -m check --spec "INV: !deadlocked"
cargo pn -p my_crate -m check --spec "CTL: AG(EF(finished))"

# 调整 k-CFA 深度并显式展开第三方依赖 crate
cargo pn -p my_crate -m all --pta-k 2 --expand-crates my_sync_dep --pn-analysis-dir tmp/out

# 批量检测基准目录
./detect.sh bench/tokio-async -m all --pn-analysis-dir=tmp/tokio          # Linux / macOS
.\detect.ps1 bench\tokio-async -m all --pn-analysis-dir tmp\tokio         # Windows PowerShell
```

产物默认输出至 `<pn-analysis-dir>/<crate_name>/`：
- `report.txt` — 带源码定位与最小化交错轨迹的终端诊断报告
- `report.html` — 纯离线自包含交互式 HTML 报告（无任何外链请求）
- `report.sarif` — 标准 SARIF 2.1.0 报告（适配 IDE / CI 代码扫描）
- `summary.json` / `report.json` — 结构化统计与缺陷详情
- `incident_<k>_slice.dot` — 第 `#k` 条缺陷的 Petri 网反例切片 DOT 图

---

## CLI 参数参考

### 分析模式（`-m` / `--mode`，支持逗号分隔或重复传参）

| 模式 | 说明 |
| --- | --- |
| `deadlock` *（默认）* | 全局死锁、环路死锁、局部死锁、重入加锁 `DoubleLock` 与丢失唤醒 `LostWakeup`（`PN001`–`PN005`） |
| `datarace` | 共享内存数据竞争（含 P-半流互斥锁免竞争代数证明，`PN010`） |
| `atomic` | 原子性违例（`AV1`–`AV3`、跨 `.await` 原子性违例、SC `WeakMP`，`PN020`） |
| `async` | 跨 `.await` 持有同步锁、关闭通道发送、取消安全、异步阻塞调用、通道关闭挂起（`PN040`–`PN044`） |
| `starvation` | Fair-CTL 饥饿检测（`PN006`） |
| `order` | 加解锁次序违例与重复解锁过度释放（`PN030`–`PN031`） |
| `soundness` | BSCC 活锁、WF-net 资源泄漏与 `main` 退出孤儿任务（`PN007`–`PN009`） |
| `boundedness` | 容量溢出、无界通道 Token Pump 与 $L_0$-死同步变迁（`PN011`–`PN012`） |
| `check` | 通过 `--spec` 或 `#[pn::spec]` 指定的自定义时序规约（`PN050`） |
| `all` | 同时运行 `deadlock`、`datarace`、`atomic`、`async`、`starvation`、`order` 与 `soundness` |
| `pointsto` | 仅执行指针分析并导出 `points_to_report.txt` |

### 常用选项

| 分类 | 参数 |
| --- | --- |
| **目标与输出** | `-p, --pn-crate <NAME>`、`--examples`、`--example <NAME>`、`--pn-analysis-dir <PATH>`、`--format text,html,sarif,json`、`--config <FILE>` |
| **指针分析** | `--pta-k <N>` *（默认 `1`，`0` 为上下文不敏感）*、`--alias-unknown-policy <conservative\|optimistic>` |
| **跨 Crate 展开** | `--expand-scope <workspace\|local>`、`--expand-crates <CRATES>`、`-l, --crate-whitelist <CRATES>`、`-b, --crate-blacklist <CRATES>`、`--full`、`--no-concurrent-roots` |
| **模型检验调优** | `--state-limit <N>` *（默认 `50000`，`0` 不限）*、`--threads <N>`、`--por`、`--timer-order`、`--cegar-iters <N>` *（默认 `4`）*、`--no-cegar`、`--no-summaries`、`--no-reduce`、`--no-state-eq-prune`、`--symbolic-check`、`--spec <FORMULA>` |
| **调试与可视化** | `--stop-after <mir\|callgraph\|pointsto\|petrinet\|stategraph>`、`--viz-mir`、`--viz-callgraph`、`--viz-pointsto`、`--viz-cir`、`--dump-cir-json`、`--dump-net-json`、`--export-unipn <json\|pnml\|tina\|lola>`、`--unipn-profile <lpn\|data>`、`--viz-petrinet`、`--viz-stategraph` |

---

## 检测规则一览（`PN001`–`PN050`）

| 规则码 | 缺陷类别 | 默认启用模式 |
| --- | --- | --- |
| `PN001`–`PN004` | 全局死锁、环路死锁、局部死锁、重入加锁（`DoubleLock`） | `deadlock`, `all` |
| `PN005` / `PN006` | `Condvar` / `Notify` 丢失唤醒（`LostWakeup`）、公平性饥饿（`Starvation`） | `deadlock` / `starvation`, `all` |
| `PN007`–`PN009` | 活锁（BSCC 无进展套索）、资源泄漏（WF-net 正常终止性）、孤儿后台任务 | `soundness`, `all` |
| `PN010` / `PN020` | 数据竞争（裸指针与 `Cell`/`RefCell`/`Rc`/`ptr::*` + P-不变量证明）、原子性违例（`AV1`–`AV3`/`.await`/SC `WeakMP`） | `datarace` / `atomic`, `all` |
| `PN011` / `PN012` | 容量溢出（过度释放、无界通道 Token Pump、`FuncStart(1)` 冲突）、$L_0$-死同步变迁 | `boundedness` |
| `PN030` / `PN031` | 加解锁次序违例（`unlock_before_lock`）、重复解锁过度释放（`OverRelease`） | `order`, `all` |
| `PN040`–`PN044` | 跨 `.await` 持有同步锁、关闭通道发送/死锁、`select!` 取消安全、异步阻塞调用、孤儿 `Sender` 挂起 | `async`, `all` |
| `PN050` | 自定义时序规约违例（`INV:` / `CTL:` / `LTL:` / `FAIR(...) =>` / `#[pn::spec]`） | `check` 或 `--spec` |

---

## 支持的并发原语

- **同步并发**：`std::sync::{Mutex, RwLock, Condvar, Barrier, Once, OnceLock, LazyLock}`、`parking_lot`、`spin`、`std::thread::{spawn, scope}`、`rayon`、`std::sync::mpsc`、`std::sync::atomic::Atomic*`（含 `AtomicPtr`）、裸指针（`*const`/`*mut`、`core::ptr::*`），以及通过可扩展 `SharedMemRecognizerRegistry` 识别的内部可变性原语（`Cell`/`RefCell`/`Rc::clone`）。
- **Tokio 异步**：`tokio::spawn`、`JoinHandle`、`tokio::join!`、`tokio::select!`（中段取消与 `CoroutineDrop`）、`tokio::time::{sleep, sleep_until, interval, timeout}`（可选 `--timer-order`）、`tokio::sync::{Mutex, RwLock, Semaphore, Barrier, Notify, mpsc, oneshot}` 与取消不安全异步 I/O（`read_exact`/`read_until`/`read_line`/`write_all`/`flush`）。

---

## 架构总览

```mermaid
flowchart LR
    SRC["Rust Crate / MIR"] -->|"src/ (rustc_private)"| CIR["pn-ir (CirProgram + PointsToIndex)"]
    CIR -->|"pn-model (7 PrimitiveModel)"| NET["CompiledNet"]
    NET -->|"pn-engine (Reduce / POR / BFS)"| SG["CsrStateGraph"]
    SG -->|"pn-check (LP / Siphon / CEGAR / CTL / LTL)"| FIND["PN001-PN050 Findings"]
    FIND -->|"pn-report (Foata / ariadne)"| OUT["text / html / sarif / json / slice.dot"]
```

| 层级 | 路径 | 编译器依赖 | 职责 |
| --- | --- | --- | --- |
| **驱动与 MIR 前端** | [`src/`](src/) | `rustc_private`（`nightly-2026-11-30`） | `pn`（`RUSTC_WRAPPER`）、`cargo-pn`、`PTACallbacks`、`CallGraph`、`CoroutineLayoutResolver`、`BlockingCollector`、`mir_to_cir`、可扩展 `SharedMemRecognizerRegistry`、全程序选择性 k-CFA `pta/` |
| **形式化分析后端** | [`crates/`](crates/) | 纯 Rust *（无 `rustc_private`）* | `pn-ir`（IR 与 `DiagnosticDb`）、`pn-model`（`AllocId` 资源规划、模块化摘要、7 类原语插件）、`pn-engine`（位压缩标记、约简、`PorMode` POR、并行 BFS）、`pn-check`（P-半流/LP 剪枝、Siphon/Trap 证明、惰性 CEGAR、CTL/LTL/ptLTL/DFA）、`pn-report`（Foata 精化、离线 HTML、SARIF 2.1.0） |

---

## 基准评测结果

仓库内置三套独立可执行基准测试集：

| 基准套件 | 覆盖规模 | 最新实测表现 |
| --- | --- | --- |
| **真实世界缺陷基准**（[`bench/real-bugs/`](bench/real-bugs/README.md)） | **39** 个真实并发缺陷（`31` 个核心协议缺陷 + `8` 个拓展 RustSec/无锁用例） | 核心集 **`25/31`** `DETECTED_CLEAN`、`2` `DETECTED_NOISY`、`4` `MISSED`、`0` 错误/超时 |
| **指针分析（PTA）基准**（[`bench/pta/`](bench/pta/README.md)） | **35** 个可执行 crate / **8** 大类（域敏感、k-CFA、所有权/值流、容器与摘要、间接/虚调用、扩展性、**5 个 Soundness 边界用例**、**7 个异步/Tokio 协程用例**） | `--strict-soundness` **100% 通过**（`k=0,1,2`）：**`64/64`** Must-Alias、**`75/75`** Summary、**`4/4`** Indirect；`k=1`/`k=2` 下 **`34/35` EXACT**（精度 `97.6%` / `98.8%`），35 个 crate 纯 PTA 总耗时仅 **`16.0 ms`** |
| **核心基准产物集**（[`bench/`](bench/README.md)） | **47** 个核心可执行基准（死锁、数据竞争、原子性、Tokio 异步、多 crate 工作区） | **`47/47`** 全部通过，附预生成 DOT 图与多格式报告 |

---

## 适用范围与设计约束

- **仅分析可执行目标**：要求存在 `tcx.entry_fn(())`（`fn main()` 二进制或 `--examples` / `--example <NAME>`）。独立库 crate 与 `--test` 测试 harness 会被安全跳过；库代码可通过可执行调用方配合 `--expand-scope workspace` / `--expand-crates` 展开分析。
- **MIR 保真静态拓扑**：每个 MIR 函数/闭包在静态 Petri 网中均编译为唯一子网（`FuncStart(1)` -> 基本块 -> `FuncEnd(1)`），仅对无环非协程小辅助函数执行声音的模块化内联（可用 `--no-summaries` 关闭）。
- **顺序一致性（SC）交错语义**：不建模硬件弱内存 StoreBuffer 重排；`PN020` 在 SC 交错轨迹上检查 Release/Acquire 内存序标注。
- **配置与输出路径注意事项**：未传 `--config` 时默认自动加载当前目录 `./pn.toml`；请勿在 `--pn-analysis-dir` 路径中包含 `/build/`（该子串用于跳过 Cargo build script）。

---

## 开发测试

```bash
# 1. 后端 5 个纯 Rust crate 快速单测（无需 rustc_private 运行时库）
cargo test -p pn-ir -p pn-model -p pn-engine -p pn-check -p pn-report

# 2. 前端库单测、MIR-to-Net 白盒一致性测试与端到端回归测试
#    (Linux: export LD_LIBRARY_PATH="$(rustc --print sysroot)/lib:$LD_LIBRARY_PATH")
#    (Windows PowerShell: $env:PATH = "$(rustc --print sysroot)\bin;$env:PATH")
cargo test --lib
cargo test --test mir_to_net -- --nocapture
cargo test --test regression -- --nocapture

# 3. 35-crate 指针分析基准测试（含严格 soundness 门禁）
./bench/pta/run_pta_bench.sh --k 0,1,2 --strict-soundness       # Linux / macOS
.\bench\pta\run_pta_bench.ps1 --k 0,1,2 --strict-soundness      # Windows PowerShell
```

---

## 文档与协同指南

- **详细设计文档**：[docs/zh-CN/README.md](docs/zh-CN/README.md)（[English Docs](docs/README.md)）— 包含 [总体架构](docs/zh-CN/architecture.md)、[MIR 与 PTA 前端](docs/zh-CN/mir-frontend-and-pta.md)、[Petri 网建模](docs/zh-CN/petri-net-modeling.md)、[验证引擎与报告](docs/zh-CN/verification-and-reporting.md)、[误报与漏报分析](docs/zh-CN/false-positives-and-negatives.md) 及 `docs/diagrams/*.mmd`。
- **AI Agent / 贡献指南**：[AGENTS.md](AGENTS.md)、[src/AGENTS.md](src/AGENTS.md)、[crates/AGENTS.md](crates/AGENTS.md)。

License: [MIT](LICENSE)
