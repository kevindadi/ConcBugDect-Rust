//! Configuration schema and TOML loader (`pn.toml`) for ConcBugDect-Rust.
//!
//! # Responsibilities
//! - Defines [`PnConfig`] controlling exploration limits, Petri-net reduction,
//!   POR, k-CFA pointer-analysis depth (`pta_k`), CEGAR iterations, modular
//!   function summaries, cross-crate MIR expansion scope, and user temporal specs.
//! - Centralizes all MIR `def_path_str` / type-path regex patterns under
//!   [`ApiPatternsConfig`] so primitive recognition is auditable and user-extensible.
//!
//! # Key Invariants
//! - `state_limit = 0` in TOML deserializes to `None` (unbounded exploration),
//!   matching `--state-limit 0` on the CLI.
//! - Async Tokio MPSC send patterns (`api_patterns.async_primitives.mpsc_send`)
//!   match only `async fn` bounded `Sender::send`, never synchronous
//!   `UnboundedSender::send` / `try_send` / `blocking_send`.

use anyhow::{Context, Result};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

#[derive(Debug, Deserialize, Serialize, Clone)]
pub struct PnConfig {
    /// State-space exploration cap. `None` (or `0` in TOML) means unbounded (risk of OOM on large crates).
    #[serde(
        default = "default_state_limit",
        deserialize_with = "deserialize_state_limit"
    )]
    pub state_limit: Option<usize>,
    /// Translate only functions reachable from the entry point (entry-directed mode); shrinks nets on large crates.
    #[serde(default = "default_true")]
    pub entry_reachable: bool,
    /// Reduce the Petri net before state-graph construction.
    #[serde(default = "default_reduce_net")]
    pub reduce_net: bool,
    /// Break CFG back edges at MIR level (legacy switch: `false` maps to `KeepAll`).
    #[serde(default = "default_true")]
    pub break_cfg_cycles: bool,
    /// CFG cycle retention policy for loop modeling (`resource_touching` by default).
    #[serde(default)]
    pub cycle_retention_policy: CycleRetentionPolicy,
    /// Enable partial-order reduction (POR) to skip redundant interleavings of independent transitions.
    #[serde(default)]
    pub por_enabled: bool,
    /// Also translate functions that use locks / atomics / semaphores / condition variables and their callees (fewer missed interleavings).
    #[serde(default = "default_true")]
    pub translate_concurrent_roots: bool,
    #[serde(default = "default_thread_spawn")]
    pub thread_spawn: Vec<String>,
    #[serde(default = "default_thread_join")]
    pub thread_join: Vec<String>,
    #[serde(default = "default_scope_spawn")]
    pub scope_spawn: Vec<String>,
    #[serde(default = "default_scope_join")]
    pub scope_join: Vec<String>,
    #[serde(default = "default_async_spawn")]
    pub async_spawn: Vec<String>,
    #[serde(default = "default_async_join")]
    pub async_join: Vec<String>,
    #[serde(default = "default_condvar_notify")]
    pub condvar_notify: Vec<String>,
    #[serde(default = "default_condvar_wait")]
    pub condvar_wait: Vec<String>,
    #[serde(default = "default_channel_send")]
    pub channel_send: Vec<String>,
    #[serde(default = "default_channel_recv")]
    pub channel_recv: Vec<String>,
    #[serde(default = "default_atomic_load")]
    pub atomic_load: Vec<String>,
    #[serde(default = "default_atomic_store")]
    pub atomic_store: Vec<String>,
    #[serde(default = "default_blocking_syscall")]
    pub blocking_syscall: Vec<String>,
    /// Unknown-alias policy: conservative (sound) treats Unknown as Possibly; optimistic treats Unknown as Unlikely.
    #[serde(default = "default_alias_unknown_policy")]
    pub alias_unknown_policy: AliasUnknownPolicy,
    /// Call-site sensitivity depth (k-CFA) for the pointer-analysis engine.
    /// `0` = context-insensitive; `1` (default) keeps the last call site.
    #[serde(default = "default_pta_k")]
    pub pta_k: usize,
    /// Number of parallel worker threads for state-space exploration (`1` = sequential).
    #[serde(default = "default_threads")]
    pub threads: usize,
    /// Enable LP state-equation pruning before model checking reachability targets.
    #[serde(default = "default_true")]
    pub state_eq_prune: bool,
    /// Enable explicit timer-epoch deadline ordering for `tokio::time::sleep` / `interval`.
    #[serde(default)]
    pub timer_ordering: bool,
    /// Named temporal logic specifications (`INV:` / `CTL:` / `LTL:`) from `pn.toml`.
    #[serde(default)]
    pub specs: BTreeMap<String, String>,
    /// Maximum CEGAR counterexample-guided lazy predicate refinement iterations (0 disables CEGAR).
    #[serde(default = "default_cegar_max_iters")]
    pub cegar_max_iters: usize,
    /// Enable modular Pure/InlineLeaf function summaries during Petri net lowering.
    #[serde(default = "default_true")]
    pub enable_modular_summaries: bool,
    /// Force running structural Siphon/Trap deadlock verification alongside explicit search.
    #[serde(default)]
    pub enable_symbolic_check: bool,
    /// Cross-crate MIR expansion scope: `workspace` (default) or `local`.
    #[serde(default)]
    pub expand_scope: CrateExpandScope,
    /// Explicit extra crate names whose MIR may be expanded across crate boundaries.
    #[serde(default)]
    pub expand_crates: Vec<String>,
    /// Structured MIR `def_path_str` / type-path regex rules for discovering
    /// concurrent roots, channel constructors/endpoints, sync primitives, and
    /// async runtime primitives without scattering hardcoded string checks.
    #[serde(default)]
    pub api_patterns: ApiPatternsConfig,
}

/// Structured configuration for MIR path-based concurrency primitive recognition.
///
/// Why path regexes are configured here instead of hardcoded in lowering passes:
/// 1. Rust MIR resolves public re-exports to internal crate module paths (for example,
///    `std::sync::Condvar::wait` lowers to `std::sync::poison::condvar::{impl}::wait`
///    and `tokio::sync::Mutex::lock` lowers to `tokio::sync::mutex::Mutex::lock`).
/// 2. Third-party concurrency libraries (`tokio`, `parking_lot`, `spin`, `rayon`,
///    `crossbeam`) have no compiler lang-items or diagnostic-items, so users and
///    maintainers can extend or override recognition purely through `pn.toml`.
#[derive(Debug, Deserialize, Serialize, Clone, Default)]
pub struct ApiPatternsConfig {
    /// Patterns used by `translate_concurrent_roots` to discover functions that
    /// touch concurrency primitives even when not directly reached from `main`.
    #[serde(default)]
    pub concurrent_roots: ConcurrentRootsConfig,
    /// Patterns recognizing channel constructors (for capacity/bound inference)
    /// and channel endpoint types (`Sender` / `SyncSender` / `Receiver`).
    #[serde(default)]
    pub channels: ChannelPatternsConfig,
    /// Patterns recognizing synchronous std/parking_lot primitive types & calls
    /// (condvars, barriers, `Once`/`OnceLock`, atomics, panic boundaries).
    #[serde(default)]
    pub sync_primitives: SyncPrimitivePatternsConfig,
    /// Patterns recognizing async runtime (`tokio`) lock, semaphore, notify,
    /// barrier, channel, timer, and cancel-unsafe I/O primitives.
    #[serde(default)]
    pub async_primitives: AsyncPrimitivePatternsConfig,
}

#[derive(Debug, Deserialize, Serialize, Clone)]
pub struct ConcurrentRootsConfig {
    /// Regexes matched against local variable type paths in a MIR body.
    #[serde(default = "default_concurrent_root_types")]
    pub local_types: Vec<String>,
    /// Regexes matched against direct call target `def_path_str`s in a MIR body.
    #[serde(default = "default_concurrent_root_calls")]
    pub call_paths: Vec<String>,
}

impl Default for ConcurrentRootsConfig {
    fn default() -> Self {
        Self {
            local_types: default_concurrent_root_types(),
            call_paths: default_concurrent_root_calls(),
        }
    }
}

#[derive(Debug, Deserialize, Serialize, Clone)]
pub struct ChannelPatternsConfig {
    /// Bounded Tokio MPSC channel constructors (first integer argument sets capacity).
    #[serde(default = "default_tokio_mpsc_bounded_ctor")]
    pub tokio_mpsc_bounded_ctor: Vec<String>,
    /// Bounded `std::sync::mpsc::sync_channel` constructors (capacity 0 = rendezvous).
    #[serde(default = "default_std_sync_channel_ctor")]
    pub std_sync_channel_ctor: Vec<String>,
    /// Unbounded `std::sync::mpsc::channel` constructors.
    #[serde(default = "default_std_mpsc_unbounded_ctor")]
    pub std_mpsc_unbounded_ctor: Vec<String>,
    #[serde(default = "default_std_mpsc_sender")]
    pub std_mpsc_sender: Vec<String>,
    #[serde(default = "default_std_mpsc_sync_sender")]
    pub std_mpsc_sync_sender: Vec<String>,
    #[serde(default = "default_std_mpsc_receiver")]
    pub std_mpsc_receiver: Vec<String>,
    #[serde(default = "default_tokio_mpsc_unbounded_sender")]
    pub tokio_mpsc_unbounded_sender: Vec<String>,
    #[serde(default = "default_tokio_mpsc_unbounded_receiver")]
    pub tokio_mpsc_unbounded_receiver: Vec<String>,
    #[serde(default = "default_tokio_mpsc_sender")]
    pub tokio_mpsc_sender: Vec<String>,
    #[serde(default = "default_tokio_mpsc_receiver")]
    pub tokio_mpsc_receiver: Vec<String>,
    #[serde(default = "default_tokio_oneshot_sender")]
    pub tokio_oneshot_sender: Vec<String>,
    #[serde(default = "default_tokio_oneshot_receiver")]
    pub tokio_oneshot_receiver: Vec<String>,
    #[serde(default = "default_tokio_oneshot_send")]
    pub tokio_oneshot_send: Vec<String>,
}

impl Default for ChannelPatternsConfig {
    fn default() -> Self {
        Self {
            tokio_mpsc_bounded_ctor: default_tokio_mpsc_bounded_ctor(),
            std_sync_channel_ctor: default_std_sync_channel_ctor(),
            std_mpsc_unbounded_ctor: default_std_mpsc_unbounded_ctor(),
            std_mpsc_sender: default_std_mpsc_sender(),
            std_mpsc_sync_sender: default_std_mpsc_sync_sender(),
            std_mpsc_receiver: default_std_mpsc_receiver(),
            tokio_mpsc_unbounded_sender: default_tokio_mpsc_unbounded_sender(),
            tokio_mpsc_unbounded_receiver: default_tokio_mpsc_unbounded_receiver(),
            tokio_mpsc_sender: default_tokio_mpsc_sender(),
            tokio_mpsc_receiver: default_tokio_mpsc_receiver(),
            tokio_oneshot_sender: default_tokio_oneshot_sender(),
            tokio_oneshot_receiver: default_tokio_oneshot_receiver(),
            tokio_oneshot_send: default_tokio_oneshot_send(),
        }
    }
}

#[derive(Debug, Deserialize, Serialize, Clone)]
pub struct SyncPrimitivePatternsConfig {
    #[serde(default = "default_condvar_types")]
    pub condvar_types: Vec<String>,
    #[serde(default = "default_barrier_types")]
    pub barrier_types: Vec<String>,
    #[serde(default = "default_barrier_new")]
    pub barrier_new: Vec<String>,
    #[serde(default = "default_sync_barrier_wait")]
    pub sync_barrier_wait: Vec<String>,
    #[serde(default = "default_once_types")]
    pub once_types: Vec<String>,
    #[serde(default = "default_once_call")]
    pub once_call: Vec<String>,
    #[serde(default = "default_atomic_types")]
    pub atomic_types: Vec<String>,
    #[serde(default = "default_panic_calls")]
    pub panic_calls: Vec<String>,
}

impl Default for SyncPrimitivePatternsConfig {
    fn default() -> Self {
        Self {
            condvar_types: default_condvar_types(),
            barrier_types: default_barrier_types(),
            barrier_new: default_barrier_new(),
            sync_barrier_wait: default_sync_barrier_wait(),
            once_types: default_once_types(),
            once_call: default_once_call(),
            atomic_types: default_atomic_types(),
            panic_calls: default_panic_calls(),
        }
    }
}

#[derive(Debug, Deserialize, Serialize, Clone)]
pub struct AsyncPrimitivePatternsConfig {
    #[serde(default = "default_tokio_mutex_lock")]
    pub mutex_lock: Vec<String>,
    #[serde(default = "default_tokio_rwlock_read")]
    pub rwlock_read: Vec<String>,
    #[serde(default = "default_tokio_rwlock_write")]
    pub rwlock_write: Vec<String>,
    #[serde(default = "default_tokio_guard_types")]
    pub guard_types: Vec<String>,
    #[serde(default = "default_tokio_semaphore_types")]
    pub semaphore_types: Vec<String>,
    #[serde(default = "default_tokio_semaphore_permit_types")]
    pub semaphore_permit_types: Vec<String>,
    #[serde(default = "default_tokio_semaphore_new")]
    pub semaphore_new: Vec<String>,
    #[serde(default = "default_tokio_semaphore_acquire")]
    pub semaphore_acquire: Vec<String>,
    #[serde(default = "default_tokio_notify_types")]
    pub notify_types: Vec<String>,
    #[serde(default = "default_tokio_notify_wait")]
    pub notify_wait: Vec<String>,
    #[serde(default = "default_tokio_notify_signal_one")]
    pub notify_signal_one: Vec<String>,
    #[serde(default = "default_tokio_notify_signal_all")]
    pub notify_signal_all: Vec<String>,
    #[serde(default = "default_tokio_barrier_wait")]
    pub barrier_wait: Vec<String>,
    #[serde(default = "default_tokio_mpsc_send")]
    pub mpsc_send: Vec<String>,
    #[serde(default = "default_tokio_mpsc_recv")]
    pub mpsc_recv: Vec<String>,
    #[serde(default = "default_tokio_timer_sleep")]
    pub timer_sleep: Vec<String>,
    #[serde(default = "default_tokio_timer_interval")]
    pub timer_interval: Vec<String>,
    #[serde(default = "default_tokio_timer_interval_tick")]
    pub timer_interval_tick: Vec<String>,
    #[serde(default = "default_tokio_timer_timeout")]
    pub timer_timeout: Vec<String>,
    #[serde(default = "default_tokio_cancel_unsafe_io")]
    pub cancel_unsafe_io: Vec<String>,
}

impl Default for AsyncPrimitivePatternsConfig {
    fn default() -> Self {
        Self {
            mutex_lock: default_tokio_mutex_lock(),
            rwlock_read: default_tokio_rwlock_read(),
            rwlock_write: default_tokio_rwlock_write(),
            guard_types: default_tokio_guard_types(),
            semaphore_types: default_tokio_semaphore_types(),
            semaphore_permit_types: default_tokio_semaphore_permit_types(),
            semaphore_new: default_tokio_semaphore_new(),
            semaphore_acquire: default_tokio_semaphore_acquire(),
            notify_types: default_tokio_notify_types(),
            notify_wait: default_tokio_notify_wait(),
            notify_signal_one: default_tokio_notify_signal_one(),
            notify_signal_all: default_tokio_notify_signal_all(),
            barrier_wait: default_tokio_barrier_wait(),
            mpsc_send: default_tokio_mpsc_send(),
            mpsc_recv: default_tokio_mpsc_recv(),
            timer_sleep: default_tokio_timer_sleep(),
            timer_interval: default_tokio_timer_interval(),
            timer_interval_tick: default_tokio_timer_interval_tick(),
            timer_timeout: default_tokio_timer_timeout(),
            cancel_unsafe_io: default_tokio_cancel_unsafe_io(),
        }
    }
}

/// Default scope for cross-crate MIR expansion in call-graph and CIR construction.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize, Serialize, Default)]
#[serde(rename_all = "lowercase")]
pub enum CrateExpandScope {
    /// Expand only the target crate currently being analyzed (`LOCAL_CRATE`).
    Local,
    /// Automatically expand sibling Cargo workspace members, stopping at modeled primitive boundaries.
    #[default]
    Workspace,
}

/// CFG back-edge retention policy for MIR -> CIR translation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize, Serialize, Default)]
#[serde(rename_all = "snake_case")]
pub enum CycleRetentionPolicy {
    /// Cut every CFG back-edge cleanly (legacy acyclic abstraction).
    BreakAll,
    /// Retain natural loops whose blocks touch concurrency resources, atomics,
    /// awaits, spawns/joins, or shared memory; cut pure arithmetic loops.
    #[default]
    ResourceTouching,
    /// Retain all CFG back-edges.
    KeepAll,
}

/// Policy for pointer-analysis results that are Unknown.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize, Serialize, Default)]
#[serde(rename_all = "lowercase")]
pub enum AliasUnknownPolicy {
    /// Conservative (sound): Unknown ⇒ Possibly (add arcs); fewer false negatives, possibly more false positives.
    #[default]
    Conservative,
    /// Optimistic: Unknown ⇒ Unlikely (omit arcs); fewer false positives, possibly more false negatives.
    Optimistic,
}

impl Default for PnConfig {
    fn default() -> Self {
        Self {
            state_limit: default_state_limit(),
            entry_reachable: true,
            reduce_net: default_reduce_net(),
            break_cfg_cycles: default_true(),
            cycle_retention_policy: CycleRetentionPolicy::default(),
            por_enabled: false,
            translate_concurrent_roots: default_true(),
            thread_spawn: default_thread_spawn(),
            thread_join: default_thread_join(),
            scope_spawn: default_scope_spawn(),
            scope_join: default_scope_join(),
            async_spawn: default_async_spawn(),
            async_join: default_async_join(),
            condvar_notify: default_condvar_notify(),
            condvar_wait: default_condvar_wait(),
            channel_send: default_channel_send(),
            channel_recv: default_channel_recv(),
            atomic_load: default_atomic_load(),
            atomic_store: default_atomic_store(),
            blocking_syscall: default_blocking_syscall(),
            alias_unknown_policy: default_alias_unknown_policy(),
            pta_k: default_pta_k(),
            threads: default_threads(),
            state_eq_prune: true,
            timer_ordering: false,
            specs: BTreeMap::new(),
            cegar_max_iters: default_cegar_max_iters(),
            enable_modular_summaries: true,
            enable_symbolic_check: false,
            expand_scope: CrateExpandScope::default(),
            expand_crates: Vec::new(),
            api_patterns: ApiPatternsConfig::default(),
        }
    }
}

fn default_cegar_max_iters() -> usize {
    4
}

fn default_threads() -> usize {
    1
}

fn default_alias_unknown_policy() -> AliasUnknownPolicy {
    AliasUnknownPolicy::Conservative
}

fn default_pta_k() -> usize {
    1
}

impl PnConfig {
    /// Resolve the effective CFG cycle retention policy, preserving backward
    /// compatibility when `break_cfg_cycles = false` is set explicitly.
    pub fn effective_cycle_policy(&self) -> CycleRetentionPolicy {
        if !self.break_cfg_cycles
            && self.cycle_retention_policy == CycleRetentionPolicy::ResourceTouching
        {
            CycleRetentionPolicy::KeepAll
        } else {
            self.cycle_retention_policy
        }
    }

    pub fn load_from_file<P: AsRef<Path>>(path: P) -> Result<Self> {
        let path = path.as_ref();
        if !path.exists() {
            return Ok(Self::default());
        }
        let content = fs::read_to_string(path)
            .with_context(|| format!("Failed to read config file: {:?}", path))?;
        let config: PnConfig = toml::from_str(&content)
            .with_context(|| format!("Failed to parse config file: {:?}", path))?;
        Ok(config)
    }
}

fn default_state_limit() -> Option<usize> {
    Some(50_000)
}

/// Normalize `state_limit = 0` in TOML to `None` (unlimited), consistent with
/// `--state-limit 0` and the documented `pn.toml` contract.
fn deserialize_state_limit<'de, D>(deserializer: D) -> std::result::Result<Option<usize>, D::Error>
where
    D: serde::Deserializer<'de>,
{
    let val = Option::<usize>::deserialize(deserializer)?;
    Ok(match val {
        Some(0) => None,
        other => other,
    })
}

fn default_true() -> bool {
    true
}

fn default_reduce_net() -> bool {
    true
}

// Default values matching original hardcoded patterns
fn default_thread_spawn() -> Vec<String> {
    vec![
        r"std::thread[:a-zA-Z0-9_#\{\}]*::spawn".to_string(),
        r"rayon::spawn".to_string(),
    ]
}

fn default_thread_join() -> Vec<String> {
    vec![
        r"std::thread[:a-zA-Z0-9_#\{\}]*::join".to_string(),
        r"std::thread::JoinHandle::try_join".to_string(),
    ]
}

fn default_scope_spawn() -> Vec<String> {
    vec![
        r"std::thread::scoped[:a-zA-Z0-9_#\{\}]*::spawn".to_string(),
        r"std::thread::Scope[:a-zA-Z0-9_#\{\}]*::spawn".to_string(),
        r"std::thread::scope::Scope::spawn".to_string(),
        r"crossbeam::scope::Scope::spawn".to_string(),
        r"rayon::scope::Scope::spawn".to_string(),
    ]
}

fn default_scope_join() -> Vec<String> {
    vec![
        r"std::thread::scoped[:a-zA-Z0-9_#\{\}]*::join".to_string(),
        r"std::thread::ScopedJoinHandle[:a-zA-Z0-9_#\{\}]*::join".to_string(),
        r"std::thread::scope::Scope::join".to_string(),
        r"crossbeam::scope::Scope::join".to_string(),
        r"rayon::scope::Scope::join".to_string(),
    ]
}

fn default_async_spawn() -> Vec<String> {
    vec![
        r"tokio[:a-zA-Z0-9_#\{\}]*::spawn(?:_local)?\b".to_string(),
        r"async_std[:a-zA-Z0-9_#\{\}]*::spawn".to_string(),
        r"smol[:a-zA-Z0-9_#\{\}]*::spawn".to_string(),
    ]
}

fn default_async_join() -> Vec<String> {
    vec![
        // `.await` on a `JoinHandle` lowers to polling the handle future, so the
        // join site surfaces as the handle's `Future::poll` in MIR.
        r"tokio::task::JoinHandle[:a-zA-Z0-9_#\{\}]*::poll".to_string(),
        r"async_std::task::JoinHandle[:a-zA-Z0-9_#\{\}]*::poll".to_string(),
    ]
}

fn default_condvar_notify() -> Vec<String> {
    vec![
        // std::sync::Condvar::notify_one / notify_all (public API).
        // std delegates to the internal `poison::condvar::{impl}::notify_*` impl,
        // which is what actually shows up in MIR.
        r"std::sync::(?:Condvar|poison::condvar)[:a-zA-Z0-9_#\{\}]*::notify".to_string(),
        // parking_lot::Condvar delegates to `parking_lot::condvar::{impl}::notify_*` in MIR.
        r"parking_lot::(?:Condvar|condvar)[:a-zA-Z0-9_#\{\}]*::notify_(?:one|all)\b".to_string(),
    ]
}

fn default_condvar_wait() -> Vec<String> {
    vec![
        // std::sync::Condvar::wait / wait_while / wait_timeout* (public API).
        // std delegates to the internal `poison::condvar::{impl}::wait*` impl,
        // which is what actually shows up in MIR.
        r"std::sync::(?:Condvar|poison::condvar)[:a-zA-Z0-9_#\{\}]*::wait".to_string(),
        // parking_lot::Condvar delegates to `parking_lot::condvar::{impl}::wait*` in MIR.
        r"parking_lot::(?:Condvar|condvar)[:a-zA-Z0-9_#\{\}]*::wait(?:_(?:for|until|while(?:_(?:for|until))?))?\b".to_string(),
    ]
}

fn default_channel_send() -> Vec<String> {
    vec![
        r"mpsc[:a-zA-Z0-9_#\{\}]*::(?:try_|blocking_)?send\b".to_string(),
        r"crossbeam(?:_channel|::channel)[:a-zA-Z0-9_#\{\}]*::(?:try_)?send\b".to_string(),
    ]
}

fn default_channel_recv() -> Vec<String> {
    vec![
        r"mpsc[:a-zA-Z0-9_#\{\}]*::(?:try_|blocking_)?recv(?:_timeout|_deadline)?\b".to_string(),
        r"crossbeam(?:_channel|::channel)[:a-zA-Z0-9_#\{\}]*::(?:try_)?recv(?:_timeout|_deadline)?\b"
            .to_string(),
    ]
}

fn default_atomic_load() -> Vec<String> {
    vec![r"atomic[:a-zA-Z0-9]*::load".to_string()]
}

fn default_atomic_store() -> Vec<String> {
    vec![r"atomic[:a-zA-Z0-9]*::store".to_string()]
}

fn default_blocking_syscall() -> Vec<String> {
    vec![
        r"std::thread::sleep\b".to_string(),
        r"std::fs::(?:read|read_to_string|write|File::open|File::create|metadata|copy|remove_file|create_dir)".to_string(),
        r"std::net::(?:TcpStream::connect|TcpListener::bind|TcpListener::accept|UdpSocket::bind)".to_string(),
        r"std::process::Command::(?:output|status)".to_string(),
    ]
}

fn default_concurrent_root_types() -> Vec<String> {
    vec![
        r"::sync::atomic::".to_string(),
        r"\bmpsc::".to_string(),
        r"\boneshot::".to_string(),
        r"tokio::sync::".to_string(),
        r"\bBarrier\b".to_string(),
        r"\bOnce(?:Lock)?\b".to_string(),
        r"MutexGuard".to_string(),
        r"RwLock".to_string(),
    ]
}

fn default_concurrent_root_calls() -> Vec<String> {
    vec![
        r"tokio::".to_string(),
        r"std::thread".to_string(),
        r"sync::".to_string(),
    ]
}

fn default_tokio_mpsc_bounded_ctor() -> Vec<String> {
    vec![r"tokio::sync::mpsc.*::channel$".to_string()]
}

fn default_std_sync_channel_ctor() -> Vec<String> {
    vec![r"^std::sync::mpsc::sync_channel\b".to_string()]
}

fn default_std_mpsc_unbounded_ctor() -> Vec<String> {
    vec![r"^std::sync::mpsc::channel\b".to_string()]
}

fn default_std_mpsc_sender() -> Vec<String> {
    vec![r"^std::sync::mpsc::Sender\b".to_string()]
}

fn default_std_mpsc_sync_sender() -> Vec<String> {
    vec![r"^std::sync::mpsc::SyncSender\b".to_string()]
}

fn default_std_mpsc_receiver() -> Vec<String> {
    vec![r"^std::sync::mpsc::Receiver\b".to_string()]
}

fn default_tokio_mpsc_unbounded_sender() -> Vec<String> {
    vec![r"tokio::sync::mpsc.*UnboundedSender$".to_string()]
}

fn default_tokio_mpsc_unbounded_receiver() -> Vec<String> {
    vec![r"tokio::sync::mpsc.*UnboundedReceiver$".to_string()]
}

fn default_tokio_mpsc_sender() -> Vec<String> {
    vec![r"tokio::sync::mpsc.*::Sender$".to_string()]
}

fn default_tokio_mpsc_receiver() -> Vec<String> {
    vec![r"tokio::sync::mpsc.*::Receiver$".to_string()]
}

fn default_tokio_oneshot_sender() -> Vec<String> {
    vec![r"tokio::sync::oneshot.*::Sender\b".to_string()]
}

fn default_tokio_oneshot_receiver() -> Vec<String> {
    vec![r"tokio::sync::oneshot.*::Receiver\b".to_string()]
}

fn default_tokio_oneshot_send() -> Vec<String> {
    vec![r"tokio::sync::oneshot::Sender.*::send$".to_string()]
}

fn default_condvar_types() -> Vec<String> {
    vec![
        r"^std::sync::(?:poison::condvar::)?Condvar\b".to_string(),
        r"^parking_lot::(?:condvar::)?Condvar\b".to_string(),
    ]
}

fn default_barrier_types() -> Vec<String> {
    vec![
        r"^std::sync::(?:barrier::)?Barrier$".to_string(),
        r"^tokio::sync::(?:barrier::)?Barrier$".to_string(),
    ]
}

fn default_barrier_new() -> Vec<String> {
    vec![
        r"^std::sync::(?:barrier::)?Barrier.*::new$".to_string(),
        r"^tokio::sync::(?:barrier::)?Barrier.*::new$".to_string(),
    ]
}

fn default_sync_barrier_wait() -> Vec<String> {
    vec![r"^std::sync::(?:barrier::)?Barrier.*::wait$".to_string()]
}

fn default_once_types() -> Vec<String> {
    vec![
        r"^std::sync::(?:(?:once|once_lock)::)?(?:Once|OnceLock)\b".to_string(),
    ]
}

fn default_once_call() -> Vec<String> {
    vec![
        r"::Once::call_once$".to_string(),
        r"::OnceLock.*::get_or_init$".to_string(),
    ]
}

fn default_atomic_types() -> Vec<String> {
    vec![r"::sync::atomic::Atomic".to_string()]
}

fn default_panic_calls() -> Vec<String> {
    vec![
        r"core::panicking::".to_string(),
        r"core::panic".to_string(),
        r"std::panicking::begin_panic".to_string(),
        r"std::rt::begin_panic".to_string(),
    ]
}

fn default_tokio_mutex_lock() -> Vec<String> {
    vec![r"tokio::sync::(?:mutex::)?Mutex.*::lock(?:_owned)?$".to_string()]
}

fn default_tokio_rwlock_read() -> Vec<String> {
    vec![r"tokio::sync::(?:rwlock::)?RwLock.*::read(?:_owned)?$".to_string()]
}

fn default_tokio_rwlock_write() -> Vec<String> {
    vec![r"tokio::sync::(?:rwlock::)?RwLock.*::write(?:_owned)?$".to_string()]
}

fn default_tokio_guard_types() -> Vec<String> {
    vec![r"tokio::sync::.*(?:MutexGuard|RwLockReadGuard|RwLockWriteGuard)".to_string()]
}

fn default_tokio_semaphore_types() -> Vec<String> {
    vec![r"^tokio::sync::(?:semaphore::)?Semaphore$".to_string()]
}

fn default_tokio_semaphore_permit_types() -> Vec<String> {
    vec![r"tokio::sync::.*SemaphorePermit".to_string()]
}

fn default_tokio_semaphore_new() -> Vec<String> {
    vec![r"tokio::sync::(?:semaphore::)?Semaphore.*::(?:const_)?new$".to_string()]
}

fn default_tokio_semaphore_acquire() -> Vec<String> {
    vec![r"tokio::sync::(?:semaphore::)?Semaphore.*::acquire(?:_many)?(?:_owned)?$".to_string()]
}

fn default_tokio_notify_types() -> Vec<String> {
    vec![r"tokio::sync::(?:notify::)?Notify\b".to_string()]
}

fn default_tokio_notify_wait() -> Vec<String> {
    vec![r"tokio::sync::(?:notify::)?Notify.*::notified$".to_string()]
}

fn default_tokio_notify_signal_one() -> Vec<String> {
    vec![r"tokio::sync::(?:notify::)?Notify.*::notify_one$".to_string()]
}

fn default_tokio_notify_signal_all() -> Vec<String> {
    vec![r"tokio::sync::(?:notify::)?Notify.*::notify_waiters$".to_string()]
}

fn default_tokio_barrier_wait() -> Vec<String> {
    vec![r"tokio::sync::(?:barrier::)?Barrier.*::wait$".to_string()]
}

fn default_tokio_mpsc_send() -> Vec<String> {
    // Only bounded `Sender::send` is an `async fn` returning a `Future`;
    // `UnboundedSender::send`, `try_send`, and `blocking_send` are synchronous.
    vec![r"tokio::sync::mpsc::(?:bounded::)?Sender.*::send$".to_string()]
}

fn default_tokio_mpsc_recv() -> Vec<String> {
    vec![r"tokio::sync::mpsc.*::recv$".to_string()]
}

fn default_tokio_timer_sleep() -> Vec<String> {
    vec![r"tokio::time::(?:.*::)?sleep(?:_until)?$".to_string()]
}

fn default_tokio_timer_interval() -> Vec<String> {
    vec![r"tokio::time::(?:.*::)?interval(?:_at)?$".to_string()]
}

fn default_tokio_timer_interval_tick() -> Vec<String> {
    vec![r"tokio::time::(?:interval::)?Interval.*::tick$".to_string()]
}

fn default_tokio_timer_timeout() -> Vec<String> {
    vec![r"tokio::time::timeout".to_string()]
}

fn default_tokio_cancel_unsafe_io() -> Vec<String> {
    vec![r"tokio::io::(?:.*::)?(?:read_exact|read_until|read_line|write_all|flush)$".to_string()]
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::Path;

    #[test]
    fn root_pn_toml_regexes_match_std_paths() {
        let toml_path = Path::new(env!("CARGO_MANIFEST_DIR")).join("pn.toml");
        let cfg = PnConfig::load_from_file(&toml_path).expect("root pn.toml should parse");
        let regex = crate::frontend::KeyApiRegex::new(&cfg);
        assert!(regex.thread_spawn.is_match("std::thread::spawn"));
        assert!(regex.thread_join.is_match("std::thread::JoinHandle::join"));
        assert!(regex.condvar_wait.is_match("std::sync::Condvar::wait"));
        assert!(regex.condvar_notify.is_match("std::sync::Condvar::notify_one"));
        assert!(regex.channel_send.is_match("std::sync::mpsc::Sender::send"));
        assert!(regex.channel_recv.is_match("std::sync::mpsc::Receiver::recv"));
        assert!(regex.atomic_load.is_match("core::sync::atomic::AtomicUsize::load"));
        assert!(regex.atomic_store.is_match("core::sync::atomic::AtomicUsize::store"));
    }

    #[test]
    fn root_pn_toml_regexes_match_parking_lot_condvar() {
        let toml_path = Path::new(env!("CARGO_MANIFEST_DIR")).join("pn.toml");
        let cfg = PnConfig::load_from_file(&toml_path).expect("root pn.toml should parse");
        for regex in [
            crate::frontend::KeyApiRegex::new(&cfg),
            crate::frontend::KeyApiRegex::new(&PnConfig::default()),
        ] {
            for wait_path in [
                "parking_lot::Condvar::wait",
                "parking_lot::condvar::{impl#1}::wait",
                "parking_lot::condvar::{impl#1}::wait_for",
                "parking_lot::condvar::{impl#1}::wait_until",
                "parking_lot::condvar::{impl#1}::wait_while",
                "parking_lot::condvar::{impl#1}::wait_while_for",
                "parking_lot::condvar::{impl#1}::wait_while_until",
            ] {
                assert!(
                    regex.condvar_wait.is_match(wait_path),
                    "expected condvar_wait to match `{wait_path}`"
                );
            }
            assert!(
                !regex
                    .condvar_wait
                    .is_match("parking_lot::condvar::{impl#1}::wait_until_internal")
            );
            for notify_path in [
                "parking_lot::Condvar::notify_one",
                "parking_lot::condvar::{impl#1}::notify_one",
                "parking_lot::condvar::{impl#1}::notify_all",
            ] {
                assert!(
                    regex.condvar_notify.is_match(notify_path),
                    "expected condvar_notify to match `{notify_path}`"
                );
            }
            assert!(
                !regex
                    .condvar_notify
                    .is_match("parking_lot::condvar::{impl#1}::notify_one_slow")
            );
        }
    }

    #[test]
    fn root_pn_toml_and_default_api_patterns_match_primitives() {
        use crate::frontend::api_regex::{ChannelCtorKind, ChannelEndpointFamily, KeyApiRegex};
        use pn_backend::ir::{ChannelEndpoint, FutureAcquireKind};

        let toml_path = Path::new(env!("CARGO_MANIFEST_DIR")).join("pn.toml");
        let cfg = PnConfig::load_from_file(&toml_path).expect("root pn.toml should parse");

        for regex in [KeyApiRegex::new(&cfg), KeyApiRegex::new(&PnConfig::default())] {
            // Concurrent root discovery
            assert!(regex.is_concurrent_root_type("std::sync::atomic::AtomicUsize"));
            assert!(regex.is_concurrent_root_type("tokio::sync::Mutex<u32>"));
            assert!(regex.is_concurrent_root_type("std::sync::Barrier"));
            assert!(regex.is_concurrent_root_type("std::sync::OnceLock<String>"));
            assert!(!regex.is_concurrent_root_type("std::vec::Vec<u32>"));
            assert!(regex.is_concurrent_root_call("tokio::task::spawn"));
            assert!(regex.is_concurrent_root_call("std::thread::spawn"));
            assert!(!regex.is_concurrent_root_call("alloc::vec::Vec::push"));

            // Channel constructors
            assert_eq!(
                regex.classify_channel_constructor("tokio::sync::mpsc::channel"),
                Some(ChannelCtorKind::TokioMpscBounded)
            );
            assert_eq!(
                regex.classify_channel_constructor("tokio::sync::mpsc::bounded::channel"),
                Some(ChannelCtorKind::TokioMpscBounded)
            );
            assert_eq!(
                regex.classify_channel_constructor("tokio::sync::mpsc::unbounded_channel"),
                None
            );
            assert_eq!(
                regex.classify_channel_constructor("std::sync::mpsc::sync_channel"),
                Some(ChannelCtorKind::StdSyncChannel)
            );
            assert_eq!(
                regex.classify_channel_constructor("std::sync::mpsc::channel"),
                Some(ChannelCtorKind::StdMpscUnbounded)
            );

            // Channel endpoint types
            assert_eq!(
                regex.classify_channel_endpoint("std::sync::mpsc::Sender"),
                Some((ChannelEndpointFamily::StdMpsc, ChannelEndpoint::Sender))
            );
            assert_eq!(
                regex.classify_channel_endpoint("std::sync::mpsc::SyncSender"),
                Some((ChannelEndpointFamily::StdSyncChannel, ChannelEndpoint::Sender))
            );
            assert_eq!(
                regex.classify_channel_endpoint("std::sync::mpsc::Receiver"),
                Some((ChannelEndpointFamily::StdMpsc, ChannelEndpoint::Receiver))
            );
            assert_eq!(
                regex.classify_channel_endpoint("tokio::sync::mpsc::unbounded::UnboundedSender"),
                Some((ChannelEndpointFamily::TokioMpscUnbounded, ChannelEndpoint::Sender))
            );
            assert_eq!(
                regex.classify_channel_endpoint("tokio::sync::mpsc::unbounded::UnboundedReceiver"),
                Some((ChannelEndpointFamily::TokioMpscUnbounded, ChannelEndpoint::Receiver))
            );
            assert_eq!(
                regex.classify_channel_endpoint("tokio::sync::mpsc::bounded::Sender"),
                Some((ChannelEndpointFamily::TokioMpscBounded, ChannelEndpoint::Sender))
            );
            assert_eq!(
                regex.classify_channel_endpoint("tokio::sync::mpsc::bounded::Receiver"),
                Some((ChannelEndpointFamily::TokioMpscBounded, ChannelEndpoint::Receiver))
            );
            assert_eq!(
                regex.classify_channel_endpoint("tokio::sync::oneshot::Sender"),
                Some((ChannelEndpointFamily::TokioOneshot, ChannelEndpoint::Sender))
            );
            assert_eq!(
                regex.classify_channel_endpoint("tokio::sync::oneshot::Receiver"),
                Some((ChannelEndpointFamily::TokioOneshot, ChannelEndpoint::Receiver))
            );
            assert!(regex.is_tokio_oneshot_send("tokio::sync::oneshot::Sender::<i32>::send"));

            // Sync primitives
            assert!(regex.is_condvar_type("std::sync::Condvar"));
            assert!(regex.is_condvar_type("std::sync::poison::condvar::Condvar"));
            assert!(regex.is_condvar_type("parking_lot::condvar::Condvar"));
            assert!(regex.is_barrier_type("std::sync::Barrier"));
            assert!(regex.is_barrier_type("tokio::sync::barrier::Barrier"));
            assert!(regex.is_barrier_new("std::sync::Barrier::new"));
            assert!(regex.is_barrier_new("tokio::sync::barrier::Barrier::new"));
            assert!(regex.is_sync_barrier_wait("std::sync::Barrier::wait"));
            assert!(!regex.is_sync_barrier_wait("tokio::sync::barrier::Barrier::wait"));
            assert!(regex.is_once_type("std::sync::Once"));
            assert!(regex.is_once_type("std::sync::once_lock::OnceLock"));
            assert!(regex.is_once_call("std::sync::once::Once::call_once"));
            assert!(regex.is_once_call("std::sync::once_lock::OnceLock::<u32>::get_or_init"));
            assert!(!regex.is_once_call("core::ops::FnOnce::call_once"));
            assert!(regex.is_atomic_type("core::sync::atomic::AtomicBool"));
            assert!(regex.is_atomic_type("core::sync::atomic::AtomicUsize::load"));
            assert!(!regex.is_atomic_type("core::sync::atomic::Ordering"));
            assert!(regex.is_panic_call("core::panicking::panic"));
            assert!(regex.is_panic_call("std::rt::begin_panic"));

            // Async primitives & 2-hop future constructors
            assert!(regex.is_tokio_guard_type("tokio::sync::mutex::MutexGuard"));
            assert!(regex.is_tokio_semaphore_type("tokio::sync::semaphore::Semaphore"));
            assert!(regex.is_tokio_semaphore_permit_type(
                "tokio::sync::semaphore::OwnedSemaphorePermit"
            ));
            assert!(regex.is_tokio_semaphore_new("tokio::sync::semaphore::Semaphore::const_new"));
            assert!(regex.is_tokio_notify_type("tokio::sync::notify::Notify"));
            assert!(regex.is_tokio_notify_one("tokio::sync::notify::Notify::notify_one"));
            assert!(regex.is_tokio_notify_waiters("tokio::sync::notify::Notify::notify_waiters"));
            assert!(regex.is_tokio_interval("tokio::time::interval"));
            assert!(regex.is_tokio_interval("tokio::time::interval::interval_at"));

            assert_eq!(
                regex.classify_tokio_future_create("tokio::sync::mutex::Mutex::<i32>::lock"),
                Some((FutureAcquireKind::TokioMutexLock, 0))
            );
            assert_eq!(
                regex.classify_tokio_future_create("tokio::sync::rwlock::RwLock::<i32>::read"),
                Some((FutureAcquireKind::TokioRwLockRead, 0))
            );
            assert_eq!(
                regex.classify_tokio_future_create("tokio::sync::rwlock::RwLock::<i32>::write_owned"),
                Some((FutureAcquireKind::TokioRwLockWrite, 0))
            );
            assert_eq!(
                regex.classify_tokio_future_create("tokio::sync::semaphore::Semaphore::acquire"),
                Some((FutureAcquireKind::TokioSemaphoreAcquire { permits: 1 }, 0))
            );
            assert_eq!(
                regex.classify_tokio_future_create("tokio::sync::notify::Notify::notified"),
                Some((FutureAcquireKind::TokioNotified, 0))
            );
            assert_eq!(
                regex.classify_tokio_future_create("tokio::sync::barrier::Barrier::wait"),
                Some((FutureAcquireKind::TokioBarrierWait, 0))
            );
            assert_eq!(
                regex.classify_tokio_future_create("tokio::sync::mpsc::bounded::Sender::<u8>::send"),
                Some((FutureAcquireKind::TokioMpscSend, 0))
            );
            assert_eq!(
                regex.classify_tokio_future_create("tokio::sync::mpsc::bounded::Receiver::<u8>::recv"),
                Some((FutureAcquireKind::TokioMpscRecv, 0))
            );
            assert_eq!(
                regex.classify_tokio_future_create("tokio::time::timeout"),
                Some((FutureAcquireKind::Timeout, 1))
            );
            assert_eq!(
                regex.classify_tokio_future_create("tokio::time::sleep"),
                Some((FutureAcquireKind::TokioSleep, 0))
            );
            assert_eq!(
                regex.classify_tokio_future_create("tokio::time::sleep::sleep_until"),
                Some((FutureAcquireKind::TokioSleep, 0))
            );
            assert_eq!(
                regex.classify_tokio_future_create("tokio::time::interval::Interval::tick"),
                Some((FutureAcquireKind::TokioIntervalTick, 0))
            );
            assert_eq!(
                regex.classify_tokio_future_create("tokio::io::util::read_exact::AsyncReadExt::read_exact"),
                Some((FutureAcquireKind::CancelUnsafeIo, 0))
            );
        }
    }

    #[test]
    fn partial_api_patterns_override_preserves_other_defaults() {
        let custom_toml = r#"
[api_patterns.sync_primitives]
condvar_types = ['^my_sync::CustomCondvar$']
"#;
        let cfg: PnConfig = toml::from_str(custom_toml).expect("partial api_patterns should parse");
        let regex = crate::frontend::KeyApiRegex::new(&cfg);
        assert!(regex.is_condvar_type("my_sync::CustomCondvar"));
        assert!(!regex.is_condvar_type("std::sync::Condvar"));
        // Omitted fields keep built-in defaults.
        assert!(regex.is_barrier_type("std::sync::Barrier"));
        assert!(regex.is_concurrent_root_type("tokio::sync::Mutex<u32>"));
    }

    #[test]
    fn state_limit_zero_deserializes_to_unlimited_none() {
        let cfg_zero: PnConfig =
            toml::from_str("state_limit = 0\n").expect("state_limit = 0 should parse");
        assert_eq!(cfg_zero.state_limit, None);

        let cfg_nonzero: PnConfig =
            toml::from_str("state_limit = 1234\n").expect("state_limit = 1234 should parse");
        assert_eq!(cfg_nonzero.state_limit, Some(1234));

        let cfg_default: PnConfig = toml::from_str("").expect("empty config should parse");
        assert_eq!(cfg_default.state_limit, Some(50_000));
    }

    #[test]
    fn async_mpsc_send_excludes_sync_unbounded_try_and_blocking_variants() {
        let toml_path = Path::new(env!("CARGO_MANIFEST_DIR")).join("pn.toml");
        let cfg = PnConfig::load_from_file(&toml_path).expect("root pn.toml should parse");
        for regex in [
            crate::frontend::KeyApiRegex::new(&cfg),
            crate::frontend::KeyApiRegex::new(&PnConfig::default()),
        ] {
            // Async bounded send/recv and unbounded recv are 2-hop Future constructors.
            assert_eq!(
                regex.classify_tokio_future_create("tokio::sync::mpsc::bounded::Sender::<u8>::send"),
                Some((pn_backend::ir::FutureAcquireKind::TokioMpscSend, 0))
            );
            assert_eq!(
                regex.classify_tokio_future_create("tokio::sync::mpsc::bounded::Receiver::<u8>::recv"),
                Some((pn_backend::ir::FutureAcquireKind::TokioMpscRecv, 0))
            );
            assert_eq!(
                regex.classify_tokio_future_create(
                    "tokio::sync::mpsc::unbounded::UnboundedReceiver::<u8>::recv"
                ),
                Some((pn_backend::ir::FutureAcquireKind::TokioMpscRecv, 0))
            );
            // Synchronous sends/recvs must NOT be classified as async Future constructors.
            assert_eq!(
                regex.classify_tokio_future_create(
                    "tokio::sync::mpsc::unbounded::UnboundedSender::<u8>::send"
                ),
                None
            );
            assert_eq!(
                regex.classify_tokio_future_create(
                    "tokio::sync::mpsc::bounded::Sender::<u8>::try_send"
                ),
                None
            );
            assert_eq!(
                regex.classify_tokio_future_create(
                    "tokio::sync::mpsc::bounded::Sender::<u8>::blocking_send"
                ),
                None
            );
            assert_eq!(
                regex.classify_tokio_future_create(
                    "tokio::sync::mpsc::bounded::Receiver::<u8>::blocking_recv"
                ),
                None
            );
            // Synchronous channel APIs still match `channel_send` / `channel_recv`.
            assert!(
                regex
                    .channel_send
                    .is_match("tokio::sync::mpsc::unbounded::{impl#0}::send")
            );
            assert!(
                regex
                    .channel_send
                    .is_match("tokio::sync::mpsc::bounded::{impl#0}::try_send")
            );
            assert!(
                regex
                    .channel_send
                    .is_match("tokio::sync::mpsc::bounded::{impl#0}::blocking_send")
            );
            assert!(
                regex
                    .channel_recv
                    .is_match("tokio::sync::mpsc::bounded::{impl#0}::blocking_recv")
            );
            assert!(
                regex
                    .channel_send
                    .is_match("crossbeam_channel::channel::Sender::send")
            );
            assert!(
                regex
                    .channel_recv
                    .is_match("crossbeam_channel::channel::Receiver::recv")
            );
        }
    }
}
