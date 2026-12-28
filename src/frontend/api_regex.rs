//! Config-driven regular-expression classifiers for concurrency MIR paths and ADT types.
//!
//! # Responsibilities
//! - Compiles every pattern list in [`PnConfig`] / [`ApiPatternsConfig`] (`pn.toml`)
//!   into [`KeyApiRegex`] once per crate analysis.
//! - Classifies channel constructors ([`ChannelCtorKind`]), channel endpoints
//!   ([`ChannelEndpointFamily`]), synchronous primitives (`Condvar`, `Barrier`,
//!   `Once`/`OnceLock`, atomics, panic boundaries), and 2-hop async `Future`
//!   constructors (`FutureAcquireKind`).
//!
//! # Key Invariants
//! - [`KeyApiRegex::classify_tokio_future_create`] strictly excludes synchronous
//!   `UnboundedSender::send` so `mir_to_cir.rs` emits `ChannelSend` once in Step 7
//!   rather than deferring to a non-existent `Future::poll`.

use pn_backend::ir::{ChannelEndpoint, FutureAcquireKind};
use regex::Regex;

use crate::config::PnConfig;

/// Classified channel constructor call used to infer static channel capacities.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ChannelCtorKind {
    TokioMpscBounded,
    StdSyncChannel,
    StdMpscUnbounded,
}

/// Classified channel endpoint family derived from configured ADT path regexes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ChannelEndpointFamily {
    StdMpsc,
    StdSyncChannel,
    TokioMpscUnbounded,
    TokioMpscBounded,
    TokioOneshot,
}

/// Compiled regular-expression matchers backed strictly by [`PnConfig`] / `pn.toml`.
///
/// Centralizing all MIR path/type classifiers here eliminates ad-hoc hardcoded
/// `.contains()` / `.starts_with()` / `.ends_with()` checks across `mir_to_cir.rs`
/// and `blocking.rs` and ensures every pattern is configurable via `pn.toml`.
pub struct KeyApiRegex {
    // Core concurrency APIs
    pub thread_spawn: Regex,
    pub thread_join: Regex,
    pub scope_spawn: Regex,
    pub scope_join: Regex,
    pub async_spawn: Regex,
    pub async_join: Regex,
    pub condvar_notify: Regex,
    pub condvar_wait: Regex,
    pub channel_send: Regex,
    pub channel_recv: Regex,
    pub atomic_load: Regex,
    pub atomic_store: Regex,
    pub blocking_syscall: Regex,

    // Concurrent-root discovery
    pub concurrent_root_types: Regex,
    pub concurrent_root_calls: Regex,

    // Channel constructors & endpoints
    pub tokio_mpsc_bounded_ctor: Regex,
    pub std_sync_channel_ctor: Regex,
    pub std_mpsc_unbounded_ctor: Regex,
    pub std_mpsc_sender: Regex,
    pub std_mpsc_sync_sender: Regex,
    pub std_mpsc_receiver: Regex,
    pub tokio_mpsc_unbounded_sender: Regex,
    pub tokio_mpsc_unbounded_receiver: Regex,
    pub tokio_mpsc_sender: Regex,
    pub tokio_mpsc_receiver: Regex,
    pub tokio_oneshot_sender: Regex,
    pub tokio_oneshot_receiver: Regex,
    pub tokio_oneshot_send: Regex,

    // Sync primitive types & calls
    pub condvar_types: Regex,
    pub barrier_types: Regex,
    pub barrier_new: Regex,
    pub sync_barrier_wait: Regex,
    pub once_types: Regex,
    pub once_call: Regex,
    pub atomic_types: Regex,
    pub panic_calls: Regex,

    // Async / Tokio primitive types & calls
    pub tokio_mutex_lock: Regex,
    pub tokio_rwlock_read: Regex,
    pub tokio_rwlock_write: Regex,
    pub tokio_guard_types: Regex,
    pub tokio_semaphore_types: Regex,
    pub tokio_semaphore_permit_types: Regex,
    pub tokio_semaphore_new: Regex,
    pub tokio_semaphore_acquire: Regex,
    pub tokio_notify_types: Regex,
    pub tokio_notify_wait: Regex,
    pub tokio_notify_signal_one: Regex,
    pub tokio_notify_signal_all: Regex,
    pub tokio_barrier_wait: Regex,
    pub tokio_mpsc_send: Regex,
    pub tokio_mpsc_recv: Regex,
    pub tokio_timer_sleep: Regex,
    pub tokio_timer_interval: Regex,
    pub tokio_timer_interval_tick: Regex,
    pub tokio_timer_timeout: Regex,
    pub tokio_cancel_unsafe_io: Regex,
}

impl KeyApiRegex {
    pub fn new(config: &PnConfig) -> Self {
        let make_regex = |patterns: &[String]| -> Regex {
            if patterns.is_empty() {
                Regex::new("^$").unwrap()
            } else {
                let combined = patterns
                    .iter()
                    .map(|p| format!("(?:{p})"))
                    .collect::<Vec<_>>()
                    .join("|");
                Regex::new(&combined)
                    .unwrap_or_else(|e| panic!("Invalid regex in config: {combined} ({e})"))
            }
        };

        let ap = &config.api_patterns;
        let ch = &ap.channels;
        let sp = &ap.sync_primitives;
        let async_p = &ap.async_primitives;

        Self {
            thread_spawn: make_regex(&config.thread_spawn),
            thread_join: make_regex(&config.thread_join),
            scope_spawn: make_regex(&config.scope_spawn),
            scope_join: make_regex(&config.scope_join),
            async_spawn: make_regex(&config.async_spawn),
            async_join: make_regex(&config.async_join),
            condvar_notify: make_regex(&config.condvar_notify),
            condvar_wait: make_regex(&config.condvar_wait),
            channel_send: make_regex(&config.channel_send),
            channel_recv: make_regex(&config.channel_recv),
            atomic_load: make_regex(&config.atomic_load),
            atomic_store: make_regex(&config.atomic_store),
            blocking_syscall: make_regex(&config.blocking_syscall),

            concurrent_root_types: make_regex(&ap.concurrent_roots.local_types),
            concurrent_root_calls: make_regex(&ap.concurrent_roots.call_paths),

            tokio_mpsc_bounded_ctor: make_regex(&ch.tokio_mpsc_bounded_ctor),
            std_sync_channel_ctor: make_regex(&ch.std_sync_channel_ctor),
            std_mpsc_unbounded_ctor: make_regex(&ch.std_mpsc_unbounded_ctor),
            std_mpsc_sender: make_regex(&ch.std_mpsc_sender),
            std_mpsc_sync_sender: make_regex(&ch.std_mpsc_sync_sender),
            std_mpsc_receiver: make_regex(&ch.std_mpsc_receiver),
            tokio_mpsc_unbounded_sender: make_regex(&ch.tokio_mpsc_unbounded_sender),
            tokio_mpsc_unbounded_receiver: make_regex(&ch.tokio_mpsc_unbounded_receiver),
            tokio_mpsc_sender: make_regex(&ch.tokio_mpsc_sender),
            tokio_mpsc_receiver: make_regex(&ch.tokio_mpsc_receiver),
            tokio_oneshot_sender: make_regex(&ch.tokio_oneshot_sender),
            tokio_oneshot_receiver: make_regex(&ch.tokio_oneshot_receiver),
            tokio_oneshot_send: make_regex(&ch.tokio_oneshot_send),

            condvar_types: make_regex(&sp.condvar_types),
            barrier_types: make_regex(&sp.barrier_types),
            barrier_new: make_regex(&sp.barrier_new),
            sync_barrier_wait: make_regex(&sp.sync_barrier_wait),
            once_types: make_regex(&sp.once_types),
            once_call: make_regex(&sp.once_call),
            atomic_types: make_regex(&sp.atomic_types),
            panic_calls: make_regex(&sp.panic_calls),

            tokio_mutex_lock: make_regex(&async_p.mutex_lock),
            tokio_rwlock_read: make_regex(&async_p.rwlock_read),
            tokio_rwlock_write: make_regex(&async_p.rwlock_write),
            tokio_guard_types: make_regex(&async_p.guard_types),
            tokio_semaphore_types: make_regex(&async_p.semaphore_types),
            tokio_semaphore_permit_types: make_regex(&async_p.semaphore_permit_types),
            tokio_semaphore_new: make_regex(&async_p.semaphore_new),
            tokio_semaphore_acquire: make_regex(&async_p.semaphore_acquire),
            tokio_notify_types: make_regex(&async_p.notify_types),
            tokio_notify_wait: make_regex(&async_p.notify_wait),
            tokio_notify_signal_one: make_regex(&async_p.notify_signal_one),
            tokio_notify_signal_all: make_regex(&async_p.notify_signal_all),
            tokio_barrier_wait: make_regex(&async_p.barrier_wait),
            tokio_mpsc_send: make_regex(&async_p.mpsc_send),
            tokio_mpsc_recv: make_regex(&async_p.mpsc_recv),
            tokio_timer_sleep: make_regex(&async_p.timer_sleep),
            tokio_timer_interval: make_regex(&async_p.timer_interval),
            tokio_timer_interval_tick: make_regex(&async_p.timer_interval_tick),
            tokio_timer_timeout: make_regex(&async_p.timer_timeout),
            tokio_cancel_unsafe_io: make_regex(&async_p.cancel_unsafe_io),
        }
    }

    /// Classify a channel constructor call path (`tokio::sync::mpsc::channel`,
    /// `std::sync::mpsc::sync_channel`, or `std::sync::mpsc::channel`).
    pub fn classify_channel_constructor(&self, def_path: &str) -> Option<ChannelCtorKind> {
        if self.tokio_mpsc_bounded_ctor.is_match(def_path) {
            Some(ChannelCtorKind::TokioMpscBounded)
        } else if self.std_sync_channel_ctor.is_match(def_path) {
            Some(ChannelCtorKind::StdSyncChannel)
        } else if self.std_mpsc_unbounded_ctor.is_match(def_path) {
            Some(ChannelCtorKind::StdMpscUnbounded)
        } else {
            None
        }
    }

    /// Classify a channel endpoint ADT path (`Sender`, `SyncSender`, `Receiver`,
    /// `UnboundedSender`, `UnboundedReceiver`, `oneshot::{Sender,Receiver}`).
    pub fn classify_channel_endpoint(
        &self,
        adt_path: &str,
    ) -> Option<(ChannelEndpointFamily, ChannelEndpoint)> {
        if self.std_mpsc_sender.is_match(adt_path) {
            Some((ChannelEndpointFamily::StdMpsc, ChannelEndpoint::Sender))
        } else if self.std_mpsc_sync_sender.is_match(adt_path) {
            Some((ChannelEndpointFamily::StdSyncChannel, ChannelEndpoint::Sender))
        } else if self.std_mpsc_receiver.is_match(adt_path) {
            Some((ChannelEndpointFamily::StdMpsc, ChannelEndpoint::Receiver))
        } else if self.tokio_mpsc_unbounded_sender.is_match(adt_path) {
            Some((ChannelEndpointFamily::TokioMpscUnbounded, ChannelEndpoint::Sender))
        } else if self.tokio_mpsc_unbounded_receiver.is_match(adt_path) {
            Some((ChannelEndpointFamily::TokioMpscUnbounded, ChannelEndpoint::Receiver))
        } else if self.tokio_mpsc_sender.is_match(adt_path) {
            Some((ChannelEndpointFamily::TokioMpscBounded, ChannelEndpoint::Sender))
        } else if self.tokio_mpsc_receiver.is_match(adt_path) {
            Some((ChannelEndpointFamily::TokioMpscBounded, ChannelEndpoint::Receiver))
        } else if self.tokio_oneshot_sender.is_match(adt_path) {
            Some((ChannelEndpointFamily::TokioOneshot, ChannelEndpoint::Sender))
        } else if self.tokio_oneshot_receiver.is_match(adt_path) {
            Some((ChannelEndpointFamily::TokioOneshot, ChannelEndpoint::Receiver))
        } else {
            None
        }
    }

    /// Classify a 2-hop async primitive `Future`-constructing call path into
    /// `(FutureAcquireKind, receiver_arg_index)`.
    pub fn classify_tokio_future_create(&self, callee_path: &str) -> Option<(FutureAcquireKind, usize)> {
        if self.tokio_mutex_lock.is_match(callee_path) {
            return Some((FutureAcquireKind::TokioMutexLock, 0));
        }
        if self.tokio_rwlock_read.is_match(callee_path) {
            return Some((FutureAcquireKind::TokioRwLockRead, 0));
        }
        if self.tokio_rwlock_write.is_match(callee_path) {
            return Some((FutureAcquireKind::TokioRwLockWrite, 0));
        }
        if self.tokio_semaphore_acquire.is_match(callee_path) {
            return Some((FutureAcquireKind::TokioSemaphoreAcquire { permits: 1 }, 0));
        }
        if self.tokio_notify_wait.is_match(callee_path) {
            return Some((FutureAcquireKind::TokioNotified, 0));
        }
        if self.tokio_barrier_wait.is_match(callee_path) {
            return Some((FutureAcquireKind::TokioBarrierWait, 0));
        }
        if self.tokio_mpsc_send.is_match(callee_path) && !callee_path.contains("UnboundedSender") {
            return Some((FutureAcquireKind::TokioMpscSend, 0));
        }
        if self.tokio_mpsc_recv.is_match(callee_path) {
            return Some((FutureAcquireKind::TokioMpscRecv, 0));
        }
        if self.tokio_timer_timeout.is_match(callee_path) {
            return Some((FutureAcquireKind::Timeout, 1));
        }
        if self.tokio_timer_sleep.is_match(callee_path) {
            return Some((FutureAcquireKind::TokioSleep, 0));
        }
        if self.tokio_timer_interval_tick.is_match(callee_path) {
            return Some((FutureAcquireKind::TokioIntervalTick, 0));
        }
        if self.tokio_cancel_unsafe_io.is_match(callee_path) {
            return Some((FutureAcquireKind::CancelUnsafeIo, 0));
        }
        None
    }

    #[inline]
    pub fn is_concurrent_root_type(&self, ty_debug: &str) -> bool {
        self.concurrent_root_types.is_match(ty_debug)
    }

    #[inline]
    pub fn is_concurrent_root_call(&self, call_path: &str) -> bool {
        self.concurrent_root_calls.is_match(call_path)
    }

    #[inline]
    pub fn is_condvar_type(&self, adt_path: &str) -> bool {
        self.condvar_types.is_match(adt_path)
    }

    #[inline]
    pub fn is_barrier_type(&self, adt_path: &str) -> bool {
        self.barrier_types.is_match(adt_path)
    }

    #[inline]
    pub fn is_barrier_new(&self, call_path: &str) -> bool {
        self.barrier_new.is_match(call_path)
    }

    #[inline]
    pub fn is_sync_barrier_wait(&self, call_path: &str) -> bool {
        self.sync_barrier_wait.is_match(call_path)
    }

    #[inline]
    pub fn is_once_type(&self, adt_path: &str) -> bool {
        self.once_types.is_match(adt_path)
    }

    #[inline]
    pub fn is_once_call(&self, call_path: &str) -> bool {
        self.once_call.is_match(call_path)
    }

    #[inline]
    pub fn is_atomic_type(&self, adt_path: &str) -> bool {
        self.atomic_types.is_match(adt_path)
    }

    #[inline]
    pub fn is_panic_call(&self, call_path: &str) -> bool {
        self.panic_calls.is_match(call_path)
    }

    #[inline]
    pub fn is_tokio_guard_type(&self, adt_path: &str) -> bool {
        self.tokio_guard_types.is_match(adt_path)
    }

    #[inline]
    pub fn is_tokio_semaphore_type(&self, adt_path: &str) -> bool {
        self.tokio_semaphore_types.is_match(adt_path)
    }

    #[inline]
    pub fn is_tokio_semaphore_permit_type(&self, adt_path: &str) -> bool {
        self.tokio_semaphore_permit_types.is_match(adt_path)
    }

    #[inline]
    pub fn is_tokio_semaphore_new(&self, call_path: &str) -> bool {
        self.tokio_semaphore_new.is_match(call_path)
    }

    #[inline]
    pub fn is_tokio_notify_type(&self, adt_path: &str) -> bool {
        self.tokio_notify_types.is_match(adt_path)
    }

    #[inline]
    pub fn is_tokio_notify_one(&self, call_path: &str) -> bool {
        self.tokio_notify_signal_one.is_match(call_path)
    }

    #[inline]
    pub fn is_tokio_notify_waiters(&self, call_path: &str) -> bool {
        self.tokio_notify_signal_all.is_match(call_path)
    }

    #[inline]
    pub fn is_tokio_interval(&self, call_path: &str) -> bool {
        self.tokio_timer_interval.is_match(call_path)
    }

    #[inline]
    pub fn is_tokio_oneshot_send(&self, call_path: &str) -> bool {
        self.tokio_oneshot_send.is_match(call_path)
    }
}
