use regex::Regex;

use crate::config::PnConfig;

pub struct KeyApiRegex {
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
}

impl KeyApiRegex {
    pub fn new(config: &PnConfig) -> Self {
        let make_regex = |patterns: &[String]| -> Regex {
            if patterns.is_empty() {
                Regex::new("^$").unwrap()
            } else {
                let combined = patterns.join("|");
                Regex::new(&combined)
                    .unwrap_or_else(|e| panic!("Invalid regex in config: {combined} ({e})"))
            }
        };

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
        }
    }
}
