//! Background process RSS memory watcher for profiling analysis peak memory.
//!
//! # Key Invariants
//! - Uses an [`AtomicBool`] shutdown flag joined cleanly on [`MemoryWatcher::stop`]
//!   and in [`Drop`] so background polling threads are never leaked across Cargo
//!   invocations or early returns.
//! - Queries the real OS page size (`sysconf(_SC_PAGESIZE)` on Unix) rather than
//!   assuming 4 KiB pages, ensuring accurate MiB/GiB reporting on 16 KiB / 64 KiB
//!   page architectures (e.g. Apple Silicon / ARM64).

use std::io::{Error, ErrorKind, Result};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::thread::{self, JoinHandle};
use std::time::Duration;

#[cfg(target_os = "linux")]
use libc::pid_t;
#[cfg(target_os = "linux")]
use std::{fs::File, io::Read};

#[derive(Debug, Default, PartialEq, Eq, Hash)]
pub struct Statm {
    pub size: usize,
    pub resident: usize,
    pub share: usize,
    pub text: usize,
    pub data: usize,
}

pub struct MemoryWatcher {
    init_resident: usize,
    max_resident: Arc<Mutex<usize>>,
    stop_flag: Arc<AtomicBool>,
    handle: Option<JoinHandle<()>>,
    enabled: bool,
    logged_summary: bool,
}

impl Default for MemoryWatcher {
    fn default() -> Self {
        MemoryWatcher {
            init_resident: 0,
            max_resident: Arc::new(Mutex::new(0)),
            stop_flag: Arc::new(AtomicBool::new(false)),
            handle: None,
            enabled: false,
            logged_summary: false,
        }
    }
}

impl MemoryWatcher {
    pub fn new() -> Self {
        if let Ok(statm) = statm_self() {
            MemoryWatcher {
                init_resident: statm.resident,
                max_resident: Arc::new(Mutex::new(statm.resident)),
                stop_flag: Arc::new(AtomicBool::new(false)),
                handle: None,
                enabled: true,
                logged_summary: false,
            }
        } else {
            log::debug!("memory watcher disabled: unable to read process memory statistics");
            MemoryWatcher::default()
        }
    }

    pub fn start(&mut self) {
        if !self.enabled || self.handle.is_some() {
            return;
        }
        self.stop_flag.store(false, Ordering::Relaxed);
        let max_resident = Arc::clone(&self.max_resident);
        let stop_flag = Arc::clone(&self.stop_flag);
        self.handle = Some(thread::spawn(move || {
            while !stop_flag.load(Ordering::Relaxed) {
                if let Ok(statm) = statm_self() {
                    if let Ok(mut max_rss) = max_resident.lock()
                        && statm.resident > *max_rss
                    {
                        *max_rss = statm.resident;
                    }
                }
                // Sleep in short slices so `stop()` joins promptly without waiting 100ms.
                for _ in 0..10 {
                    if stop_flag.load(Ordering::Relaxed) {
                        return;
                    }
                    thread::sleep(Duration::from_millis(10));
                }
            }
        }));
    }

    pub fn stop(&mut self) {
        self.stop_flag.store(true, Ordering::Relaxed);
        if let Some(handle) = self.handle.take() {
            let _ = handle.join();
        }
        if !self.enabled || self.logged_summary {
            return;
        }
        self.logged_summary = true;

        let max_rss = self
            .max_resident
            .lock()
            .map(|g| *g)
            .unwrap_or(self.init_resident);
        log::info!(
            "Used Memory Before Analysis: {} MB",
            rss_in_megabytes(self.init_resident)
        );
        log::info!("Max Memory in Analysis: {} MB", rss_in_megabytes(max_rss));
    }
}

impl Drop for MemoryWatcher {
    fn drop(&mut self) {
        self.stop_flag.store(true, Ordering::Relaxed);
        if let Some(handle) = self.handle.take() {
            let _ = handle.join();
        }
    }
}

/// Query the OS virtual-memory page size in bytes (falling back to 4096 bytes).
pub(crate) fn page_size_bytes() -> usize {
    #[cfg(unix)]
    {
        let ps = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
        if ps > 0 {
            return ps as usize;
        }
    }
    4096
}

#[allow(unused)]
fn pages_to_kilobytes(rss_pages: usize, page_size: usize) -> usize {
    ((rss_pages as u128 * page_size as u128) / 1024) as usize
}

#[allow(unused)]
fn pages_to_megabytes(rss_pages: usize, page_size: usize) -> usize {
    ((rss_pages as u128 * page_size as u128) / (1024 * 1024)) as usize
}

#[allow(unused)]
fn pages_to_gigabytes(rss_pages: usize, page_size: usize) -> usize {
    ((rss_pages as u128 * page_size as u128) / (1024 * 1024 * 1024)) as usize
}

#[allow(unused)]
fn rss_in_kilobytes(rss_pages: usize) -> usize {
    pages_to_kilobytes(rss_pages, page_size_bytes())
}

#[allow(unused)]
fn rss_in_megabytes(rss_pages: usize) -> usize {
    pages_to_megabytes(rss_pages, page_size_bytes())
}

#[allow(unused)]
fn rss_in_gigabytes(rss_pages: usize) -> usize {
    pages_to_gigabytes(rss_pages, page_size_bytes())
}

#[allow(unused)]
fn parse_statm(input: &str) -> Result<Statm> {
    let mut nums = input.split_whitespace().map(|tok| {
        tok.parse::<usize>().map_err(|err| {
            Error::new(
                ErrorKind::InvalidInput,
                format!("unable to parse statm field {tok:?}: {err}"),
            )
        })
    });

    let size = nums
        .next()
        .ok_or_else(|| Error::new(ErrorKind::InvalidInput, "missing statm size"))??;
    let resident = nums
        .next()
        .ok_or_else(|| Error::new(ErrorKind::InvalidInput, "missing statm resident"))??;
    let share = nums
        .next()
        .ok_or_else(|| Error::new(ErrorKind::InvalidInput, "missing statm share"))??;
    let text = nums
        .next()
        .ok_or_else(|| Error::new(ErrorKind::InvalidInput, "missing statm text"))??;
    let _lib = nums
        .next()
        .ok_or_else(|| Error::new(ErrorKind::InvalidInput, "missing statm lib"))??;
    let data = nums
        .next()
        .ok_or_else(|| Error::new(ErrorKind::InvalidInput, "missing statm data"))??;
    let _dt = nums
        .next()
        .ok_or_else(|| Error::new(ErrorKind::InvalidInput, "missing statm dt"))??;
    if nums.next().is_some() {
        return Err(Error::new(
            ErrorKind::InvalidInput,
            "unexpected trailing fields in statm",
        ));
    }

    Ok(Statm {
        size,
        resident,
        share,
        text,
        data,
    })
}

#[cfg(target_os = "linux")]
fn statm_file(file: &mut File) -> Result<Statm> {
    let mut buf = String::new();
    file.read_to_string(&mut buf)?;
    parse_statm(buf.trim())
}

#[cfg(target_os = "linux")]
pub fn statm(pid: pid_t) -> Result<Statm> {
    statm_file(&mut File::open(format!("/proc/{}/statm", pid))?)
}

#[cfg(target_os = "linux")]
pub fn statm_self() -> Result<Statm> {
    statm_file(&mut File::open("/proc/self/statm")?)
}

#[cfg(target_os = "linux")]
pub fn statm_task(process_id: pid_t, thread_id: pid_t) -> Result<Statm> {
    statm_file(&mut File::open(format!(
        "/proc/{}/task/{}/statm",
        process_id, thread_id
    ))?)
}

#[cfg(all(unix, not(target_os = "linux")))]
pub fn statm(_pid: libc::pid_t) -> Result<Statm> {
    Err(Error::new(
        ErrorKind::Unsupported,
        "statm(pid) is only available on Linux",
    ))
}

#[cfg(all(unix, not(target_os = "linux")))]
pub fn statm_task(_process_id: libc::pid_t, _thread_id: libc::pid_t) -> Result<Statm> {
    Err(Error::new(
        ErrorKind::Unsupported,
        "statm_task is only available on Linux",
    ))
}

#[cfg(all(unix, not(target_os = "linux")))]
pub fn statm_self() -> Result<Statm> {
    use std::mem::MaybeUninit;

    let mut usage = MaybeUninit::<libc::rusage>::uninit();
    let ret = unsafe { libc::getrusage(libc::RUSAGE_SELF, usage.as_mut_ptr()) };
    if ret != 0 {
        return Err(Error::last_os_error());
    }
    let usage = unsafe { usage.assume_init() };

    let page_size = page_size_bytes();

    #[cfg(any(target_os = "macos", target_os = "ios"))]
    let rss_bytes = usage.ru_maxrss as usize;
    #[cfg(not(any(target_os = "macos", target_os = "ios")))]
    let rss_bytes = (usage.ru_maxrss as isize * 1024) as usize;

    let resident_pages = rss_bytes / page_size;

    Ok(Statm {
        size: resident_pages,
        resident: resident_pages,
        share: 0,
        text: 0,
        data: 0,
    })
}

#[cfg(not(unix))]
pub fn statm_self() -> Result<Statm> {
    Err(Error::new(
        ErrorKind::Unsupported,
        "process RSS watcher is unsupported on this platform",
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn page_size_conversions_respect_actual_page_size() {
        // 256 pages * 4 KiB = 1 MiB
        assert_eq!(pages_to_kilobytes(256, 4096), 1024);
        assert_eq!(pages_to_megabytes(256, 4096), 1);
        // 256 pages * 16 KiB (e.g. Apple Silicon) = 4 MiB
        assert_eq!(pages_to_kilobytes(256, 16384), 4096);
        assert_eq!(pages_to_megabytes(256, 16384), 4);
        // 64 KiB pages (e.g. ARM64/PPC64 Linux): 16384 pages = 1 GiB
        assert_eq!(pages_to_gigabytes(16384, 65536), 1);
    }

    #[test]
    fn parse_statm_parses_valid_and_rejects_malformed() {
        let s = parse_statm("100 50 10 20 0 30 0").expect("valid statm");
        assert_eq!(
            s,
            Statm {
                size: 100,
                resident: 50,
                share: 10,
                text: 20,
                data: 30,
            }
        );
        assert!(parse_statm("100 50").is_err());
        assert!(parse_statm("100 50 10 20 0 30 0 99").is_err());
    }

    #[test]
    fn watcher_start_stop_and_drop_are_idempotent() {
        let mut w = MemoryWatcher {
            init_resident: 10,
            max_resident: Arc::new(Mutex::new(10)),
            stop_flag: Arc::new(AtomicBool::new(false)),
            handle: None,
            enabled: true,
            logged_summary: false,
        };
        w.start();
        assert!(w.handle.is_some());
        w.stop();
        assert!(w.handle.is_none());
        assert!(w.stop_flag.load(Ordering::Relaxed));
        // Second stop must be a safe no-op.
        w.stop();
    }
}
