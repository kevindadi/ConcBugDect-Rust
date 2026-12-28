//! Compiler-driver library for ConcBugDect-Rust (`pn`), implementing the
//! `RUSTC_WRAPPER` entry point that bridges `rustc_private` MIR extraction with
//! the compiler-independent formal verification backend in `crates/`.
//!
//! # Pipeline Responsibilities
//! 1. Parses analysis options from `PN_FLAGS` ([`options::Options`] + [`config::PnConfig`]).
//! 2. Strips Cargo's leading `rustc` wrapper token and injects `--sysroot` plus
//!    `-Zalways-encode-mir` so cross-crate workspace MIR is always available.
//! 3. Invokes `rustc_driver::compiler_entrypoint` with [`callback::PTACallbacks`],
//!    which builds the monomorphized [`frontend::CallGraph`], runs whole-program
//!    k-CFA pointer analysis (`memory::pta`), lowers MIR to `pn_backend::ir::CirProgram`,
//!    and drives Petri-net compilation, exploration, model checking, and reporting.
//!
//! Inspired by <https://github.com/facebookexperimental/MIRAI/blob/9cf3067309d591894e2d0cd9b1ee6e18d0fdd26c/checker/src/main.rs>.
#![feature(rustc_private)]

pub mod callback;
pub mod config;
pub mod frontend;
pub mod memory;
pub mod options;
pub mod util;

extern crate rustc_abi;
extern crate rustc_ast;
extern crate rustc_attr_ir;
extern crate rustc_data_structures;
extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_session;
extern crate rustc_span;
extern crate rustc_symbol_mangling;

use callback::PTACallbacks;
use log::debug;
use options::Options;
use rustc_session::{EarlyDiagCtxt, output::ErrorOutputType};
use std::process::ExitCode;

pub fn run() -> ExitCode {
    // Initialize loggers.
    let handler = EarlyDiagCtxt::new(ErrorOutputType::default());
    if std::env::var("RUSTC_LOG").is_ok() {
        rustc_driver::init_rustc_env_logger(&handler);
    }
    rustc_driver::install_ice_hook(
        "https://github.com/kevindadi/ConcBugDect-Rust/issues/new",
        |_| (),
    );

    if std::env::var("PN_LOG").is_ok() {
        let e = env_logger::Env::new()
            .filter("PN_LOG")
            .write_style("PN_LOG_STYLE");
        env_logger::init_from_env(e);
    }
    // Get any options specified via the PN_FLAGS environment variable
    let mut options = Options::default();
    options.parse_from_str(&std::env::var("PN_FLAGS").unwrap_or_default(), &handler);
    debug!("PN options from environment: {options:?}");
    let mut args = std::env::args_os()
        .enumerate()
        .map(|(i, arg)| {
            arg.into_string().unwrap_or_else(|arg| {
                handler.early_fatal(format!("Argument {i} is not valid Unicode: {arg:?}"))
            })
        })
        .collect::<Vec<_>>();
    assert!(!args.is_empty());

    // Setting RUSTC_WRAPPER causes Cargo to pass 'rustc' as the first argument.
    // We're invoking the compiler programmatically, so we remove it if present.
    if args.len() > 1 && std::path::Path::new(&args[1]).file_stem() == Some("rustc".as_ref()) {
        args.remove(1);
    }

    let mut rustc_command_line_arguments = args;

    rustc_driver::catch_with_exit_code(|| {
        let print = "--print=";
        if rustc_command_line_arguments
            .iter()
            .any(|arg| arg.starts_with(print))
        {
            // If a --print option is given on the command line we wont get called to analyze anything.
        } else {
            let sysroot = "--sysroot";
            if !rustc_command_line_arguments
                .iter()
                .any(|arg| arg.starts_with(sysroot))
            {
                // Tell compiler where to find the std library and so on.
                rustc_command_line_arguments.push(format!("{sysroot}={}", find_sysroot()));
            }

            let always_encode_mir = "always-encode-mir";
            if !rustc_command_line_arguments
                .iter()
                .any(|arg| arg.ends_with(always_encode_mir))
            {
                // Tell compiler to emit MIR into crate for every function with a body.
                rustc_command_line_arguments.push(format!("-Z{always_encode_mir}"));
            }
        }

        let mut callbacks = PTACallbacks::new(options);
        debug!("rustc_command_line_arguments {rustc_command_line_arguments:?}");
        rustc_driver::compiler_entrypoint(&rustc_command_line_arguments, &mut callbacks);
    })
}

fn find_sysroot() -> String {
    if let Ok(sysroot) = std::env::var("RUST_SYSROOT") {
        return sysroot;
    }
    if let (Ok(home), Ok(toolchain)) = (std::env::var("RUSTUP_HOME"), std::env::var("RUSTUP_TOOLCHAIN")) {
        return format!("{home}/toolchains/{toolchain}");
    }
    let home = option_env!("RUSTUP_HOME");
    let toolchain = option_env!("RUSTUP_TOOLCHAIN");
    if let (Some(home), Some(toolchain)) = (home, toolchain) {
        return format!("{home}/toolchains/{toolchain}");
    }
    if let Some(sysroot) = option_env!("RUST_SYSROOT") {
        return sysroot.to_owned();
    }
    let output = std::process::Command::new("rustc")
        .args(["--print", "sysroot"])
        .output()
        .expect("Could not find sysroot; set RUST_SYSROOT or ensure rustc is on PATH");
    if output.status.success() {
        let s = String::from_utf8_lossy(&output.stdout).trim().to_string();
        if !s.is_empty() {
            return s;
        }
    }
    panic!("Could not find sysroot. Specify RUST_SYSROOT or ensure rustc is available.")
}
