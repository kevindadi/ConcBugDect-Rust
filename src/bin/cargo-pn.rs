//! `cargo pn` Cargo subcommand launcher for ConcBugDect-Rust.
//!
//! # Responsibilities
//! - Resolves the sibling `pn` compiler wrapper binary and sets `RUSTC_WRAPPER`.
//! - Prepends the active `rustc` sysroot shared-library directory onto
//!   `PATH` / `LD_LIBRARY_PATH` / `DYLD_LIBRARY_PATH` so `rustc_private` DLLs load.
//! - Serializes `PN_FLAGS` (normalizing Windows `--pn-analysis-dir` separators),
//!   forwards `-p <CRATE>` and `--example` / `--examples` target selectors to
//!   `cargo build`, and passes through any trailing `-- <cargo-args>`.

use std::env;
use std::ffi::OsString;
use std::process::Command;

const CARGO_PN_HELP: &str = r#"ConcBugDect-Rust — Petri-net Static Concurrency Bug Detector & Temporal Model Checker for Rust

USAGE:
    cargo pn -p <CRATE> [OPTIONS] [-- <cargo-build-args>...]

CORE OPTIONS:
    -h, --help                         Print help information
    -V, --version                      Print version information
    -p, --pn-crate <NAME>              Target executable crate for analysis (required)
    -m, --mode <TYPE>                  Analysis mode(s) (comma-separated or repeated):
                                       deadlock (default), datarace, atomic, async,
                                       starvation, order, soundness, boundedness,
                                       check, all, pointsto
    --spec <FORMULA>                   Temporal formula (INV:/CTL:/LTL:/FAIR(...) => ...)
    --format <FMT>                     Output formats: text, html, sarif, json (default: text,html,sarif)
    --pn-analysis-dir <PATH>           Output directory (default: ./tmp; avoid paths with `/build/`)
    --config <FILE>                    Custom TOML config (default: auto-loads ./pn.toml if present)
    --examples                         Analyze all example binary targets (`cargo build --examples`)
    --example <NAME>                   Analyze a specific example binary target (`cargo build --example <NAME>`)

ANALYSIS & PERFORMANCE OPTIONS:
    --pta-k <N>                        k-CFA pointer-analysis call-site depth (default: 1, 0 = insensitive)
    --alias-unknown-policy <POLICY>    Unknown alias fallback: conservative (default) or optimistic
    --state-limit <N>                  Max reachable states to explore (default: 50000, 0 = unlimited)
    --threads <N>                      Parallel state-space exploration worker threads (default: 1)
    --por                              Enable property-tailored static partial-order reduction
    --timer-order                      Enable explicit timer-epoch ordering for sleep/interval
    --cegar-iters <N>                  Max lazy-predicate CEGAR iterations (default: 4)
    --no-cegar                         Disable lazy-predicate CEGAR refinement
    --no-summaries                     Disable modular Pure/InlineLeaf function summaries
    --no-reduce                        Disable property-preserving Petri net reduction
    --no-state-eq-prune                Disable LP state-equation reachability pruning
    --symbolic-check                   Run structural Siphon/Trap deadlock prover alongside BFS
    --full                             Translate all functions (disables entry-reachable filtering)
    --no-concurrent-roots              Disable translating extra concurrent root functions

CROSS-CRATE EXPANSION:
    --expand-scope <SCOPE>             MIR expansion scope: workspace (default) or local
    --expand-crates <CRATES>           Comma-separated extra crates to expand across boundaries
    -l, --crate-whitelist <CRATES>     Analyze only local crate + listed crates (disables auto workspace)
    -b, --crate-blacklist <CRATES>     Exclude listed crates from cross-crate expansion

DEBUG & VISUALIZATION:
    --stop-after <STAGE>               Stop after: mir, callgraph, pointsto, petrinet, stategraph
    --viz-callgraph                    Emit callgraph.dot
    --viz-petrinet                     Emit Petri net DOT stages
    --viz-stategraph                   Emit stategraph.dot
    --viz-mir                          Emit MIR DOT files under mir/
    --viz-cir                          Emit cir.txt (Concurrency IR dump)
    --dump-cir-json                    Emit cir.json + diag.json
    --dump-net-json                    Emit net_raw.json, net_reduced.json, diag.json
    --export-unipn <FMT>               Export net via UniPN codecs: json, pnml, tina, lola
    --unipn-profile <PROFILE>          UniPN export profile: lpn (default) or data
    --viz-pointsto                     Emit points_to_report.txt

EXAMPLES:
    cargo pn -p my_crate -m all --por --timer-order --format text,html,sarif
    cargo pn -p my_crate --example demo -m deadlock,async
    cargo pn -p my_crate -m check --spec 'INV: !deadlocked'
    cargo pn -p my_crate -m async --pta-k 2 --pn-analysis-dir tmp/async_out
"#;

fn show_help() {
    println!("{CARGO_PN_HELP}");
}

fn show_version() {
    println!(
        "ConcBugDect-Rust (pn / cargo-pn) {}",
        env!("CARGO_PKG_VERSION")
    );
}

fn cargo() -> Command {
    Command::new(env::var_os("CARGO").unwrap_or_else(|| OsString::from("cargo")))
}

fn has_arg_flag(name: &str) -> bool {
    let mut args = std::env::args().take_while(|val| val != "--");
    args.any(|val| val == name)
}

fn configure_driver_library_path(cmd: &mut Command) {
    if let Ok(output) = Command::new("rustc").args(["--print", "sysroot"]).output()
        && output.status.success()
    {
        let sysroot = String::from_utf8_lossy(&output.stdout).trim().to_string();
        if !sysroot.is_empty() {
            if cfg!(windows) {
                let bin_dir = std::path::Path::new(&sysroot).join("bin");
                let mut paths = vec![bin_dir];
                if let Some(existing) = env::var_os("PATH") {
                    paths.extend(env::split_paths(&existing));
                }
                if let Ok(joined) = env::join_paths(paths) {
                    cmd.env("PATH", joined);
                }
            } else {
                let lib_dir = std::path::Path::new(&sysroot).join("lib");
                let var = if cfg!(target_os = "macos") {
                    "DYLD_LIBRARY_PATH"
                } else {
                    "LD_LIBRARY_PATH"
                };
                let mut paths = vec![lib_dir];
                if let Some(existing) = env::var_os(var) {
                    paths.extend(env::split_paths(&existing));
                }
                if let Ok(joined) = env::join_paths(paths) {
                    cmd.env(var, joined);
                }
            }
        }
    }
}

fn normalize_pn_flags(raw_args: &[String]) -> Vec<String> {
    let mut normalized = Vec::with_capacity(raw_args.len());
    let mut normalize_next_path = false;
    for arg in raw_args {
        if normalize_next_path {
            normalized.push(arg.replace('\\', "/"));
            normalize_next_path = false;
            continue;
        }
        if let Some(rest) = arg.strip_prefix("--pn-analysis-dir=") {
            normalized.push(format!("--pn-analysis-dir={}", rest.replace('\\', "/")));
        } else if arg == "--pn-analysis-dir" {
            normalized.push(arg.clone());
            normalize_next_path = cfg!(windows);
        } else {
            normalized.push(arg.clone());
        }
    }
    normalized
}

fn extract_target_crate(args: &[String]) -> Option<String> {
    let mut i = 0;
    while i < args.len() {
        let a = &args[i];
        if let Some(name) = a
            .strip_prefix("--pn-crate=")
            .or_else(|| a.strip_prefix("-p="))
        {
            if !name.is_empty() {
                return Some(name.to_string());
            }
        } else if (a == "-p" || a == "--pn-crate")
            && let Some(name) = args.get(i + 1)
            && !name.is_empty()
        {
            return Some(name.clone());
        }
        i += 1;
    }
    None
}

/// Returns `true` if trailing `-- <cargo-args>` already specify a package or
/// workspace selector (`-p`, `--package`, `--workspace`, `--all`) so `cargo-pn`
/// does not duplicate `-p` on the `cargo build` command line.
fn has_cargo_package_selector(cargo_args: &[String]) -> bool {
    cargo_args.iter().any(|a| {
        a == "-p"
            || a == "--package"
            || a == "--workspace"
            || a == "--all"
            || a.starts_with("-p=")
            || a.starts_with("--package=")
    })
}

fn extract_target_mode(raw_flags: &[String]) -> (&'static str, Vec<String>) {
    let mut i = 0;
    while i < raw_flags.len() {
        let a = &raw_flags[i];
        if let Some(name) = a.strip_prefix("--example=") {
            return ("build", vec!["--example".to_string(), name.to_string()]);
        }
        if a == "--example"
            && let Some(name) = raw_flags.get(i + 1)
        {
            return ("build", vec!["--example".to_string(), name.clone()]);
        }
        i += 1;
    }
    if raw_flags.iter().any(|a| a == "--examples") {
        return ("build", vec!["--examples".to_string()]);
    }
    ("build", Vec::new())
}

fn resolve_pn_bin() -> OsString {
    if let Some(explicit) = env::var_os("PN_BIN")
        && !explicit.is_empty()
    {
        return explicit;
    }
    let sibling_name = if cfg!(windows) { "pn.exe" } else { "pn" };
    if let Ok(exe) = env::current_exe() {
        let sibling = exe.with_file_name(sibling_name);
        if sibling.is_file() {
            return sibling.into_os_string();
        }
    }
    OsString::from("pn")
}

fn in_cargo_pta() {
    let mut cmd = cargo();
    cmd.env("RUSTC_WRAPPER", resolve_pn_bin());
    cmd.env("RUST_BACKTRACE", env::var("RUST_BACKTRACE").unwrap_or_else(|_| "1".to_string()));
    configure_driver_library_path(&mut cmd);

    const PN_LOG: &str = "PN_LOG";
    let log_level = env::var(PN_LOG).unwrap_or_else(|_| "info".to_string());
    cmd.env(PN_LOG, log_level);

    let mut args = std::env::args().skip(2);
    let raw_flags: Vec<String> = args.by_ref().take_while(|arg| arg != "--").collect();
    let trailing_cargo_args: Vec<String> = args.collect();
    let Some(target_crate) = extract_target_crate(&raw_flags) else {
        eprintln!("Target crate is required (`-p <crate>` or `--pn-crate <crate>`).");
        std::process::exit(1);
    };

    let (cargo_subcmd, extra_cargo_args) = extract_target_mode(&raw_flags);
    cmd.arg(cargo_subcmd);
    if !has_cargo_package_selector(&trailing_cargo_args) {
        cmd.args(["-p", &target_crate]);
    }
    cmd.args(extra_cargo_args);

    let normalized = normalize_pn_flags(&raw_flags);
    let refs: Vec<&str> = normalized.iter().map(String::as_str).collect();
    cmd.env("PN_FLAGS", shellwords::join(&refs));

    let exit_status = cmd
        .args(&trailing_cargo_args)
        .spawn()
        .expect("could not run cargo")
        .wait()
        .expect("failed to wait for cargo");
    if !exit_status.success() {
        std::process::exit(exit_status.code().unwrap_or(1));
    }
}

fn main() {
    if has_arg_flag("--help") || has_arg_flag("-h") {
        show_help();
        return;
    }

    if has_arg_flag("--version") || has_arg_flag("-V") {
        show_version();
        return;
    }

    if let Some("pn") = std::env::args().nth(1).as_deref() {
        in_cargo_pta();
    } else {
        show_help();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn extracts_target_crate_across_all_flag_forms() {
        assert_eq!(
            extract_target_crate(&["-p".into(), "demo_bin".into()]),
            Some("demo_bin".into())
        );
        assert_eq!(
            extract_target_crate(&["--pn-crate=my-crate".into()]),
            Some("my-crate".into())
        );
        assert_eq!(
            extract_target_crate(&["-p=short_pkg".into()]),
            Some("short_pkg".into())
        );
        assert_eq!(extract_target_crate(&["-m".into(), "all".into()]), None);
    }

    #[test]
    fn detects_existing_cargo_package_or_workspace_selector() {
        assert!(has_cargo_package_selector(&["-p".into(), "foo".into()]));
        assert!(has_cargo_package_selector(&["--package=foo".into()]));
        assert!(has_cargo_package_selector(&["--workspace".into()]));
        assert!(!has_cargo_package_selector(&["--release".into()]));
    }
}
