use std::env;
use std::ffi::OsString;
use std::process::Command;

const CARGO_PN_HELP: &str = r#"Petri Net-based Concurrency Bug Detector & Temporal Model Checker for Rust

USAGE:
    cargo pn [OPTIONS] [-- <cargo-build-args>...]

OPTIONS:
    -h, --help                     Print help information
    -V, --version                  Print version information
    -m, --mode <TYPE>              Analysis mode(s) (comma-separated or repeated):
                                   - deadlock (default), datarace, atomic, async,
                                     starvation, order, check, all, pointsto
    --spec <FORMULA>               Temporal formula (INV:/CTL:/LTL:/FAIR(...) => ...)
    --format <FMT>                 Report formats: text, html, sarif, json (default: text,html,sarif)
    -p, --pn-crate <NAME>          Target crate for analysis
    --pn-analysis-dir <PATH>       Directory for Petri net analysis outputs
    --report-level <LEVEL>         Report audience: developer or research [default: developer]
    --por                          Enable static Ample/Sleep-set partial-order reduction
    --timer-order                  Enable explicit timer-epoch ordering for sleep/interval
    --threads <N>                  Parallel state-space exploration worker threads
    --no-reduce                    Disable property-preserving Petri net reduction
    --no-state-eq-prune            Disable LP state-equation reachability pruning
    --full                         Translate all functions (disables entry-reachable filtering)
    --no-concurrent-roots          Disable translating extra concurrent root functions
    --expand-scope <SCOPE>         Cross-crate MIR expansion scope: workspace (default) or local
    --expand-crates <CRATES>       Comma-separated extra crates to expand across crate boundaries
    -l, --crate-whitelist <CRATES> Analyze only local crate + listed crates (disables auto workspace)
    -b, --crate-blacklist <CRATES> Exclude listed crates from cross-crate expansion
    --lib-audit                    Force two-stage CIR audit for library APIs (overrides auto)
    --no-lib-audit                 Disable two-stage CIR audit for standalone libraries
    --lib-audit-max-targets <N>    Maximum Stage 2 verification slices per library crate [default: 64]
    --no-polymorphic-lib           Disable polymorphic generic MIR supplement for standalone libraries
    --tests                        Analyze unit and integration tests (`cargo test --no-run`)
    --examples                     Analyze all example targets (`cargo build --examples`)
    --example <NAME>               Analyze a specific example target (`cargo build --example <NAME>`)

VISUALIZATION OPTIONS:
        --viz-callgraph            Emit callgraph.dot
        --viz-petrinet             Emit Petri net DOT stages
        --viz-stategraph           Emit stategraph.dot
        --viz-mir                  Emit MIR DOT files under mir/
        --viz-cir                  Emit cir.txt (Concurrency IR dump)
        --viz-pointsto             Emit points_to_report.txt

EXAMPLES:
    cargo pn -p my_crate -m all --por --format text,html,sarif
    cargo pn -p my_crate -m check --spec 'INV: !deadlocked'
    cargo pn -p my_crate -m async --pn-analysis-dir tmp/async_out
"#;

fn show_help() {
    println!("{CARGO_PN_HELP}");
}

fn show_version() {
    println!("ConcBugDect-Rust (pn / cargo-pn) 0.3.0");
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

fn has_target_crate_flag(args: &[String]) -> bool {
    args.iter()
        .any(|a| a == "-p" || a == "--pn-crate" || a.starts_with("--pn-crate=") || a.starts_with("-p="))
}

fn extract_target_mode(raw_flags: &[String]) -> (&'static str, Vec<String>) {
    if raw_flags.iter().any(|a| a == "--tests") {
        return ("test", vec!["--no-run".to_string()]);
    }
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

fn in_cargo_pta() {
    let mut cmd = cargo();
    let pn_bin = env::var_os("PN_BIN").unwrap_or_else(|| OsString::from("pn"));
    cmd.env("RUSTC_WRAPPER", pn_bin);
    cmd.env("RUST_BACKTRACE", env::var("RUST_BACKTRACE").unwrap_or_else(|_| "1".to_string()));
    configure_driver_library_path(&mut cmd);

    const PN_LOG: &str = "PN_LOG";
    let log_level = env::var(PN_LOG).unwrap_or_else(|_| "info".to_string());
    cmd.env(PN_LOG, log_level);

    let mut args = std::env::args().skip(2);
    let raw_flags: Vec<String> = args.by_ref().take_while(|arg| arg != "--").collect();
    if !has_target_crate_flag(&raw_flags) {
        eprintln!("Target crate is required (`-p <crate>` or `--pn-crate <crate>`).");
        std::process::exit(1);
    }

    let (cargo_subcmd, extra_cargo_args) = extract_target_mode(&raw_flags);
    cmd.arg(cargo_subcmd);
    cmd.args(extra_cargo_args);

    let normalized = normalize_pn_flags(&raw_flags);
    let refs: Vec<&str> = normalized.iter().map(String::as_str).collect();
    cmd.env("PN_FLAGS", shellwords::join(&refs));

    let exit_status = cmd
        .args(args)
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
