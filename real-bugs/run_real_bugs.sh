#!/usr/bin/env bash
set -euo pipefail

FILTER=""
OUT_DIR="tmp/real-bugs-results"
TIMEOUT_SEC=120
TIER_FILTER="all"

while [[ $# -gt 0 ]]; do
  case "$1" in
    --out-dir)
      OUT_DIR="$2"; shift 2 ;;
    --out-dir=*)
      OUT_DIR="${1#--out-dir=}"; shift ;;
    --timeout)
      TIMEOUT_SEC="$2"; shift 2 ;;
    --tier)
      TIER_FILTER="$(echo "$2" | tr '[:upper:]' '[:lower:]')"; shift 2 ;;
    --tier=*)
      TIER_FILTER="$(echo "${1#--tier=}" | tr '[:upper:]' '[:lower:]')"; shift ;;
    -h|--help)
      echo "Usage: $0 [category-or-id-or-fn-tag-filter] [--tier all|core|stretch] [--out-dir DIR] [--timeout SEC]"
      exit 0 ;;
    *)
      FILTER="$1"; shift ;;
  esac
done

if [[ "$TIER_FILTER" != "all" && "$TIER_FILTER" != "core" && "$TIER_FILTER" != "stretch" ]]; then
  echo "Invalid --tier value '$TIER_FILTER' (expected: all, core, stretch)" >&2
  exit 2
fi

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
cd "$REPO_ROOT"

if [[ -z "${PN_BIN:-}" ]]; then
  cargo build --release --bin pn
  PN_BIN="$REPO_ROOT/target/release/pn"
fi
export RUSTC_WRAPPER="$PN_BIN"
export CARGO_TARGET_DIR="${PN_TARGET_DIR:-$REPO_ROOT/target/real-bugs-cache}"
export PN_LOG="${PN_LOG:-info}"

SYSROOT="$(rustc --print sysroot)"
if [[ "$(uname -s)" == "Darwin" ]]; then
  export DYLD_LIBRARY_PATH="$SYSROOT/lib:${DYLD_LIBRARY_PATH:-}"
else
  export LD_LIBRARY_PATH="$SYSROOT/lib:${LD_LIBRARY_PATH:-}"
fi

OUT_DIR_ABS="$(python3 -c 'import os,sys; print(os.path.abspath(sys.argv[1]))' "$OUT_DIR")"
mkdir -p "$OUT_DIR_ABS"

python3 - "$SCRIPT_DIR/catalog.toml" "$FILTER" "$TIER_FILTER" "$OUT_DIR_ABS" "$TIMEOUT_SEC" "$REPO_ROOT" "$SCRIPT_DIR/eval_sarif.py" <<'PY'
import json, os, subprocess, sys, time, tomllib

catalog_path, flt, tier_flt, out_dir, timeout_sec, repo_root, eval_script = (
    sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4], int(sys.argv[5]), sys.argv[6], sys.argv[7]
)
catalog = tomllib.load(open(catalog_path, "rb"))
results = []

def run_target(case, role, crate, full, analysis_base):
    manifest = os.path.join(repo_root, case["path"], "Cargo.toml")
    os.makedirs(analysis_base, exist_ok=True)
    subprocess.run(["cargo", "clean", "-p", crate, "--manifest-path", manifest],
                   stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    flags = f"-m {case['mode']} --pn-analysis-dir {analysis_base} -p {crate}" + (" --full" if full else "")
    env = os.environ.copy()
    env["PN_FLAGS"] = flags
    cmd = ["cargo", "build", "--manifest-path", manifest] if role == "driver" else ["cargo", "build", "-p", crate, "--manifest-path", manifest]
    print(f"==> [{case['id']}] ({role}) crate={crate} mode={case['mode']}{' --full' if full else ''}")
    t0 = time.monotonic()
    timed_out = False
    try:
        p = subprocess.run(cmd, env=env, timeout=timeout_sec, capture_output=True, text=True)
        code = p.returncode
        stdout, stderr = p.stdout, p.stderr
    except subprocess.TimeoutExpired as e:
        timed_out = True
        code = 124
        stdout, stderr = (e.stdout or ""), (e.stderr or "")
    elapsed_ms = int((time.monotonic() - t0) * 1000)
    with open(os.path.join(analysis_base, f"{role}_stdout.log"), "w", encoding="utf-8") as f:
        f.write(stdout if isinstance(stdout, str) else stdout.decode(errors="replace"))
    with open(os.path.join(analysis_base, f"{role}_stderr.log"), "w", encoding="utf-8") as f:
        f.write(stderr if isinstance(stderr, str) else stderr.decode(errors="replace"))

    eval_cmd = [
        sys.executable, eval_script, "eval",
        "--catalog", catalog_path,
        "--case-id", case["id"],
        "--role", role,
        "--target-crate", crate,
        "--analysis-dir", analysis_base,
        "--repo-root", repo_root,
        "--exit-code", str(code),
        "--elapsed-ms", str(elapsed_ms),
    ]
    if timed_out:
        eval_cmd.append("--timed-out")
    ev = subprocess.run(eval_cmd, check=True, capture_output=True, text=True)
    results.append(json.loads(ev.stdout))

for c in catalog["cases"]:
    ctier = str(c.get("tier", "core")).lower()
    if tier_flt != "all" and ctier != tier_flt:
        continue
    if flt and flt not in c["id"] and flt not in c["category"] and flt not in str(c.get("fn_tag", "")):
        continue
    if c["kind"] == "crate-dep" and c.get("upstream_crate"):
        run_target(c, "driver", c["driver_crate"], False, os.path.join(out_dir, c["id"], "driver"))
        run_target(c, "upstream", c["upstream_crate"], True, os.path.join(out_dir, c["id"], "upstream"))
    else:
        run_target(c, "driver", c["driver_crate"], False, os.path.join(out_dir, c["id"]))

out_json = os.path.join(out_dir, "results.json")
json.dump(results, open(out_json, "w", encoding="utf-8"), indent=2)
print(f"\nSaved {len(results)} run results to {out_json} (tier={tier_flt})")
for r in results:
    print(f"{r['id']:34s} | {r['tier']:7s} | {r.get('fn_tag') or '-':6s} | {r['role']:8s} | {r['status']:19s} | bugs={str(r['bug_count']):4s} | rules={','.join(r['rules_found'])} | syms={','.join(r.get('matched_symbols') or [])}")
subprocess.run([sys.executable, eval_script, "summarize", "--results", out_json], check=True)
PY
