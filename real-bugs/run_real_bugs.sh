#!/usr/bin/env bash
set -euo pipefail

FILTER=""
OUT_DIR="tmp/real-bugs-results"
TIMEOUT_SEC=120

while [[ $# -gt 0 ]]; do
  case "$1" in
    --out-dir)
      OUT_DIR="$2"; shift 2 ;;
    --out-dir=*)
      OUT_DIR="${1#--out-dir=}"; shift ;;
    --timeout)
      TIMEOUT_SEC="$2"; shift 2 ;;
    -h|--help)
      echo "Usage: $0 [category-or-id-filter] [--out-dir DIR] [--timeout SEC]"
      exit 0 ;;
    *)
      FILTER="$1"; shift ;;
  esac
done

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

python3 - "$SCRIPT_DIR/catalog.toml" "$FILTER" "$OUT_DIR_ABS" "$TIMEOUT_SEC" "$REPO_ROOT" <<'PY'
import json, os, re, subprocess, sys, time, tomllib, glob

catalog_path, flt, out_dir, timeout_sec, repo_root = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), sys.argv[5]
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

    reports = glob.glob(os.path.join(analysis_base, "**", "report.txt"), recursive=True)
    summaries = glob.glob(os.path.join(analysis_base, "**", "summary.json"), recursive=True)
    report_path = reports[0] if reports else None
    bug_count, rules = None, []
    if report_path:
        txt = open(report_path, encoding="utf-8", errors="replace").read()
        m = re.search(r"Bug count:\s*(\d+)", txt)
        if m: bug_count = int(m.group(1))
        rules = list(dict.fromkeys(re.findall(r"\[(PN\d{3})\]", txt)))
    metrics = {}
    if summaries:
        try:
            metrics = json.load(open(summaries[0], encoding="utf-8")).get("metrics", {})
        except Exception:
            pass

    if timed_out:
        status = "TIMEOUT"
    elif code != 0 and not report_path:
        status = "BUILD_OR_PN_ERR"
    elif not report_path:
        status = "NO_REPORT"
    elif bug_count == 0:
        status = "MISSED"
    elif any(r in case["expected_rules"] for r in rules):
        status = "DETECTED_EXPECTED"
    else:
        status = "DETECTED_OTHER"

    results.append({
        "id": case["id"], "category": case["category"], "kind": case["kind"],
        "source": case["source"], "role": role, "target_crate": crate,
        "mode": case["mode"], "expected_rules": case["expected_rules"],
        "status": status, "bug_count": bug_count, "rules_found": rules,
        "places": metrics.get("places"), "transitions": metrics.get("transitions"),
        "state_classes": metrics.get("state_classes"), "truncated": metrics.get("truncated"),
        "confidence": metrics.get("confidence"), "exit_code": code, "elapsed_ms": elapsed_ms,
        "report_path": report_path,
    })

for c in catalog["cases"]:
    if flt and flt not in c["id"] and flt not in c["category"]:
        continue
    if c["kind"] == "crate-dep" and c.get("upstream_crate"):
        run_target(c, "driver", c["driver_crate"], False, os.path.join(out_dir, c["id"], "driver"))
        run_target(c, "upstream", c["upstream_crate"], True, os.path.join(out_dir, c["id"], "upstream"))
    else:
        run_target(c, "driver", c["driver_crate"], False, os.path.join(out_dir, c["id"]))

out_json = os.path.join(out_dir, "results.json")
json.dump(results, open(out_json, "w", encoding="utf-8"), indent=2)
print(f"\nSaved {len(results)} run results to {out_json}")
for r in results:
    print(f"{r['id']:34s} | {r['role']:8s} | {r['status']:17s} | bugs={str(r['bug_count']):4s} | rules={','.join(r['rules_found'])}")
PY
