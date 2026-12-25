#!/usr/bin/env bash
set -euo pipefail

FILTER=""
OUT_DIR="tmp/pta-results"
TIMEOUT_SEC=120
K_LIST="0,1,2"
STRICT_SOUNDNESS=0

while [[ $# -gt 0 ]]; do
  case "$1" in
    --out-dir)
      OUT_DIR="$2"; shift 2 ;;
    --out-dir=*)
      OUT_DIR="${1#--out-dir=}"; shift ;;
    --timeout)
      TIMEOUT_SEC="$2"; shift 2 ;;
    --k)
      K_LIST="$2"; shift 2 ;;
    --k=*)
      K_LIST="${1#--k=}"; shift ;;
    --strict-soundness)
      STRICT_SOUNDNESS=1; shift ;;
    -h|--help)
      echo "Usage: $0 [category-or-id-filter] [--k 0,1,2] [--out-dir DIR] [--timeout SEC] [--strict-soundness]"
      exit 0 ;;
    *)
      FILTER="$1"; shift ;;
  esac
done

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../.." && pwd)"
cd "$REPO_ROOT"

if [[ -z "${PN_BIN:-}" ]]; then
  cargo build --release --bin pn
  PN_BIN="$REPO_ROOT/target/release/pn"
fi
export RUSTC_WRAPPER="$PN_BIN"
export CARGO_TARGET_DIR="${PN_TARGET_DIR:-$REPO_ROOT/target/pta-bench-cache}"
export PN_LOG="${PN_LOG:-warn}"

SYSROOT="$(rustc --print sysroot)"
if [[ "$(uname -s)" == "Darwin" ]]; then
  export DYLD_LIBRARY_PATH="$SYSROOT/lib:${DYLD_LIBRARY_PATH:-}"
else
  export LD_LIBRARY_PATH="$SYSROOT/lib:${LD_LIBRARY_PATH:-}"
fi

OUT_DIR_ABS="$(python3 -c 'import os,sys; print(os.path.abspath(sys.argv[1]))' "$OUT_DIR")"
mkdir -p "$OUT_DIR_ABS"

python3 - "$SCRIPT_DIR/catalog.toml" "$FILTER" "$K_LIST" "$OUT_DIR_ABS" "$TIMEOUT_SEC" "$REPO_ROOT" "$SCRIPT_DIR/eval_pta.py" "$STRICT_SOUNDNESS" <<'PY'
import json, os, subprocess, sys, time, tomllib

catalog_path, flt, k_csv, out_dir, timeout_sec, repo_root, eval_script, strict_flag = (
    sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4], int(sys.argv[5]),
    sys.argv[6], sys.argv[7], int(sys.argv[8]),
)
k_values = [int(x.strip()) for x in k_csv.split(",") if x.strip()]
catalog = tomllib.load(open(catalog_path, "rb"))
results = []

for k in k_values:
    for case in catalog["cases"]:
        if flt and flt not in case["id"] and flt not in case["category"]:
            continue
        crate = case["crate_name"]
        manifest = os.path.join(repo_root, case["path"], "Cargo.toml")
        analysis_base = os.path.join(out_dir, f"k{k}", case["id"])
        os.makedirs(analysis_base, exist_ok=True)

        clean_env = os.environ.copy()
        clean_env.pop("RUSTC_WRAPPER", None)
        clean_env.pop("PN_FLAGS", None)
        subprocess.run(
            ["cargo", "clean", "-p", crate, "--manifest-path", manifest],
            env=clean_env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
        )

        env = os.environ.copy()
        env["PN_FLAGS"] = (
            f"-m all --stop-after petrinet --dump-cir-json --dump-net-json "
            f"--viz-pointsto --pta-k {k} --pn-analysis-dir {analysis_base} -p {crate}"
        )
        print(f"==> [{case['id']}] k={k} ({case['category']})")
        t0 = time.monotonic()
        timed_out = False
        try:
            p = subprocess.run(
                ["cargo", "build", "--manifest-path", manifest],
                env=env, timeout=timeout_sec, capture_output=True, text=True,
            )
            code, stdout, stderr = p.returncode, p.stdout, p.stderr
        except subprocess.TimeoutExpired as e:
            timed_out = True
            code = 124
            stdout, stderr = (e.stdout or ""), (e.stderr or "")
        elapsed_ms = int((time.monotonic() - t0) * 1000)
        with open(os.path.join(analysis_base, "stdout.log"), "w", encoding="utf-8") as f:
            f.write(stdout if isinstance(stdout, str) else stdout.decode(errors="replace"))
        with open(os.path.join(analysis_base, "stderr.log"), "w", encoding="utf-8") as f:
            f.write(stderr if isinstance(stderr, str) else stderr.decode(errors="replace"))

        eval_cmd = [
            sys.executable, eval_script, "eval",
            "--catalog", catalog_path,
            "--case-id", case["id"],
            "--pta-k", str(k),
            "--analysis-dir", analysis_base,
            "--exit-code", str(code),
            "--elapsed-ms", str(elapsed_ms),
        ]
        if timed_out:
            eval_cmd.append("--timed-out")
        ev = subprocess.run(eval_cmd, check=True, capture_output=True, text=True)
        results.append(json.loads(ev.stdout))

out_json = os.path.join(out_dir, "results.json")
json.dump(results, open(out_json, "w", encoding="utf-8"), indent=2)
print(f"\nSaved {len(results)} run results to {out_json}")
sum_cmd = [sys.executable, eval_script, "summarize", "--results", out_json]
if strict_flag:
    sum_cmd.append("--strict-soundness")
rc = subprocess.run(sum_cmd).returncode
raise SystemExit(rc)
PY
