#!/usr/bin/env bash
set -euo pipefail

# ConcBugDect-Rust root directory
DIR="$( cd "$( dirname "${BASH_SOURCE[0]}" )" && pwd )"

usage() {
	cat <<EOF
Usage: ./detect.sh <detect-dir> [pn-options...]

Build pn and analyze every Cargo crate under <detect-dir>.
Options after <detect-dir> are forwarded to pn via PN_FLAGS (-p is set per crate).

Examples:
  ./detect.sh bench/deadlock/intra
  ./detect.sh bench/tokio-async -m all --pn-analysis-dir=tmp/tokio
  ./detect.sh bench/deadlock/intra -m check --spec 'INV: !deadlocked'
  ./detect.sh bench/deadlock/ -m deadlock --por --viz-petrinet --pn-analysis-dir=tmp/out

Default pn flags (when none given):
  -m deadlock --pn-analysis-dir=${DIR}/tmp

Environment:
  PN_BIN          Path to prebuilt pn binary (skips cargo build when set)
  PN_TARGET_DIR   Shared CARGO_TARGET_DIR across analyzed crates (default: ${DIR}/target/detect-cache)
  PN_LOG          Log level for pn (default: info)
EOF
}

if [[ $# -lt 1 || "$1" == "-h" || "$1" == "--help" ]]; then
	usage
	exit "$([[ $# -lt 1 ]] && echo 1 || echo 0)"
fi

DETECT_DIR="$1"
shift

if [[ $# -gt 0 ]]; then
	PN_ARGS=("$@")
elif [[ -n "${PN_FLAGS_BASE:-}" ]]; then
	# shellcheck disable=SC2206
	PN_ARGS=(${PN_FLAGS_BASE})
else
	PN_ARGS=("-m" "deadlock" "--pn-analysis-dir=${DIR}/tmp")
fi

resolve_abs_dir() {
	local raw="$1"
	if [[ "$raw" = /* || "$raw" =~ ^[A-Za-z]: ]]; then
		printf '%s' "${raw//\\//}"
	else
		printf '%s' "${PWD//\\//}/${raw#./}"
	fi
}

# Determine the analysis base dir & mode label for summary reporting, ensuring
# --pn-analysis-dir is always passed as an absolute path regardless of crate CWD.
ANALYSIS_DIR="${DIR}/tmp"
MODE_LABEL="deadlock"
HAS_ANALYSIS_DIR=0
NORM_ARGS=()
idx=0
while [[ $idx -lt ${#PN_ARGS[@]} ]]; do
	arg="${PN_ARGS[$idx]}"
	case "$arg" in
		--pn-analysis-dir=*)
			ANALYSIS_DIR="$(resolve_abs_dir "${arg#--pn-analysis-dir=}")"
			HAS_ANALYSIS_DIR=1
			NORM_ARGS+=("--pn-analysis-dir=${ANALYSIS_DIR}")
			;;
		--pn-analysis-dir)
			if [[ $((idx + 1)) -lt ${#PN_ARGS[@]} ]]; then
				ANALYSIS_DIR="$(resolve_abs_dir "${PN_ARGS[$((idx + 1))]}")"
				HAS_ANALYSIS_DIR=1
				NORM_ARGS+=("--pn-analysis-dir" "${ANALYSIS_DIR}")
				idx=$((idx + 1))
			fi
			;;
		-m=*|--mode=*)
			MODE_LABEL="${arg#*=}"
			NORM_ARGS+=("$arg")
			;;
		-m|--mode)
			if [[ $((idx + 1)) -lt ${#PN_ARGS[@]} ]]; then
				MODE_LABEL="${PN_ARGS[$((idx + 1))]}"
				NORM_ARGS+=("$arg" "$MODE_LABEL")
				idx=$((idx + 1))
			fi
			;;
		*)
			NORM_ARGS+=("$arg")
			;;
	esac
	idx=$((idx + 1))
done
if [[ $HAS_ANALYSIS_DIR -eq 0 ]]; then
	NORM_ARGS+=("--pn-analysis-dir" "${ANALYSIS_DIR}")
fi
PN_ARGS=("${NORM_ARGS[@]}")

# Configure dynamic library path for rustc_driver according to host OS.
RUSTC_SYSROOT="$(rustc --print sysroot)"
case "$(uname -s)" in
	Darwin)
		export DYLD_LIBRARY_PATH="${RUSTC_SYSROOT}/lib${DYLD_LIBRARY_PATH:+:${DYLD_LIBRARY_PATH}}"
		;;
	MINGW*|MSYS*|CYGWIN*)
		export PATH="${RUSTC_SYSROOT}/bin:${PATH}"
		;;
	*)
		export LD_LIBRARY_PATH="${RUSTC_SYSROOT}/lib${LD_LIBRARY_PATH:+:${LD_LIBRARY_PATH}}"
		;;
esac

if [[ -z "${PN_BIN:-}" ]]; then
	(cd "$DIR" && cargo build --release --bin pn)
	if [[ -x "${DIR}/target/release/pn.exe" ]]; then
		PN_BIN="${DIR}/target/release/pn.exe"
	else
		PN_BIN="${DIR}/target/release/pn"
	fi
fi

export RUSTC_WRAPPER="$PN_BIN"
export CARGO_TARGET_DIR="${PN_TARGET_DIR:-${DIR}/target/detect-cache}"
export RUST_BACKTRACE="${RUST_BACKTRACE:-1}"
export PN_LOG="${PN_LOG:-info}"

shell_quote_args() {
	local out=""
	local item
	for item in "$@"; do
		out+=" $(printf '%q' "$item")"
	done
	printf '%s' "${out# }"
}

extract_pkg_name() {
	local manifest="$1"
	awk '
		/^\[package\]/ { in_pkg = 1; next }
		/^\[/ { in_pkg = 0 }
		in_pkg && /^[[:space:]]*name[[:space:]]*=/ {
			line = $0
			sub(/^[^"]*"/, "", line)
			sub(/".*$/, "", line)
			print line
			exit
		}
	' "$manifest"
}

mapfile -t MANIFESTS < <(find "$DETECT_DIR" -name "Cargo.toml" | sort)
if [[ ${#MANIFESTS[@]} -eq 0 ]]; then
	echo "No Cargo.toml found under: $DETECT_DIR" >&2
	exit 1
fi

SUMMARY_ROWS=()

for manifest in "${MANIFESTS[@]}"; do
	pkg_name="$(extract_pkg_name "$manifest")"
	if [[ -z "$pkg_name" ]]; then
		pkg_name="$(basename "$(dirname "$manifest")")"
	fi

	cargo clean -p "$pkg_name" --manifest-path "$manifest" >/dev/null 2>&1 || true

	export PN_FLAGS
	PN_FLAGS="$(shell_quote_args "${PN_ARGS[@]}" -p "$pkg_name")"

	echo "==> Analyzing ${pkg_name} (${manifest})"
	cargo build --manifest-path "$manifest"

	report_file="${ANALYSIS_DIR}/${pkg_name}/report.txt"
	result="N/A"
	bug_count="N/A"
	if [[ -f "$report_file" ]]; then
		result="$(awk -F': *' '/^Result:/ { print $2; exit }' "$report_file")"
		bug_count="$(awk -F': *' '/^Bug count:/ { print $2; exit }' "$report_file")"
	fi
	SUMMARY_ROWS+=("${pkg_name}|${MODE_LABEL}|${result}|${bug_count}|${report_file}")
done

echo ""
printf "%-30s %-12s %-10s %-8s %s\n" "Crate" "Mode" "Result" "Bugs" "Report"
printf "%-30s %-12s %-10s %-8s %s\n" "-----" "----" "------" "----" "------"
for row in "${SUMMARY_ROWS[@]}"; do
	IFS='|' read -r c_name c_mode c_res c_bugs c_rep <<< "$row"
	printf "%-30s %-12s %-10s %-8s %s\n" "$c_name" "$c_mode" "$c_res" "$c_bugs" "$c_rep"
done
