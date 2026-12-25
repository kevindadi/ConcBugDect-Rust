#!/usr/bin/env python3
"""Evaluate ConcBugDect-Rust SARIF/text reports against real-bugs target symbols.

Distinguishes clean detections (`DETECTED_CLEAN`: matched primary `expected_rules`
at `expected_symbols` with zero `unexpected_rules`) from noisy detections
(`DETECTED_NOISY`: matched primary rules/symbols, but also emitted rules outside
`expected_rules ∪ companion_rules`), and tracks formal Petri-net vs static-lint
verification basis counts.
"""

import argparse
import glob
import json
import os
import re
import sys
import tomllib

FN_RE = re.compile(
    r"^(\s*)(?:pub(?:\([^)]*\))?\s+)?(?:async\s+)?(?:unsafe\s+)?(?:const\s+)?fn\s+([A-Za-z_][A-Za-z0-9_]*)"
)
IMPL_RE = re.compile(r"^\s*(?:unsafe\s+)?impl\b[^{]*")

STATUS_ORDER = [
    "DETECTED_CLEAN",
    "DETECTED_NOISY",
    "DETECTED_WRONG_SITE",
    "DETECTED_OTHER",
    "MISSED",
    "BUILD_OR_PN_ERR",
    "NO_REPORT",
    "TIMEOUT",
]


def norm_slashes(s: str) -> str:
    return s.replace("\\", "/")


def enclosing_context(file_path: str, line_no) -> list[str]:
    if not file_path or not line_no or not os.path.isfile(file_path):
        return []
    try:
        with open(file_path, encoding="utf-8", errors="replace") as f:
            lines = f.read().splitlines()
    except OSError:
        return []
    if not lines:
        return []
    idx = min(max(int(line_no) - 1, 0), len(lines) - 1)
    out: list[str] = []
    fn_found = False
    for i in range(idx, -1, -1):
        line = lines[i]
        if not fn_found:
            m = FN_RE.match(line)
            if m:
                indent, fn_name = m.group(1), m.group(2)
                out.append(fn_name)
                fn_found = True
                if len(indent) == 0:
                    break
        else:
            im = IMPL_RE.match(line)
            if im:
                out.append(im.group(0).strip())
                break
    return out


def find_first(base_dir: str, filename: str):
    matches = sorted(
        glob.glob(os.path.join(base_dir, "**", filename), recursive=True)
    )
    return matches[0] if matches else None


def load_case(catalog_path: str, case_id: str) -> dict:
    with open(catalog_path, "rb") as f:
        catalog = tomllib.load(f)
    for c in catalog.get("cases", []):
        if c.get("id") == case_id:
            return c
    raise SystemExit(f"Case id not found in {catalog_path}: {case_id}")


def evaluate_run(args: argparse.Namespace) -> dict:
    case = load_case(args.catalog, args.case_id)
    report_path = find_first(args.analysis_dir, "report.txt")
    sarif_path = find_first(args.analysis_dir, "report.sarif")
    summary_path = find_first(args.analysis_dir, "summary.json")

    bug_count = None
    rules_found: list[str] = []
    if report_path:
        with open(report_path, encoding="utf-8", errors="replace") as f:
            txt = f.read()
        m = re.search(r"Bug count:\s*(\d+)", txt)
        if m:
            bug_count = int(m.group(1))
        seen = set()
        for r in re.findall(r"\[(PN\d{3})\]", txt):
            if r not in seen:
                seen.add(r)
                rules_found.append(r)

    sarif_results = None
    if sarif_path:
        try:
            with open(sarif_path, encoding="utf-8") as f:
                sarif_doc = json.load(f)
            runs = sarif_doc.get("runs", [])
            sarif_results = runs[0].get("results", []) if runs else []
        except (OSError, json.JSONDecodeError):
            sarif_results = None

    if sarif_results is not None:
        if bug_count is None:
            bug_count = len(sarif_results)
        seen = set(rules_found)
        for res in sarif_results:
            rid = res.get("ruleId")
            if rid and rid not in seen:
                seen.add(rid)
                rules_found.append(rid)

    metrics = {}
    if summary_path:
        try:
            with open(summary_path, encoding="utf-8") as f:
                metrics = json.load(f).get("metrics", {}) or {}
        except (OSError, json.JSONDecodeError):
            metrics = {}

    expected_rules = list(case.get("expected_rules", []))
    companion_rules = list(case.get("companion_rules", []))
    expected_set = set(expected_rules)
    allowed_set = expected_set | set(companion_rules)

    target_symbols = list(case.get("expected_symbols", []))

    rule_matched = False
    symbol_matched = False
    matched_symbols: list[str] = []
    matched_sym_set: set[str] = set()
    matched_bases: list[str] = []

    case_dir = os.path.join(args.repo_root, case["path"])

    if sarif_results is not None:
        for res in sarif_results:
            rid = res.get("ruleId", "")
            if rid not in expected_set:
                continue
            rule_matched = True
            basis = (res.get("properties") or {}).get("verificationBasis")
            if basis and basis not in matched_bases:
                matched_bases.append(basis)
            if not target_symbols:
                symbol_matched = True
                continue
            sym_parts: list[str] = []
            uri_parts: list[str] = []
            msg_text = res.get("message", {}).get("text", "")
            if msg_text:
                sym_parts.append(norm_slashes(msg_text))
            for loc in res.get("locations", []) or []:
                lmsg = loc.get("message", {}).get("text", "")
                if lmsg:
                    sym_parts.append(norm_slashes(lmsg))
                phys = loc.get("physicalLocation", {}) or {}
                uri = phys.get("artifactLocation", {}).get("uri", "")
                if uri:
                    uri_parts.append(norm_slashes(uri))
                start_line = (phys.get("region", {}) or {}).get("startLine")
                if uri and start_line:
                    resolved = uri if os.path.isabs(uri) else os.path.join(case_dir, uri)
                    ctx = enclosing_context(resolved, start_line)
                    sym_parts.extend(ctx)
            sym_haystack = "\n".join(sym_parts)
            uri_haystack = "\n".join(uri_parts)
            for sym in target_symbols:
                norm_sym = norm_slashes(sym)
                if "/" in norm_sym or norm_sym.endswith(".rs"):
                    hit = norm_sym in uri_haystack or norm_sym in sym_haystack
                else:
                    hit = (
                        re.search(
                            rf"(?<![A-Za-z0-9_]){re.escape(sym)}(?![A-Za-z0-9_])",
                            sym_haystack,
                        )
                        is not None
                    )
                if hit:
                    symbol_matched = True
                    if sym not in matched_sym_set:
                        matched_sym_set.add(sym)
                        matched_symbols.append(sym)
    elif report_path:
        rule_matched = any(r in expected_set for r in rules_found)
        symbol_matched = len(target_symbols) == 0

    unexpected_rules = sorted(r for r in rules_found if r not in allowed_set)

    if args.timed_out:
        status = "TIMEOUT"
    elif args.exit_code != 0 and not report_path:
        status = "BUILD_OR_PN_ERR"
    elif not report_path:
        status = "NO_REPORT"
    elif bug_count == 0:
        status = "MISSED"
    elif rule_matched and symbol_matched:
        status = "DETECTED_NOISY" if unexpected_rules else "DETECTED_CLEAN"
    elif rule_matched and not symbol_matched:
        status = "DETECTED_WRONG_SITE"
    else:
        status = "DETECTED_OTHER"

    return {
        "id": case["id"],
        "tier": case.get("tier", "core"),
        "category": case["category"],
        "kind": case["kind"],
        "source": case["source"],
        "fn_tag": case.get("fn_tag", ""),
        "role": args.role,
        "target_crate": args.target_crate,
        "mode": case["mode"],
        "expected_rules": expected_rules,
        "companion_rules": companion_rules,
        "expected_symbols": target_symbols,
        "matched_symbols": matched_symbols,
        "matched_verification_bases": matched_bases,
        "status": status,
        "bug_count": bug_count,
        "formal_findings_count": metrics.get("formal_findings_count"),
        "static_lint_findings_count": metrics.get("static_lint_findings_count"),
        "rules_found": rules_found,
        "unexpected_rules": unexpected_rules,
        "places": metrics.get("places"),
        "transitions": metrics.get("transitions"),
        "state_classes": metrics.get("state_classes"),
        "truncated": metrics.get("truncated"),
        "confidence": metrics.get("confidence"),
        "exit_code": args.exit_code,
        "elapsed_ms": args.elapsed_ms,
        "report_path": report_path,
        "sarif_path": sarif_path,
    }


def summarize_results(args: argparse.Namespace) -> None:
    with open(args.results, encoding="utf-8-sig") as f:
        data = json.load(f)
    if isinstance(data, dict):
        data = [data]

    buckets = [
        ("Core (driver)", "core"),
        ("Stretch (driver)", "stretch"),
    ]

    print("=== Tier Breakdown (Entry-Function Binary Drivers Only) ===")
    for label, tier in buckets:
        rows = [r for r in data if r.get("tier", "core") == tier]
        if not rows:
            continue
        counts = {s: 0 for s in STATUS_ORDER}
        for r in rows:
            st = r.get("status", "NO_REPORT")
            counts[st] = counts.get(st, 0) + 1
        summary_parts = [f"{s}={counts[s]}" for s in STATUS_ORDER if counts.get(s, 0) > 0]
        clean = counts["DETECTED_CLEAN"]
        noisy = counts["DETECTED_NOISY"]
        print(
            f"  {label:18s} ({len(rows):2d}): clean={clean}/{len(rows)}, noisy={noisy} | "
            + ", ".join(summary_parts)
        )

    unexpected_rows = [r for r in data if r.get("unexpected_rules")]
    if unexpected_rows:
        print("")
        print(f"=== Runs With Unexpected Rules ({len(unexpected_rows)}) ===")
        for r in unexpected_rows:
            print(
                f"  {r['id']:28s} | tier={r.get('tier', 'core'):7s} | status={r.get('status'):19s} "
                f"| unexpected={','.join(r.get('unexpected_rules') or [])} "
                f"| expected={','.join(r.get('expected_rules') or [])}"
            )

    backlog = [
        r
        for r in data
        if r.get("tier", "core") == "core" and r.get("status") != "DETECTED_CLEAN"
    ]
    print("")
    print(f"=== Exposed FN / Noise Backlog ({len(backlog)} core runs not DETECTED_CLEAN) ===")
    if not backlog:
        print("  (none)")
    else:
        for r in backlog:
            print(
                f"  {r['id']:28s} | tag={r.get('fn_tag') or '-':6s} "
                f"| {r['status']:19s} | found={','.join(r.get('rules_found') or []) or '-':16s} "
                f"| expected={','.join(r.get('expected_rules') or [])} "
                f"| syms={','.join(r.get('expected_symbols') or [])}"
            )

    if args.strict and unexpected_rows:
        print(
            f"\nSTRICT MODE FAILURE: {len(unexpected_rows)} run(s) emitted unexpected rules.",
            file=sys.stderr,
        )
        raise SystemExit(1)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_eval = sub.add_parser("eval", help="Evaluate one real-bug target run")
    p_eval.add_argument("--catalog", required=True)
    p_eval.add_argument("--case-id", required=True)
    p_eval.add_argument("--role", choices=["driver"], default="driver")
    p_eval.add_argument("--target-crate", required=True)
    p_eval.add_argument("--analysis-dir", required=True)
    p_eval.add_argument("--repo-root", required=True)
    p_eval.add_argument("--exit-code", type=int, required=True)
    p_eval.add_argument("--elapsed-ms", type=int, required=True)
    p_eval.add_argument("--timed-out", action="store_true")

    p_sum = sub.add_parser("summarize", help="Summarize results.json")
    p_sum.add_argument("--results", required=True)
    p_sum.add_argument(
        "--strict",
        action="store_true",
        help="Exit non-zero if any run emits unexpected_rules outside expected_rules U companion_rules",
    )

    args = parser.parse_args()
    if args.cmd == "eval":
        record = evaluate_run(args)
        print(json.dumps(record))
    else:
        summarize_results(args)


if __name__ == "__main__":
    main()
