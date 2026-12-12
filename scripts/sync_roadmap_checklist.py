#!/usr/bin/env python3
"""
Synchronize roadmap capability task checkboxes (`- [ ]` <-> `- [x]`) in
`docs/roadmap-*.md` and open GitHub Pull Request descriptions based on
repository implementation probes.

Probe syntax (embedded as an invisible Markdown HTML comment on a task line):
  - [ ] **[S-001] Title** <!-- probe: id=S-001; all=symbol:crates/pn-ir/src/net.rs:WriterWaiting,test:crates/pn-model/src/lib.rs:rwlock_writer_preference -->

Supported atomic probe predicates (separated by `,` inside `all=`):
  - `path:<relpath>`               -> file or directory `<relpath>` exists
  - `symbol:<relpath>:<needle>`    -> `<relpath>` exists and contains `<needle>`
  - `regex:<relpath>:<pattern>`    -> `<relpath>` exists and matches regex `<pattern>`
  - `test:<relpath>:<fn_name>`     -> `<relpath>` exists and defines `fn <fn_name>`
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Dict, List, Optional, Tuple

PROBE_COMMENT_RE = re.compile(r"<!--\s*probe:\s*(.*?)\s*-->")
TASK_LINE_RE = re.compile(r"^(\s*-\s*\[)([ xX])(\]\s*)(.*)$")
TASK_ID_RE = re.compile(r"\*\*\[([A-Z]+-\d+)\]")


def parse_probe_comment(comment_body: str) -> Tuple[Optional[str], List[str]]:
    item_id: Optional[str] = None
    predicates: List[str] = []
    for part in comment_body.split(";"):
        part = part.strip()
        if not part:
            continue
        if part.startswith("id="):
            item_id = part[len("id=") :].strip()
        elif part.startswith("all="):
            raw = part[len("all=") :].strip()
            predicates = [p.strip() for p in raw.split(",") if p.strip()]
    return item_id, predicates


def eval_predicate(repo_root: Path, pred: str) -> bool:
    if pred.startswith("path:"):
        rel = pred[len("path:") :].strip()
        return (repo_root / rel).exists()
    if pred.startswith("symbol:"):
        rest = pred[len("symbol:") :]
        rel, sep, needle = rest.partition(":")
        if not sep:
            return False
        target = repo_root / rel.strip()
        if not target.is_file():
            return False
        return needle in target.read_text(encoding="utf-8", errors="replace")
    if pred.startswith("regex:"):
        rest = pred[len("regex:") :]
        rel, sep, pattern = rest.partition(":")
        if not sep:
            return False
        target = repo_root / rel.strip()
        if not target.is_file():
            return False
        text = target.read_text(encoding="utf-8", errors="replace")
        return re.search(pattern, text, flags=re.MULTILINE) is not None
    if pred.startswith("test:"):
        rest = pred[len("test:") :]
        rel, sep, fn_name = rest.partition(":")
        if not sep:
            return False
        target = repo_root / rel.strip()
        if not target.is_file():
            return False
        text = target.read_text(encoding="utf-8", errors="replace")
        return re.search(rf"\bfn\s+{re.escape(fn_name.strip())}\b", text) is not None
    raise ValueError(f"Unsupported probe predicate: {pred!r}")


def evaluate_probes(repo_root: Path, predicates: List[str]) -> bool:
    if not predicates:
        return False
    return all(eval_predicate(repo_root, p) for p in predicates)


def collect_registry_from_docs(repo_root: Path) -> Dict[str, List[str]]:
    registry: Dict[str, List[str]] = {}
    docs_dir = repo_root / "docs"
    if not docs_dir.is_dir():
        return registry
    for md_file in sorted(docs_dir.glob("roadmap-*.md")):
        for line in md_file.read_text(encoding="utf-8", errors="replace").splitlines():
            m = PROBE_COMMENT_RE.search(line)
            if not m:
                continue
            item_id, preds = parse_probe_comment(m.group(1))
            if item_id and preds:
                registry[item_id] = preds
    return registry


def sync_markdown_text(
    text: str,
    repo_root: Path,
    registry: Dict[str, List[str]],
) -> Tuple[str, bool, List[str], List[str]]:
    lines = text.splitlines(keepends=True)
    out_lines: List[str] = []
    changed = False
    checked_ids: List[str] = []
    unchecked_ids: List[str] = []

    for line in lines:
        stripped_nl = line.rstrip("\r\n")
        nl = line[len(stripped_nl) :]
        tm = TASK_LINE_RE.match(stripped_nl)
        if not tm:
            out_lines.append(line)
            continue

        prefix, cur_mark, mid, rest = tm.groups()
        pm = PROBE_COMMENT_RE.search(rest)
        item_id: Optional[str] = None
        preds: List[str] = []
        if pm:
            item_id, preds = parse_probe_comment(pm.group(1))
        if not item_id:
            idm = TASK_ID_RE.search(rest)
            if idm:
                item_id = idm.group(1)
        if not preds and item_id and item_id in registry:
            preds = registry[item_id]

        if not preds:
            out_lines.append(line)
            continue

        done = evaluate_probes(repo_root, preds)
        new_mark = "x" if done else " "
        label = item_id or "<inline>"
        if done:
            checked_ids.append(label)
        else:
            unchecked_ids.append(label)

        if cur_mark.lower() != new_mark:
            changed = True
        out_lines.append(f"{prefix}{new_mark}{mid}{rest}{nl}")

    return "".join(out_lines), changed, checked_ids, unchecked_ids


def sync_open_prs(repo_root: Path, registry: Dict[str, List[str]], pr_number: Optional[int]) -> int:
    if pr_number is not None:
        raw = subprocess.check_output(
            ["gh", "pr", "view", str(pr_number), "--json", "number,body,headRefName"],
            cwd=repo_root,
            text=True,
        )
        prs = [json.loads(raw)]
    else:
        raw = subprocess.check_output(
            ["gh", "pr", "list", "--state", "open", "--json", "number,body,headRefName"],
            cwd=repo_root,
            text=True,
        )
        prs = [
            p
            for p in json.loads(raw)
            if str(p.get("headRefName", "")).startswith("roadmap/")
            or "<!-- probe:" in str(p.get("body", ""))
        ]

    updated = 0
    for pr in prs:
        num = pr["number"]
        body = pr.get("body") or ""
        new_body, changed, checked, _ = sync_markdown_text(body, repo_root, registry)
        if changed:
            with tempfile.NamedTemporaryFile("w", encoding="utf-8", suffix=".md", delete=False) as tf:
                tf.write(new_body)
                tmp_path = Path(tf.name)
            try:
                subprocess.check_call(
                    ["gh", "pr", "edit", str(num), "--body-file", str(tmp_path)],
                    cwd=repo_root,
                )
                updated += 1
                print(f"[roadmap-sync] updated PR #{num} (checked: {checked})")
            finally:
                tmp_path.unlink(missing_ok=True)
    return updated


def run_self_test() -> None:
    with tempfile.TemporaryDirectory() as td:
        root = Path(td)
        (root / "src").mkdir()
        (root / "src" / "demo.rs").write_text(
            "pub enum Demo { Ready }\n#[test]\nfn demo_works() {}\n",
            encoding="utf-8",
        )
        sample = (
            "- [ ] **[S-901] Ready item** <!-- probe: id=S-901; all=symbol:src/demo.rs:Ready,test:src/demo.rs:demo_works -->\n"
            "- [x] **[S-902] Missing item** <!-- probe: id=S-902; all=path:src/missing.rs -->\n"
        )
        updated, changed, checked, unchecked = sync_markdown_text(sample, root, {})
        assert changed, "expected self-test markdown to change"
        assert "- [x] **[S-901]" in updated, f"S-901 not checked: {updated}"
        assert "- [ ] **[S-902]" in updated, f"S-902 not unchecked: {updated}"
        assert checked == ["S-901"] and unchecked == ["S-902"]
    print("[roadmap-sync] self-test passed")


def main() -> int:
    parser = argparse.ArgumentParser(description="Auto-check roadmap items in docs and PRs.")
    parser.add_argument("--repo-root", default=".", help="Repository root path")
    parser.add_argument("--write", action="store_true", help="Update docs/roadmap-*.md in place")
    parser.add_argument("--sync-open-prs", action="store_true", help="Sync open roadmap PR bodies via gh")
    parser.add_argument("--pr-number", type=int, default=None, help="Sync a specific PR number via gh")
    parser.add_argument("--self-test", action="store_true", help="Run internal unit self-test")
    args = parser.parse_args()

    if args.self_test:
        run_self_test()
        return 0

    repo_root = Path(args.repo_root).resolve()
    registry = collect_registry_from_docs(repo_root)
    docs_dir = repo_root / "docs"
    md_files = sorted(docs_dir.glob("roadmap-*.md")) if docs_dir.is_dir() else []

    any_doc_changed = False
    for md in md_files:
        orig = md.read_text(encoding="utf-8", errors="replace")
        new_text, changed, checked, unchecked = sync_markdown_text(orig, repo_root, registry)
        print(
            f"[roadmap-sync] {md.relative_to(repo_root)}: "
            f"checked={len(checked)} pending={len(unchecked)} changed={changed}"
        )
        if changed and args.write:
            md.write_text(new_text, encoding="utf-8")
            any_doc_changed = True

    if args.sync_open_prs or args.pr_number is not None:
        sync_open_prs(repo_root, registry, args.pr_number)

    if any_doc_changed:
        print("[roadmap-sync] markdown checklist files updated.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
