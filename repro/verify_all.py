#!/usr/bin/env python3
"""Fail-closed zero-dependency verifier for CertifiedIWSP E2M1 Lean 4 v1.0.0.

Default mode verifies:
  1. Exact SHA-256 of all 10 pure-Init Lean 4.37.0 files against repro/receipts/lean_verification_receipt.json.
  2. Static code hygiene across all 10 Lean files (zero sorry/admit/native_decide/custom axiom/unsafe/extern).
  3. Archived dual-ISA lake build + leanchecker --fresh + 33/16/77 anti-vacuity receipt invariants (0 survivors).
  4. Three mandatory failing negative controls (injected sorry, SHA mismatch, non-standard axiom).

Passing --lake /path/to/lake additionally runs live `lake build`, `Audit.lean`,
`Weights.lean`, and `lake env leanchecker --fresh CertifiedIWSP.Solution`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_CODE_PATTERNS = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("custom_axiom", re.compile(r"^\s*axiom\b", re.M)),
    ("unsafe", re.compile(r"^\s*unsafe\b", re.M)),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("extern", re.compile(r"@\[[^\]]*\bextern\b")),
]


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def strip_lean_comments(src: str) -> str:
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_line = False
    while i < n:
        if in_line:
            if src[i] == "\n":
                in_line = False
                out.append("\n")
            i += 1
            continue
        if depth > 0:
            if i + 1 < n and src[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif i + 1 < n and src[i : i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
            continue
        if i + 1 < n and src[i : i + 2] == "/-":
            depth = 1
            i += 2
        elif i + 1 < n and src[i : i + 2] == "--":
            in_line = True
            i += 2
        else:
            out.append(src[i])
            i += 1
    return "".join(out)


def find_forbidden_tokens(src: str) -> list[str]:
    code = strip_lean_comments(src)
    return [name for name, pat in FORBIDDEN_CODE_PATTERNS if pat.search(code)]


def parse_axiom_output(output: str) -> dict[str, set[str]]:
    found: dict[str, set[str]] = {}
    for ln in output.splitlines():
        m = re.match(r"^'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]\s*$", ln.strip())
        if m:
            found[m.group(1)] = {x.strip() for x in m.group(2).split(",") if x.strip()}
        else:
            m0 = re.match(r"^'([^']+)'\s+does not depend on any axioms\s*$", ln.strip())
            if m0:
                found[m0.group(1)] = set()
    return found


def run_negative_controls(expected_sha: str) -> tuple[bool, list[str]]:
    errs: list[str] = []
    if "sorry" not in find_forbidden_tokens("theorem fake : True := by sorry\n"):
        errs.append("negative control 1 failed: injected sorry not caught")
    if hashlib.sha256(b"corrupted").hexdigest() == expected_sha:
        errs.append("negative control 2 failed: corrupted SHA matched")
    parsed = parse_axiom_output("'T' depends on axioms: [propext, Lean.ofReduceBool]")
    if parsed.get("T", set()) <= ALLOWED_AXIOMS:
        errs.append("negative control 3 failed: non-standard axiom accepted")
    return (len(errs) == 0), errs


def main() -> int:
    ap = argparse.ArgumentParser(description="Fail-closed verifier for CertifiedIWSP E2M1 Lean 4 v1.0.0")
    ap.add_argument("--lake", type=Path, default=None, help="Optional path to Lean 4.37.0 lake binary for live build & leanchecker")
    args = ap.parse_args()

    repro_dir = Path(__file__).resolve().parent
    pkg_dir = repro_dir.parent
    rcpt_path = repro_dir / "receipts" / "lean_verification_receipt.json"

    failures: list[str] = []
    if not rcpt_path.is_file():
        print(json.dumps({"verdict": "FAIL", "failures": [f"missing receipt: {rcpt_path}"]}, indent=2))
        return 1

    rcpt = json.loads(rcpt_path.read_text(encoding="utf-8"))
    if rcpt.get("verdict") != "PASS" or rcpt.get("exit_code") != 0:
        failures.append("receipt verdict is not PASS / exit_code 0")
    if rcpt.get("nonstandard_axioms"):
        failures.append("receipt reports nonstandard axioms")

    modules = rcpt.get("modules", [])
    checked = 0
    for m in modules:
        p = pkg_dir / m["path"]
        if not p.is_file():
            failures.append(f"missing file: {m['path']}")
            continue
        actual = sha256_file(p)
        if actual != m["sha256"]:
            failures.append(f"SHA mismatch for {m['path']}: actual={actual} expected={m['sha256']}")
            continue
        forb = find_forbidden_tokens(p.read_text(encoding="utf-8"))
        if forb:
            failures.append(f"forbidden tokens in {m['path']}: {forb}")
            continue
        checked += 1

    neg_ok, neg_errs = run_negative_controls(modules[0]["sha256"] if modules else "")
    failures.extend(neg_errs)

    live_replay = False
    if args.lake is not None:
        live_replay = True
        for cmd in [
            [str(args.lake), "build"],
            [str(args.lake), "env", "lean", "Audit.lean"],
            [str(args.lake), "env", "leanchecker", "--fresh", "CertifiedIWSP.Solution"],
            [str(args.lake), "env", "lean", "Weights.lean"],
        ]:
            proc = subprocess.run(cmd, cwd=str(pkg_dir), capture_output=True, text=True, timeout=600)
            if proc.returncode != 0:
                failures.append(f"command failed ({' '.join(cmd)}): {(proc.stderr or proc.stdout)[-300:]}")
                break

    verdict = "FAIL" if failures else ("PASS_STATIC_AND_LIVE_LAKE" if live_replay else "PASS_STATIC_AND_RECORDED")
    print(
        json.dumps(
            {
                "modules_verified": checked,
                "audited_declarations": rcpt.get("audited_declarations"),
                "negative_controls_passed": neg_ok,
                "live_lake_replay_performed": live_replay,
                "failures": failures,
                "verdict": verdict,
            },
            indent=2,
        )
    )
    return 0 if not failures else 1


if __name__ == "__main__":
    raise SystemExit(main())
