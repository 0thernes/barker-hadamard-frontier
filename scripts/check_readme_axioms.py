#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Verify verbatim parity between results/lean_axioms.txt and README.md,
and assert every audited declaration uses only permitted standard Lean axioms
(zero sorryAx, zero native_decide/_native, zero custom axioms).
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

PERMITTED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
FORBIDDEN_TOKENS = ("sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler", "_native")


def main() -> int:
    root = Path(__file__).resolve().parent.parent
    axioms_path = root / "results" / "lean_axioms.txt"
    readme_path = root / "README.md"

    if not axioms_path.is_file():
        print(f"ERROR: Missing {axioms_path}", file=sys.stderr)
        return 1
    if not readme_path.is_file():
        print(f"ERROR: Missing {readme_path}", file=sys.stderr)
        return 1

    axioms_text = axioms_path.read_text(encoding="utf-8").strip().replace("\r\n", "\n")
    readme_text = readme_path.read_text(encoding="utf-8").replace("\r\n", "\n")

    if not axioms_text:
        print("ERROR: results/lean_axioms.txt is empty", file=sys.stderr)
        return 1

    for tok in FORBIDDEN_TOKENS:
        if tok in axioms_text:
            print(f"ERROR: Forbidden axiom token '{tok}' found in {axioms_path}", file=sys.stderr)
            return 1

    # Rejoin multi-line wrapped `#print axioms` entries before parsing
    merged: list[str] = []
    for raw in axioms_text.splitlines():
        s = raw.strip()
        if not s:
            continue
        if s.startswith("'"):
            merged.append(s)
        elif merged:
            merged[-1] = f"{merged[-1]} {s}"
        else:
            print(f"ERROR: Unexpected leading continuation line in {axioms_path}: {s}", file=sys.stderr)
            return 1

    checked = 0
    for ln in merged:
        m_dep = re.match(r"^'([^']+)' depends on axioms: \[(.*)\]$", ln)
        m_none = re.match(r"^'([^']+)' does not depend on any axioms$", ln)
        if m_dep:
            decl, ax_str = m_dep.group(1), m_dep.group(2)
            ax_set = {a.strip() for a in ax_str.split(",") if a.strip()}
            disallowed = ax_set - PERMITTED_AXIOMS
            if disallowed:
                print(f"ERROR: Declaration {decl} uses disallowed axioms: {sorted(disallowed)}", file=sys.stderr)
                return 1
            checked += 1
        elif m_none:
            checked += 1
        else:
            print(f"ERROR: Unexpected line in {axioms_path}: {ln}", file=sys.stderr)
            return 1

    if checked < 15:
        print(f"ERROR: Expected at least 15 audited declarations, got {checked}", file=sys.stderr)
        return 1

    if axioms_text not in readme_text:
        print("ERROR: Verbatim results/lean_axioms.txt block not found in README.md", file=sys.stderr)
        return 1

    print(f"OK: {checked} Lean declarations audited cleanly; README.md matches results/lean_axioms.txt verbatim.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
