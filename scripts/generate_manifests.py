#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Generate and verify deterministic SHA-256 manifests (MANIFEST.sha256 & CHECKSUMS.sha256)."""

from __future__ import annotations

import argparse
import hashlib
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

FROZEN_ARTIFACTS = [
    "VERSION",
    "formalization.yaml",
    "lean/formalization.yaml",
    "lean/lean-toolchain",
    "lean/lakefile.toml",
    "lean/comparator.json",
    "lean/BarkerFrontier/Spec.lean",
    "lean/BarkerFrontier/PeriodicEven.lean",
    "lean/BarkerFrontier/OddSymmetry.lean",
    "lean/BarkerFrontier/OddClassification.lean",
    "lean/BarkerFrontier/Reduction.lean",
    "lean/BarkerFrontier/FormalConjecturesBridge.lean",
    "lean/BarkerFrontier/WitnessesAndAdversarial.lean",
    "lean/BarkerFrontier.lean",
    "lean/Challenge.lean",
    "lean/Solution.lean",
    "lean/PalomarChallenge.lean",
    "lean/PalomarSolution.lean",
    "lean/VerifyAxioms.lean",
    "results/lean_axioms.txt",
    "data/MANIFEST.sha256",
    "data/MANIFEST.sha256.tsr",
    "data/MANIFEST.sha256.ots",
    "data/barker_exhaustive_n1_to_24.json",
    "data/circulant_hadamard_n1_to_20.json",
    "data/odd_symmetry_audit.json",
    "data/sharpness_witnesses.json",
    "paper/main.tex",
    "paper/references.bib",
    "paper/figures/fig1_barker_sidelobe_atlas.pdf",
    "paper/figures/fig2_exhaustive_and_sharpness.pdf",
    "paper/figures/fig3_schmidt_willms_runs.pdf",
    "paper/figures/fig4_six_kernel_tcb_architecture.pdf",
    "dist/Donahue_2026_barker_hadamard_frontier.pdf",
    "dist/arxiv_submission.tar.gz",
]


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def generate() -> int:
    lines = []
    for rel in FROZEN_ARTIFACTS:
        p = ROOT / rel
        if not p.is_file():
            print(f"ERROR: Missing artifact for manifest: {rel}", file=sys.stderr)
            return 1
        lines.append(f"{sha256_file(p)}  {rel}")
    text = "\n".join(lines) + "\n"
    (ROOT / "MANIFEST.sha256").write_text(text, encoding="utf-8", newline="\n")
    (ROOT / "CHECKSUMS.sha256").write_text(text, encoding="utf-8", newline="\n")
    print(f"Wrote {len(lines)} SHA-256 entries to MANIFEST.sha256 and CHECKSUMS.sha256.")
    return 0


def verify() -> int:
    for mf in ("MANIFEST.sha256", "CHECKSUMS.sha256", "data/MANIFEST.sha256"):
        p = ROOT / mf
        if not p.is_file():
            print(f"ERROR: Missing {mf}", file=sys.stderr)
            return 1
        lines = [ln.strip() for ln in p.read_text(encoding="utf-8").splitlines() if ln.strip()]
        for ln in lines:
            expected, rel = ln.split("  ", 1)
            target = ROOT / rel
            if not target.is_file():
                print(f"ERROR: {mf} references missing file {rel}", file=sys.stderr)
                return 1
            actual = sha256_file(target)
            if actual != expected:
                print(f"ERROR: SHA-256 mismatch in {mf} for {rel}", file=sys.stderr)
                return 1
        print(f"Verified {mf}: {len(lines)}/{len(lines)} SHA-256 hashes match.")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="Generate or verify SHA-256 manifests")
    parser.add_argument("--verify", action="store_true", help="Verify existing manifests")
    args = parser.parse_args()
    return verify() if args.verify else generate()


if __name__ == "__main__":
    raise SystemExit(main())
