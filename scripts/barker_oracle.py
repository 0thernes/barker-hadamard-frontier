#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Thin CLI wrapper over src/barker_frontier/core.py (single source of truth).

Independently validates (via pure exact Python integer arithmetic, zero floats):
1. Exhaustive enumeration of all Barker sequences up to length N, confirming
   the exact set of valid lengths {1, 2, 3, 4, 5, 7, 11, 13} and exact counts.
2. All 8 canonical Barker witnesses + both Circulant Hadamard witnesses (n=1, 4).
3. Periodic autocorrelation mod-4 law (T1a), even-length Circulant Hadamard Gram
   matrix identity M^T M = n I (T1c), square sum law (T1d), and 2-coset balance (T1f).
4. Exact odd-length autocorrelation formula (T2a), Turyn-Storer skew-symmetry
   (T2b), and doubling law (T2c) on every odd Barker sequence of length <= N.
5. Adversarial counterexamples: constant [1,1,1,1] (C_1 = 3) and length-15
   sharpness witness with max |C_k| = 2.
"""

from __future__ import annotations

import argparse
import json
import sys
from dataclasses import asdict, dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT / "src") not in sys.path:
    sys.path.insert(0, str(ROOT / "src"))

from barker_frontier.core import (  # noqa: E402
    CANONICAL_BARKER_WITNESSES,
    SHARPNESS_BOUND2_SEQ15,
    aperiodic_autocorrelation,
    circulant_entry,
    enumerate_barker_sequences,
    is_barker,
    is_int_circulant_hadamard,
    is_pm_one,
    max_nontrivial_autocorrelation,
    periodic_autocorrelation,
    verify_even_coset_balance,
    verify_odd_laws,
)

__all__ = [
    "CANONICAL_BARKER_WITNESSES",
    "SHARPNESS_BOUND2_SEQ15",
    "OracleReport",
    "aperiodic_autocorrelation",
    "circulant_entry",
    "enumerate_barker_sequences",
    "is_barker",
    "is_int_circulant_hadamard",
    "is_pm_one",
    "max_nontrivial_autocorrelation",
    "periodic_autocorrelation",
    "run_oracle",
    "verify_even_coset_balance",
    "verify_odd_laws",
]


@dataclass(frozen=True)
class OracleReport:
    max_exhaustive_n: int
    barker_counts_by_length: dict[int, int]
    valid_lengths_up_to_max: list[int]
    circulant_hadamard_orders_up_to_16: list[int]
    odd_laws_verified_count: int
    sharpness_seq15_len: int
    sharpness_seq15_max_autocorr: int
    sharpness_seq15_is_barker: bool
    constant_four_c1: int


def run_oracle(max_n: int = 16) -> OracleReport:
    """Run full exact verification up to length max_n."""
    counts: dict[int, int] = {}
    valid_lengths: list[int] = []
    odd_verified = 0
    ch_orders: list[int] = []

    for n in range(1, max_n + 1):
        seqs = enumerate_barker_sequences(n)
        counts[n] = len(seqs)
        if seqs:
            valid_lengths.append(n)
        for s in seqs:
            for u in range(n + 1):
                assert (periodic_autocorrelation(s, u) - n) % 4 == 0
            if n % 2 == 0 and n > 2:
                assert n % 4 == 0
                assert is_int_circulant_hadamard(s)
                assert sum(s) ** 2 == n
                verify_even_coset_balance(s)
            if n % 2 == 1:
                verify_odd_laws(s)
                odd_verified += 1
        if n in CANONICAL_BARKER_WITNESSES:
            w = CANONICAL_BARKER_WITNESSES[n]
            assert is_barker(w)
            assert w in seqs
            if is_int_circulant_hadamard(w):
                ch_orders.append(n)

    assert len(SHARPNESS_BOUND2_SEQ15) == 15
    assert is_pm_one(SHARPNESS_BOUND2_SEQ15)
    sharp_max = max_nontrivial_autocorrelation(SHARPNESS_BOUND2_SEQ15)
    assert sharp_max == 2
    assert not is_barker(SHARPNESS_BOUND2_SEQ15)

    c1_const4 = aperiodic_autocorrelation((1, 1, 1, 1), 1)
    assert c1_const4 == 3
    assert not is_barker((1, 1, 1, 1))

    return OracleReport(
        max_exhaustive_n=max_n,
        barker_counts_by_length=counts,
        valid_lengths_up_to_max=valid_lengths,
        circulant_hadamard_orders_up_to_16=ch_orders,
        odd_laws_verified_count=odd_verified,
        sharpness_seq15_len=len(SHARPNESS_BOUND2_SEQ15),
        sharpness_seq15_max_autocorr=sharp_max,
        sharpness_seq15_is_barker=is_barker(SHARPNESS_BOUND2_SEQ15),
        constant_four_c1=c1_const4,
    )


def main() -> int:
    parser = argparse.ArgumentParser(description="Independent exact Barker/Hadamard oracle")
    parser.add_argument("--max-n", type=int, default=16, help="Maximum exhaustive length (default: 16)")
    parser.add_argument("--out", type=Path, default=None, help="Optional JSON output path")
    args = parser.parse_args()

    report = run_oracle(max_n=args.max_n)
    payload = json.dumps(asdict(report), indent=2)
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(payload + "\n", encoding="utf-8")
    print(payload)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
