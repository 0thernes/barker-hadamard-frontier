# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Clean-clone quickstart demonstration for barker-hadamard-frontier (Build Standard A03/A04/A43)."""

from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

from barker_frontier import (  # noqa: E402
    CANONICAL_BARKER_WITNESSES,
    SHARPNESS_BOUND2_SEQ15,
    aperiodic_autocorrelation,
    even_odd_coset_sums,
    is_barker,
    is_int_circulant_hadamard,
    max_nontrivial_autocorrelation,
    run_endpoints,
    verify_even_coset_balance,
    verify_odd_laws,
    verify_quotient_folding,
)


def main() -> int:
    print("barker-hadamard-frontier quickstart demo (exact integer arithmetic)")
    print("=" * 68)
    for n, seq in sorted(CANONICAL_BARKER_WITNESSES.items()):
        assert is_barker(seq)
        ac = [aperiodic_autocorrelation(seq, k) for k in range(1, n)]
        ch = is_int_circulant_hadamard(seq)
        extra = ""
        if n % 2 == 1:
            verify_odd_laws(seq)
            ends = run_endpoints(seq)
            extra = f" | odd laws OK | runs={ends}"
        elif n > 2:
            verify_even_coset_balance(seq)
            se, so = even_odd_coset_sums(seq)
            qf = verify_quotient_folding(seq, 2)
            extra = f" | Circulant Hadamard={ch} | cosets=({se},{so}) | T1g(d=2)={qf}"
        print(f"n={n:2d}: max|C_k|={max_nontrivial_autocorrelation(seq)} | C_k={ac}{extra}")

    sharp_max = max_nontrivial_autocorrelation(SHARPNESS_BOUND2_SEQ15)
    assert sharp_max == 2 and not is_barker(SHARPNESS_BOUND2_SEQ15)
    print("-" * 68)
    print(f"Adversarial sharpness (n=15): max|C_k|={sharp_max}, is_barker={is_barker(SHARPNESS_BOUND2_SEQ15)}")
    print("All quickstart checks PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
