# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""barker_frontier: exact integer Barker sequence & Circulant Hadamard verification package."""

from barker_frontier.core import (
    CANONICAL_BARKER_WITNESSES,
    SHARPNESS_BOUND2_SEQ15,
    alt_flip,
    alt_sum,
    aperiodic_autocorrelation,
    circulant_entry,
    enumerate_barker_sequences,
    even_odd_coset_sums,
    flip_sign,
    is_barker,
    is_int_circulant_hadamard,
    is_pm_one,
    max_nontrivial_autocorrelation,
    periodic_autocorrelation,
    quotient_coset_sums,
    reverse_seq,
    run_endpoints,
    verify_even_coset_balance,
    verify_odd_laws,
    verify_quotient_folding,
)

__version__ = "1.0.0"

__all__ = [
    "CANONICAL_BARKER_WITNESSES",
    "SHARPNESS_BOUND2_SEQ15",
    "__version__",
    "alt_flip",
    "alt_sum",
    "aperiodic_autocorrelation",
    "circulant_entry",
    "enumerate_barker_sequences",
    "even_odd_coset_sums",
    "flip_sign",
    "is_barker",
    "is_int_circulant_hadamard",
    "is_pm_one",
    "max_nontrivial_autocorrelation",
    "periodic_autocorrelation",
    "quotient_coset_sums",
    "reverse_seq",
    "run_endpoints",
    "verify_even_coset_balance",
    "verify_odd_laws",
    "verify_quotient_folding",
]
