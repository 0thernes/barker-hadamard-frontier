# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Independent tests for scripts/barker_oracle.py and scripts/check_readme_axioms.py."""

from __future__ import annotations

import sys
from pathlib import Path

import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

SCRIPTS_DIR = Path(__file__).resolve().parent.parent / "scripts"
sys.path.insert(0, str(SCRIPTS_DIR))

import barker_oracle as bo  # noqa: E402


def test_canonical_witnesses_all_valid() -> None:
    assert sorted(bo.CANONICAL_BARKER_WITNESSES) == [1, 2, 3, 4, 5, 7, 11, 13]
    for n, seq in bo.CANONICAL_BARKER_WITNESSES.items():
        assert len(seq) == n
        assert bo.is_barker(seq)
        if n % 2 == 1:
            bo.verify_odd_laws(seq)


def test_circulant_hadamard_witnesses_and_square_law() -> None:
    assert bo.is_int_circulant_hadamard(bo.CANONICAL_BARKER_WITNESSES[1])
    assert bo.is_int_circulant_hadamard(bo.CANONICAL_BARKER_WITNESSES[4])
    assert sum(bo.CANONICAL_BARKER_WITNESSES[4]) ** 2 == 4
    assert not bo.is_int_circulant_hadamard(bo.CANONICAL_BARKER_WITNESSES[2])
    assert not bo.is_int_circulant_hadamard((1, 1, 1, 1))


def test_exhaustive_oracle_up_to_16() -> None:
    report = bo.run_oracle(max_n=16)
    assert report.valid_lengths_up_to_max == [1, 2, 3, 4, 5, 7, 11, 13]
    assert report.circulant_hadamard_orders_up_to_16 == [1, 4]
    # Exact total Barker counts for n <= 16 (unquotiented; OEIS A091704 mods out reversals/negations):
    # n=1:2, n=2:4, n=3:4, n=4:8, n=5:4, n=7:4, n=11:4, n=13:4, all other n<=16: 0
    expected_counts = {
        1: 2, 2: 4, 3: 4, 4: 8, 5: 4, 6: 0, 7: 4, 8: 0,
        9: 0, 10: 0, 11: 4, 12: 0, 13: 4, 14: 0, 15: 0, 16: 0,
    }
    assert report.barker_counts_by_length == expected_counts
    assert report.odd_laws_verified_count == 2 + 4 + 4 + 4 + 4 + 4


def test_adversarial_counterexamples_and_sharpness() -> None:
    assert not bo.is_barker((1, 1, 1, 1))
    assert bo.aperiodic_autocorrelation((1, 1, 1, 1), 1) == 3
    assert not bo.is_barker((1, 0, -1))
    assert len(bo.SHARPNESS_BOUND2_SEQ15) == 15
    assert bo.max_nontrivial_autocorrelation(bo.SHARPNESS_BOUND2_SEQ15) == 2
    assert not bo.is_barker(bo.SHARPNESS_BOUND2_SEQ15)


def test_invalid_inputs_raise() -> None:
    with pytest.raises(ValueError):
        bo.aperiodic_autocorrelation((1, -1), -1)
    with pytest.raises(ValueError):
        bo.enumerate_barker_sequences(-1)


@settings(max_examples=200)
@given(st.lists(st.sampled_from([-1, 1]), min_size=1, max_size=24))
def test_periodic_mod_four_property_T1a(seq: list[int]) -> None:
    n = len(seq)
    for u in range(n + 1):
        r_u = bo.periodic_autocorrelation(seq, u)
        assert r_u == bo.aperiodic_autocorrelation(seq, u) + bo.aperiodic_autocorrelation(seq, n - u)
        assert (r_u - n) % 4 == 0
    # Also verify double-sum square identity: sum_u R_u(a) = (sum a_i)^2
    assert sum(bo.periodic_autocorrelation(seq, u) for u in range(n)) == sum(seq) ** 2
