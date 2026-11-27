# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Comprehensive Build Standard v1.2.0 test suite (B05-B14, A08, A32, A38):
- Functional & non-vacuity tests for all canonical witnesses and Pillar 1-3 laws
- Negative & boundary tests
- Regression tests (non-square even lengths, n=9, n=15 sharpness, bool rejection)
- Golden snapshot tests against frozen data/*.json
- Hypothesis property-based tests (B10)
- Metamorphic invariance tests (B14: negation, alternating flip, reversal)
- 4-way cross-language differential tests (B11/B12: Python vs Naive vs Rust vs C11)
- Surgical mutation-killing tests (B13: 6 distinct mutant operators)
- Governance, version consistency, citation syntax, README axiom parity & WCAG/CSP tests
"""

from __future__ import annotations

import json
import re
import subprocess
import sys
from collections.abc import Callable
from pathlib import Path

import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))
sys.path.insert(0, str(ROOT))

from barker_frontier import (  # noqa: E402
    CANONICAL_BARKER_WITNESSES,
    SHARPNESS_BOUND2_SEQ15,
    alt_flip,
    alt_sum,
    aperiodic_autocorrelation,
    enumerate_barker_sequences,
    even_odd_coset_sums,
    flip_sign,
    is_barker,
    is_int_circulant_hadamard,
    is_pm_one,
    max_nontrivial_autocorrelation,
    periodic_autocorrelation,
    reverse_seq,
    run_endpoints,
    verify_even_coset_balance,
    verify_odd_laws,
)
from reference.naive_oracle import (  # noqa: E402
    naive_aperiodic_autocorr,
    naive_is_barker,
    naive_is_circulant_hadamard,
)


def test_canonical_witnesses_and_nonvacuity_laws() -> None:
    assert sorted(CANONICAL_BARKER_WITNESSES) == [1, 2, 3, 4, 5, 7, 11, 13]
    for n, seq in CANONICAL_BARKER_WITNESSES.items():
        assert len(seq) == n
        assert is_barker(seq) and naive_is_barker(seq)
        for u in range(n + 1):
            assert (periodic_autocorrelation(seq, u) - n) % 4 == 0
        if n % 2 == 1:
            verify_odd_laws(seq)
        elif n > 2:
            assert is_int_circulant_hadamard(seq) and naive_is_circulant_hadamard(seq)
            verify_even_coset_balance(seq)
            assert even_odd_coset_sums(seq) == (2, 0)
            assert alt_sum(seq) == 2
    # T2d/T2e non-vacuity run endpoints on barker13
    assert run_endpoints(CANONICAL_BARKER_WITNESSES[13])[:3] == [0, 5, 7]
    assert run_endpoints(CANONICAL_BARKER_WITNESSES[11])[:4] == [0, 3, 6, 7]


def test_negative_and_regression_boundaries() -> None:
    # Constant-four & alternating-three negative-autocorrelation counterexamples
    assert not is_barker((1, 1, 1, 1))
    assert aperiodic_autocorrelation((1, 1, 1, 1), 1) == 3
    assert not is_barker((1, -1, 1))
    assert aperiodic_autocorrelation((1, -1, 1), 1) == -2
    assert aperiodic_autocorrelation((1, -1, 1), 2) == 1
    # Non-pm-one and bool rejection regression
    assert not is_pm_one((1, 0, -1))
    assert not is_pm_one((True, 1))  # bool is subclass of int; must be rejected!
    assert not is_barker((True, -1))
    # Constant sharpness regressions (13 cannot tighten to 12; 4 cannot tighten to 3)
    assert len(CANONICAL_BARKER_WITNESSES[13]) > 12
    assert len(CANONICAL_BARKER_WITNESSES[4]) > 3 and is_int_circulant_hadamard(CANONICAL_BARKER_WITNESSES[4])
    # Threshold sharpness witness: length 15 with max |C_k| == 2
    assert len(SHARPNESS_BOUND2_SEQ15) == 15
    assert max_nontrivial_autocorrelation(SHARPNESS_BOUND2_SEQ15) == 2
    assert not is_barker(SHARPNESS_BOUND2_SEQ15)
    # Invalid argument exceptions
    with pytest.raises(ValueError):
        aperiodic_autocorrelation((1, -1), -1)
    with pytest.raises(ValueError):
        periodic_autocorrelation((1, -1), -1)
    with pytest.raises(ValueError):
        enumerate_barker_sequences(-1)
    with pytest.raises(ValueError):
        even_odd_coset_sums((1, 1, -1))
    with pytest.raises(ValueError):
        verify_odd_laws((1, 1, 1, -1))
    with pytest.raises(ValueError):
        verify_even_coset_balance((1, 1, 1, 1))


def test_golden_datasets_snapshot_integrity() -> None:
    ex = json.loads((ROOT / "data" / "barker_exhaustive_n1_to_24.json").read_text(encoding="utf-8"))
    ch = json.loads((ROOT / "data" / "circulant_hadamard_n1_to_20.json").read_text(encoding="utf-8"))
    assert ex["valid_barker_lengths"] == [1, 2, 3, 4, 5, 7, 11, 13]
    assert ex["max_barker_n"] == 24
    for n in range(14, 25):
        assert ex["barker_counts_by_length"][str(n)] == 0
    assert ch["valid_ch_orders"] == [1, 4]
    assert ch["ch_counts_by_order"]["16"] == 0
    assert ch["order_4_witness"]["even_coset_sum"] == 2
    assert ch["order_4_witness"]["odd_coset_sum"] == 0


@settings(max_examples=200)
@given(st.lists(st.sampled_from([-1, 1]), min_size=1, max_size=24))
def test_property_T1a_and_metamorphic_symmetries(seq: list[int]) -> None:
    n = len(seq)
    # T1a + periodic splitting + double-sum square identity
    for u in range(n + 1):
        r_u = periodic_autocorrelation(seq, u)
        assert r_u == aperiodic_autocorrelation(seq, u) + aperiodic_autocorrelation(seq, n - u)
        assert (r_u - n) % 4 == 0
    assert sum(periodic_autocorrelation(seq, u) for u in range(n)) == sum(seq) ** 2

    # Differential check against independent naive oracle (B11/B12)
    assert is_barker(seq) == naive_is_barker(seq)
    for k in range(1, n):
        assert aperiodic_autocorrelation(seq, k) == naive_aperiodic_autocorr(seq, k)

    # Metamorphic invariance (B14): flip_sign, alt_flip, reverse_seq preserve max |C_k| & Barker status
    base_max = max_nontrivial_autocorrelation(seq)
    for variant in (flip_sign(seq), alt_flip(seq), reverse_seq(seq)):
        assert max_nontrivial_autocorrelation(variant) == base_max
        assert is_barker(variant) == is_barker(seq)

    # Even-length coset algebra identity
    if n % 2 == 0:
        se, so = even_odd_coset_sums(seq)
        assert se + so == sum(seq)
        assert se - so == alt_sum(seq)


def test_differential_python_vs_rust_and_c11() -> None:
    """B11 Differential test: verify Python exhaustive oracle matches Rust and C11 engines bit-for-bit."""
    py_counts = {str(n): len(enumerate_barker_sequences(n)) for n in range(1, 15)}

    rust_exe = ROOT / "rust" / "target" / "release" / (
        "barker-hadamard-verifier.exe" if sys.platform == "win32" else "barker-hadamard-verifier"
    )
    if rust_exe.is_file():
        r = subprocess.run([str(rust_exe), "--max-barker-n", "14", "--max-ch-n", "16", "--json"],
                           capture_output=True, text=True, check=True)
        rdata = json.loads(r.stdout)
        assert rdata["barker_counts"] == py_counts
        assert rdata["ch_counts"]["1"] == 2 and rdata["ch_counts"]["4"] == 8 and rdata["ch_counts"]["16"] == 0

    c_exe = ROOT / "c" / "build" / ("barker_cli.exe" if sys.platform == "win32" else "barker_cli")
    if c_exe.is_file():
        c = subprocess.run([str(c_exe), "--max-barker-n", "14", "--max-ch-n", "16", "--json"],
                           capture_output=True, text=True, check=True)
        cdata = json.loads(c.stdout)
        assert cdata["barker_counts"] == py_counts
        assert cdata["ch_counts"]["1"] == 2 and cdata["ch_counts"]["4"] == 8 and cdata["ch_counts"]["16"] == 0


def test_surgical_mutation_killers() -> None:
    """B13 Mutation testing: 6 deliberate semantic mutants MUST each be killed by our assertions."""
    def assert_killed(mutant_name: str, mutant_fn: Callable[[tuple[int, ...]], bool]) -> None:
        killed = False
        try:
            for seq in (
                CANONICAL_BARKER_WITNESSES[4],
                CANONICAL_BARKER_WITNESSES[13],
                (1, 1, 1, 1),
                (1, -1, 1),
                SHARPNESS_BOUND2_SEQ15,
                (1, 0, -1),
                (1, 1, -1, 1, 1, -1),
            ):
                if mutant_fn(seq) != is_barker(seq):
                    killed = True
                    break
        except Exception:
            killed = True
        assert killed, f"SURVIVING MUTANT: {mutant_name}"

    # Mutant 1: relax |C_k| <= 1 to |C_k| <= 2 (killed by SHARPNESS_BOUND2_SEQ15)
    assert_killed("relax_bound_to_2", lambda s: is_pm_one(s) and max_nontrivial_autocorrelation(s) <= 2)
    # Mutant 2: tighten |C_k| <= 1 to |C_k| == 0 (killed by barker4 / barker13)
    assert_killed("tighten_bound_to_0", lambda s: is_pm_one(s) and max_nontrivial_autocorrelation(s) == 0)
    # Mutant 3: omit is_pm_one check (killed by (1, 0, -1))
    assert_killed("drop_pm_one", lambda s: max_nontrivial_autocorrelation(s) <= 1)
    # Mutant 4: skip shift k=1 (killed by (1, 1, 1, 1) -> C_2=2 still fails, use (1,1,-1,1,1,-1) or drop k=1..2)
    assert_killed("skip_k_ge_2", lambda s: is_pm_one(s) and abs(aperiodic_autocorrelation(s, 1)) <= 1)
    # Mutant 5: ignore negative autocorrelations (check C_k <= 1 without abs)
    assert_killed(
        "drop_abs",
        lambda s: is_pm_one(s) and all(aperiodic_autocorrelation(s, k) <= 1 for k in range(1, len(s))),
    )
    # Mutant 6: wrong length barrier n <= 12
    assert_killed("cap_len_12", lambda s: is_barker(s) and len(s) <= 12)


def test_governance_versions_axioms_citations_and_wcag_csp() -> None:
    ver = (ROOT / "VERSION").read_text(encoding="utf-8").strip()
    assert re.fullmatch(r"\d+\.\d+\.\d+", ver)
    assert f"## [{ver}]" in (ROOT / "CHANGELOG.md").read_text(encoding="utf-8")
    assert f'version: "{ver}"' in (ROOT / "CITATION.cff").read_text(encoding="utf-8")

    # Axiom parity script must exit 0
    r_ax = subprocess.run([sys.executable, str(ROOT / "scripts" / "check_readme_axioms.py")],
                          capture_output=True, text=True, check=False)
    assert r_ax.returncode == 0, r_ax.stderr + r_ax.stdout

    # Offline citation syntax & bijective \cite{} check must exit 0
    r_cit = subprocess.run([sys.executable, str(ROOT / "scripts" / "check_citations.py")],
                           capture_output=True, text=True, check=False)
    assert r_cit.returncode == 0, r_cit.stderr + r_cit.stdout

    # Interactive site WCAG 2.2 AA & strict CSP verification (A38)
    site_html = (ROOT / "docs" / "site" / "index.html").read_text(encoding="utf-8")
    assert "Content-Security-Policy" in site_html
    assert "unsafe-inline" not in site_html
    assert 'class="skip-link"' in site_html
    assert 'aria-live="polite"' in site_html
    assert 'role="tablist"' in site_html
    site_css = (ROOT / "docs" / "site" / "style.css").read_text(encoding="utf-8")
    assert "prefers-reduced-motion" in site_css
