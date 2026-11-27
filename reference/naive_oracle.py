# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Independent naive reference oracle (Build Standard B12) with zero imports from src/."""

from __future__ import annotations

from collections.abc import Sequence


def _is_exact_pm_one(x: object) -> bool:
    return not isinstance(x, bool) and (x == 1 or x == -1)


def naive_aperiodic_autocorr(a: Sequence[int], k: int) -> int:
    total = 0
    for i, x in enumerate(a):
        j = i + k
        if j < len(a):
            total += x * a[j]
    return total


def naive_is_barker(a: Sequence[int]) -> bool:
    for x in a:
        if not _is_exact_pm_one(x):
            return False
    for k in range(1, len(a)):
        c = naive_aperiodic_autocorr(a, k)
        if c < -1 or c > 1:
            return False
    return True


def naive_circulant_matrix(a: Sequence[int]) -> list[list[int]]:
    n = len(a)
    return [[a[(j - i) % n] for j in range(n)] for i in range(n)]


def naive_is_circulant_hadamard(a: Sequence[int]) -> bool:
    for x in a:
        if not _is_exact_pm_one(x):
            return False
    n = len(a)
    m = naive_circulant_matrix(a)
    for i in range(n):
        for j in range(n):
            dot = sum(m[r][i] * m[r][j] for r in range(n))
            if dot != (n if i == j else 0):
                return False
    return True
