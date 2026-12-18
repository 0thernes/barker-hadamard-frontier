# SPDX-License-Identifier: Apache-2.0
"""Compare aperiodic row energy, six-column discrepancy and cyclic shifts at order 16."""

from __future__ import annotations

import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

from barker_frontier import aperiodic_autocorrelation, is_int_circulant_hadamard  # noqa: E402

# N. J. A. Sloane, https://neilsloane.com/hadamard/had.16.0.txt through had.16.4.txt.
# Each word gives one row, most significant bit first, with 1 for a minus sign.
ROWS = (
    "0000 5555 3333 6666 0f0f 5a5a 3c3c 6969 00ff 55aa 33cc 6699 0ff0 5aa5 3cc3 6996",
    "0000 5555 3333 6666 0f0f 5a5a 3c3c 6969 00ff 56a9 33cc 659a 0ff0 59a6 3cc3 6a95",
    "0000 5555 3333 6666 0f0f 5a5a 3c3c 6969 00ff 0ff0 35ca 3ac5 56a9 59a6 639c 6c93",
    "0000 5555 3333 6666 0f0f 5a5a 3c3c 6969 00ff 17e8 2ed1 39c6 4bb4 5ca3 659a 728d",
    "0000 550f 3333 6655 0f3c 5a66 3c69 695a 00ff 55f0 33cc 66aa 0fc3 5a99 3c96 69a5",
)
LEVELS = (Fraction(1, 3), Fraction(3, 7), Fraction(1, 2), Fraction(5, 9), Fraction(1))
SUPPORT = (0, 1, 2, 4, 8, 15)
# Minimum energy, all minimizing rows, peak on SUPPORT, counts at LEVELS.
EXPECTED = (
    (248, (14, 15), LEVELS[0], (448, 0, 6720, 0, 840)),
    (200, (11, 13), LEVELS[1], (192, 768, 5952, 256, 840)),
    (120, (10, 11), LEVELS[1], (64, 1152, 5568, 384, 840)),
    (120, (10, 13, 15), LEVELS[1], (0, 1344, 5376, 448, 840)),
    (88, (5,), LEVELS[2], (0, 1344, 5376, 448, 840)),
)


def matrix(words: str) -> list[tuple[int, ...]]:
    masks = [int(word, 16) for word in words.split()]
    if len(masks) != 16 or masks[0] != 0 or any(not 0 <= x < 65536 for x in masks):
        raise ValueError("Expected 16 rows with an all-positive first row")
    if any((a ^ b).bit_count() != 8 for a, b in combinations(masks, 2)):
        raise ValueError("Nonorthogonal rows")
    return [tuple(1 - 2 * ((x >> j) & 1) for j in reversed(range(16))) for x in masks]


def peak(rows: list[tuple[int, ...]], cols: tuple[int, ...]) -> Fraction:
    """Minimize the largest absolute weighted row sum after dropping row zero."""
    sides = {frozenset(c for c in cols if row[c] == sign) for row in rows[1:] for sign in (-1, 1)}
    if frozenset() in sides:
        return Fraction(1)
    singles = {c for c in cols if {c} in sides}
    rest = sorted(set(cols) - singles)

    # If the smaller side has normalized mass m, the absolute row sum is 1 - 2m.
    # Each side has mass at least two if singletons get weight two and others one.
    # Conversely, take each singleton twice, then match the remaining columns
    # to a copy of themselves along two-element sides. Each column occurs twice,
    # so some side has normalized mass at most 2 / (6 + len(singles)).
    if not any(all(a != b and {a, b} in sides for a, b in zip(rest, perm, strict=True)) for perm in permutations(rest)):
        raise ValueError(f"No matching for {cols}")
    return Fraction(2 + len(singles), 6 + len(singles))


def check_shifts(peaks: dict[tuple[int, ...], Fraction]) -> None:
    """Compare the same six minus positions under binary and cyclic translation."""
    binary = cyclic = 0
    for cols, value in peaks.items():
        # For six negatives, autocorrelation is -8 + 4 times the overlap.
        perfect = all(sum((j ^ k) in cols for j in cols) == 2 for k in range(1, 16))
        if perfect != (value == Fraction(1, 3)):
            raise ValueError(f"Binary shifts disagree with the Sylvester optimum on {cols}")
        binary += perfect
        cyclic += is_int_circulant_hadamard(tuple(1 - 2 * (j in cols) for j in range(16)))
    if (binary, cyclic) != (448, 0):
        raise ValueError((binary, cyclic))
    print(f"Perfect six-minus words under binary shifts: {binary}, cyclic shifts: {cyclic}")


def main() -> int:
    print("Peak levels:", ", ".join(map(str, LEVELS)))
    for i, (words, expected) in enumerate(zip(ROWS, EXPECTED, strict=True)):
        rows = matrix(words)
        energies = [sum(aperiodic_autocorrelation(row, k) ** 2 for k in range(1, 16)) for row in rows]
        energy = min(energies)
        winners = tuple(j for j, e in enumerate(energies) if e == energy)
        peaks = {cols: peak(rows, cols) for cols in combinations(range(16), 6)}
        counts = Counter(peaks.values())
        hist = tuple(counts[x] for x in LEVELS)
        if len(peaks) != 8008 or (energy, winners, peaks[SUPPORT], hist) != expected:
            raise ValueError(f"Unexpected Had.16.{i} result")
        if i == 0:
            check_shifts(peaks)
            print("Matrix    rows (zero-based)   energy    MF      L4^4/256  -peak(S)  counts by peak")
        print(
            f"Had.16.{i}  {winners!s:20}{energy:<10}{Fraction(128, energy)!s:8}"
            f"{1 + Fraction(energy, 128)!s:10}{-peaks[SUPPORT]!s:10}{hist}"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
