# Changelog (`barker-hadamard-frontier`)

## [1.0.0] — 2026-11-26
- Initial sovereign zero-Mathlib Lean 4.35.0 release (`BarkerFrontier` + Palomar Comparator contract `T1a`–`T3d` + `ALL`).
- Proved Pillar 1 (`T1a`–`T1d`): periodic mod-4 law, impossibility of $n \equiv 2 \pmod 4$ ($n \ge 6$), even Barker $\Rightarrow$ integer Circulant Hadamard matrix, and perfect-square sum law $(\sum a_i)^2 = n$.
- Proved Pillar 2 (`T2a`–`T2f`): complete odd-length Barker classification $n \in \{1, 3, 5, 7, 11, 13\}$ via Turyn–Storer symmetry/doubling and mechanized Schmidt–Willms run analysis (involution half-counting + 3-spacing bound + one-step telescoping potential).
- Proved Pillar 3 (`T3a`–`T3d`): kernel-checked reduction `H_CirculantHadamard → UpstreamBarkerConjecture`, unconditional $n > 13$ structural filter, verbatim upstream statement bridge to `google-deepmind/formal-conjectures` commit `9097e2f90e66`, non-vacuity witnesses for all 8 known lengths, and adversarial length-15 sharpness witness for $|C_k| \le 2$.
- Verified across all 6 independent Lean 4.35.0 proof checkers, independent exact-integer Python oracle (`max_n = 16`), Hypothesis property tests, and 0-warning Tectonic AMS-LaTeX white paper (`dist/Donahue_2026_barker_hadamard_frontier.pdf`).
