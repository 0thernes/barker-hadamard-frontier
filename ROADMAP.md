<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Roadmap (`barker-hadamard-frontier`)

## Completed (`v1.0.0`)
- Zero-Mathlib Lean 4.35.0 formalization of 16 headline theorems (`T1a`–`T1f`, `T2a`–`T2f`, `T3a`–`T3d`) and 17 Palomar Comparator targets replayed across 6 independent proof checkers.
- Constructive elimination of `Classical.choice` from `T1a`–`T1f`, `T2a`–`T2c`, `T3c`, and all 5 `NonVacuity` witnesses (22/32 audited declarations).
- Four-language differential verification (Lean 4, safe stdlib Rust `n <= 24`, strict ISO C11 + 100k fuzz, exact Python + Hypothesis + 6 surgical mutation killers).
- Elite AMS-LaTeX white paper (`0` Tectonic warnings, 4 Okabe-Ito vector figures, clean-room arXiv tarball), WCAG 2.2 AA strict-CSP interactive Proof Blueprint, and DigiCert RFC 3161 + 3-calendar Bitcoin OTS provenance.

## Planned Near-Term (`v1.1.0`)
- Eliminate `Classical.choice` from the remaining 10 declarations (`T2d`–`T3b`, `T3d`, `ALL`, and 3 adversarial lemmas) via constructive decidability proofs for run-endpoint existence.
- Formalize Turyn's prime-power self-conjugacy condition (`Turyn 1965`, `Leung–Schmidt 2012`) as a zero-Mathlib Pillar 1 extension (`T1g`, `T1h`) ruling out $n = 16, 36, 64, 100, 144, \dots$ directly inside Lean 4.35.0.
- Upgrade Bitcoin OpenTimestamps `.ots` proof with confirmed Bitcoin block-header attestation once calendar aggregation settles (`ots upgrade`).

## Long-Term Frontier
- Optional Mathlib-bridged companion module certifying the canonical ring injection `ℤ ↪ ℝ` between `H_CirculantHadamard` and `CirculantHadamard.circulant_hadamard_conjecture` in `google-deepmind/formal-conjectures`.
