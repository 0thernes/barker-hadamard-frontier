<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Roadmap (`barker-hadamard-frontier`)

## Completed (`v1.0.0`)
- Zero-Mathlib, **100% zero-`Classical.choice`** Lean 4.35.0 formalization of 18 headline theorems (`T1a`–`T1h`, `T2a`–`T2f`, `T3a`–`T3d`) and 19 Palomar Comparator targets (`40/40` audited declarations strictly on `[propext, Quot.sound]`) replayed across 6 independent proof checkers.
- General $d$-quotient folding (`T1g`) and pure elementary algebraic impossibility of order-16 integer Circulant Hadamard matrices (`T1h`), strengthening the unconditional Barker length filter `T3b` to **$n = 4u^2 \ge 36$ ($u \ge 3$, unconditionally refuting every length $14 \le n \le 35$)**.
- Four-language differential verification (Lean 4, safe stdlib Rust `n <= 24`, strict ISO C11 + NULL/bounds hardening + 100k fuzz, exact Python + Hypothesis + 6 surgical mutation killers + strict `repo.yaml` schema verification).
- Elite AMS-LaTeX white paper (`0` Tectonic warnings, visual page-by-page audit, clickable DOIs/arXiv IDs, 4 Okabe-Ito vector figures, clean-room arXiv tarball), WCAG 2.2 AA strict-CSP interactive Proof Blueprint, and DigiCert RFC 3161 + 3-calendar Bitcoin OTS provenance.

## Planned Near-Term (`v1.1.0`)
- Formalize Turyn's prime-power self-conjugacy obstruction (`Turyn 1965`, `Leung–Schmidt 2012`) as a zero-Mathlib, zero-`Classical.choice` Pillar 1 extension ruling out $n = 36, 64, 100, 144, \dots$ directly inside Lean 4.35.0 (lifting the unconditional filter beyond $n \ge 36$).
- Upgrade `data/MANIFEST.sha256.ots` with confirmed Bitcoin block-header attestation once calendar aggregation settles (`ots upgrade`).

## Long-Term Frontier
- Optional Mathlib-bridged companion module certifying the canonical ring injection `ℤ ↪ ℝ` between `H_CirculantHadamard` and `CirculantHadamard.circulant_hadamard_conjecture` in `google-deepmind/formal-conjectures`.
