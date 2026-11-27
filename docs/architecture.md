<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Architecture (`barker-hadamard-frontier`)

## 1. Zero-Mathlib, Zero-`Classical.choice` Lean 4.35.0 Module DAG

```
lean/BarkerFrontier/Spec.lean               (Aperiodic C_k, Periodic R_u, IsBarkerSequence, IsIntCirculantHadamard, altSum, even/odd cosets)
  ├── PeriodicEven.lean                     (T1a–T1h: mod-4 law, n≡2 mod 4, CH bridge, (Σ a_i)^2 = n, n=4u^2 & C_{2j}=0, 2-coset balance, d-quotient folding, algebraic order-16 exclusion)
  ├── OddSymmetry.lean                      (T2a–T2c: exact odd C_u, Turyn–Storer skew-symmetry & doubling, normalization symmetries)
  │     └── OddClassification.lean          (T2d–T2f: computable runEnd scanner, involution half-count + 3-spacing, telescoping potential, odd n ∈ {1,3,5,7,11,13} — 0 Classical.choice)
  ├── FormalConjecturesBridge.lean          (T3c: verbatim upstream List.zipWith bridge to formal-conjectures @ 9097e2f90e66, 0 Classical.choice)
  ├── Reduction.lean                        (T3a, T3b, T3d: H_CirculantHadamard → UpstreamBarkerConjecture & unconditional n>13 ⇒ n=4u^2≥36 filter)
  └── WitnessesAndAdversarial.lean          (NonVacuity: 9 Barker incl. n=0 + 2 CH + n=4 coset/T1g + n=13 runs; AdversarialTests: n≤12, CH≤3, 14≤n≤35, order-16 CH, n=15 bound-2)
        └── Challenge.lean / Solution.lean
              └── PalomarChallenge.lean (excluded sorry stubs) ↔ PalomarSolution.lean (19 targets) + VerifyAxioms.lean (40 audited decls, 100% [propext, Quot.sound])
```

## 2. Six-Kernel Trusted Computing Base (TCB)
To eliminate single-checker soundness risk, `PalomarSolution` is replayed independently by:
1. `lean` (primary kernel during `lake build`),
2. `leanchecker --fresh PalomarSolution`,
3. `leanchecker-paranoid --fresh PalomarSolution`,
4. `con-leche --verified` (on `leanexport` output),
5. `con-ron --verified` (on `leanexport` output),
6. `nanoda_bin` (Rust independent kernel validating the full `leanexport` environment, including Lean's `Init` prelude, while `comparator.json` and `VerifyAxioms.lean` enforce strictly `["propext", "Quot.sound"]` on all 40 project declarations).

## 3. Four-Language Differential Verifiers
- **Lean 4.35.0 (`lean/`):** Constructive (`[propext, Quot.sound]`, zero `Classical.choice`) proofs of all 18 universal theorems (`T1a`–`T1h`, `T2a`–`T2f`, `T3a`–`T3d`) plus decidable finite witnesses.
- **Safe stdlib Rust (`rust/src/lib.rs`, `#![forbid(unsafe_code)]`, zero external crates):** Exhaustive bit-packed + naive cross-checks over all $2^{24}$ binary sequences ($n \le 24$) for Barker validity and $2^{20}$ sequences ($n \le 20$) for Circulant Hadamard validity, `T1g` quotient folding, `n = 0` alignment, and strict CLI argument bounds.
- **Strict ISO C11 (`c/barker_verify.c`):** Independent C11 implementation compiled with `-std=c11 -Wall -Wextra -Werror -Wpedantic -Wconversion -Wshadow`, NULL-pointer & CLI stack-bounds safety, `T1g` quotient folding, `test_barker`, `fuzz_barker` (100k iterations + optional `libFuzzer`), and Linux CI ASan+UBSan.
- **Exact Python (`src/barker_frontier/core.py`) + Independent Naive Oracle (`reference/naive_oracle.py`):** Exact arbitrary-precision integer arithmetic, `bool` guards, `T1g` quotient folding, Hypothesis property tests, metamorphic invariance tests, strict `repo.yaml` JSON-Schema validation, and 6 surgical mutation killers.

## 4. Visual, Manuscript, and Provenance Layer
- `scripts/generate_data.py` → `data/*.json` + `data/MANIFEST.sha256`
- `scripts/stamp_timestamps.py` → `data/MANIFEST.sha256.tsr` (DigiCert RFC 3161) + `data/MANIFEST.sha256.ots` (3-calendar Bitcoin OTS)
- `scripts/generate_figures.py` → 4 Okabe-Ito vector PDFs/PNGs + `docs/media/social-preview.svg`
- `paper/main.tex` + `paper/references.bib` → `dist/Donahue_2026_barker_hadamard_frontier.pdf` + `dist/arxiv_submission.tar.gz`
- `scripts/build_blueprint.py` → WCAG 2.2 AA strict-CSP interactive observatory in `docs/site/`
