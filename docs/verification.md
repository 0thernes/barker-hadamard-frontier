<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Verification Methodology (`barker-hadamard-frontier`)

Verification is structured as five independent, falsifiable defense layers:

1. **Layer 1 — Zero-Mathlib Lean 4.35.0 Six-Kernel Replay:**
   - All 16 theorems (`T1a`–`T1f`, `T2a`–`T2f`, `T3a`–`T3d`) and the combined package `ALL` are defined in `lean/Challenge.lean`, proved in `lean/Solution.lean`, isolated in `lean/PalomarChallenge.lean` vs. `lean/PalomarSolution.lean`, and audited across 32 declarations in `lean/VerifyAxioms.lean`.
   - Replayed independently by `lean`, `leanchecker --fresh`, `leanchecker-paranoid --fresh`, `con-leche --verified`, `con-ron --verified`, and `nanoda_bin`, plus a live negative proof rejection test (`1 = 2`) and CI live tamper comparator injection.
   - `scripts/check_readme_axioms.py` machine-enforces exact verbatim parity between `results/lean_axioms.txt` and `README.md`.

2. **Layer 2 — Statement Fidelity, Non-Vacuity & Adversarial Sharpness:**
   - `lean/STATEMENT_FIDELITY.md` audits every definition and theorem line-by-line against `google-deepmind/formal-conjectures` commit `9097e2f90e66`.
   - `T3c` proves biconditional equivalence to the verbatim upstream `List.zipWith` statement constructively (`[propext, Quot.sound]`).
   - `WitnessesAndAdversarial.lean` certifies all 8 Barker lengths, both Circulant Hadamard orders, the $n=4$ coset balance, the $n=13$ run endpoints $(s_1, s_2, e) = (5, 7, 2)$, sharpness of $n \le 13$ and $\mathrm{CH} \le 4$, unconditional non-existence for $n \in \{6,8,9,10,12,14,15,20,24\}$, and threshold sharpness ($n = 15$ with $\max |C_k| = 2$).

3. **Layer 3 — Four-Language Differential & Mutation Testing:**
   - Safe stdlib Rust (`#![forbid(unsafe_code)]`), strict ISO C11 (`-Werror -Wpedantic -Wconversion -Wshadow` + 100k fuzzing + ASan/UBSan), exact Python (`src/barker_frontier/core.py`), and naive oracle (`reference/naive_oracle.py`) cross-verify bit-for-bit on exhaustive $n \le 24$ Barker and $n \le 20$ Circulant Hadamard spaces.
   - `tests/test_all.py` runs Hypothesis property testing (200 randomized inputs), metamorphic invariance tests (negation, alternating flip, reversal), and 6 surgical mutation killers (asserting every deliberate semantic bug is caught).

4. **Layer 4 — Manuscript, Citation & Accessibility Verification:**
   - `scripts/check_citations.py --live` verifies 100% bijective `\cite{}` coverage, exact Crossref/arXiv title & author resolution, and 0 retractions across all 9 bibliography entries.
   - Tectonic compilation verifies `0` Overfull/Underfull/Undefined/Error diagnostics in `paper/build/main.log`, plus clean-room compilation of `dist/arxiv_submission.tar.gz`.
   - `tests/test_all.py` verifies WCAG 2.2 AA landmarks/ARIA and strict CSP (`no unsafe-inline`) on `docs/site/index.html`.

5. **Layer 5 — Cryptographic Provenance & Build Standard v1.2.0 Audit:**
   - `data/MANIFEST.sha256` is anchored by DigiCert RFC 3161 (`data/MANIFEST.sha256.tsr`) and 3-calendar Bitcoin OpenTimestamps (`data/MANIFEST.sha256.ots`), verified with a 1-byte negative tamper test (`scripts/stamp_timestamps.py --verify --negative-test`).
   - `MANIFEST.sha256` and `CHECKSUMS.sha256` pin every frozen Lean source, dataset, timestamp proof, vector PDF figure, manuscript PDF, and arXiv tarball.
   - Both `scripts/Audit-Repo.ps1` and `scripts/audit-repo.sh` audit all 90 Build Standard v1.2.0 items.
