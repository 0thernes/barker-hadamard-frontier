<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Limitations & Scope Boundaries (`barker-hadamard-frontier`)

## 1. Technical & Mathematical Limitations

1. **Even-Length Case ($n = 4u^2 \ge 36$) Depends on `H_CirculantHadamard`:**
   This zero-Mathlib, zero-`Classical.choice` kernel unconditionally eliminates all odd lengths $n \notin \{1,3,5,7,11,13\}$, all even lengths $n \equiv 2 \pmod 4$ ($n \ge 6$), and order-16 integer Circulant Hadamard matrices (`T1h`), proving unconditionally that any Barker sequence of length $n > 13$ must satisfy $4 \mid n$, $n = 4u^2 \ge 36$ ($u \ge 3$, unconditionally eliminating every $14 \le n \le 35$), $C_{2j}(a) = 0$, $S_{\mathrm{even}}(a) S_{\mathrm{odd}}(a) = 0$, and generate an integer Circulant Hadamard matrix (`T1a`–`T1h`, `T3b`). Proving $n \le 13$ unconditionally for all even lengths $n = 4u^2 \ge 36$ requires proving `H_CirculantHadamard` (Ryser's Circulant Hadamard Conjecture), which is deliberately isolated as an explicit hypothesis rather than imported from an external library.

2. **Zero-Mathlib Real-Matrix Embedding Boundary:**
   In `google-deepmind/formal-conjectures` commit `9097e2f90e66`:
   - `Arxiv.«2104.00502».barker_conjecture` is stated over `List ℤ` with `|C_k(a)| ≤ 1`; our `UpstreamBridge.UpstreamBarkerConjecture` matches it verbatim via `-1 ≤ C_k(a) ∧ C_k(a) ≤ 1` (identical to Mathlib `abs_le` on `ℤ`), constructively proved equivalent in `T3c` on strictly `[propext, Quot.sound]`.
   - `CirculantHadamard.circulant_hadamard_conjecture` is stated over `Fin n → ℝ` with `Hadamard.IsHadamard' (Matrix.circulant v)`; our `H_CirculantHadamard` states the exact integer `±1` counterpart over `List Int`, matching `Matrix.circulant v i j = v (j - i)` under the canonical ring injection `ℤ ↪ ℝ`, without incurring a multi-gigabyte Mathlib dependency.

3. **Exhaustive Computational Horizon vs. Formal Proofs:**
   Four-language exhaustive brute-force scanning covers $n \le 24$ (Barker) and $n \le 20$ (Circulant Hadamard), whereas our unconditional formal kernel theorems cover all odd $n \in \N$ (`T2f`) and every length $14 \le n \le 35$ (`T3b`). Computational checks complement but never substitute for kernel-checked proofs.

4. **Platform-Specific Sandbox Note for `lake comparator` and ASan/UBSan:**
   All six independent Lean 4.35.0 proof checkers execute natively on both Windows and Linux (with `comparator.json`, `VerifyAxioms.lean`, and `scripts/check_readme_axioms.py` enforcing strictly `["propext", "Quot.sound"]` on all 40 declarations, while `nanoda_bin` validates the full `leanexport` environment including Lean's `Init.Classical` prelude). `lake comparator --paranoid` requires Linux `bubblewrap` (`bwrap`), and GCC ASan/UBSan runs on Ubuntu CI (`.github/workflows/ci.yml`), while Windows runs all 6 Lean kernels, Rust Clippy/tests/exhaustive `n <= 24`, strict GCC `-Werror -Wconversion -Wshadow` + 100k fuzzing, and the full Python/Tectonic suite natively.

5. **Pending Bitcoin OpenTimestamps Block Anchoring & Peer Review Status:**
   `data/MANIFEST.sha256.ots` currently holds pending calendar attestations across three independent Bitcoin OpenTimestamps calendars (upgradeable to full Bitcoin block-header verification via `ots upgrade` once anchored on-chain), paired with a live Granted DigiCert RFC 3161 TSA token (`data/MANIFEST.sha256.tsr`). This manuscript and formalization are **not peer reviewed**.

## 2. Literal Versus Metaphor

Every technical word used in the manuscript, documentation, and interactive blueprint is strictly mathematical rather than metaphorical or physical:
- **"Frontier"** denotes the formal boundary between unconditionally proved theorems (`T1a`–`T1h`, `T2a`–`T2f`, `T3b`, `T3c`) and the explicit conditional hypothesis `H_CirculantHadamard`.
- **"Barrier" (`n <= 13`, `n >= 36`)** and **"corridor" (`|C_k| <= 1`)** refer strictly to finite integer inequalities on binary sequences `a ∈ {+1, -1}^n`.
- **"Six-kernel"** refers literally to executing six distinct Lean proof-checker binaries (`lean`, `leanchecker`, `leanchecker-paranoid`, `con-leche`, `con-ron`, `nanoda_bin`) against the exported environment.
