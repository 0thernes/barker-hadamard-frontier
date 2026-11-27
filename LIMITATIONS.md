# Limitations & Scope Boundaries (`barker-hadamard-frontier`)

1. **Even-Length Case Depends on `H_CirculantHadamard`:**
   This zero-Mathlib kernel unconditionally eliminates all odd lengths $n \notin \{1,3,5,7,11,13\}$ and all even lengths $n \equiv 2 \pmod 4$ ($n \ge 6$), and proves that any counterexample of length $n > 13$ must satisfy $4 \mid n$, $n = (\sum a_i)^2 = 4u^2 \ge 16$, and generate an integer Circulant Hadamard matrix. Proving $n \le 13$ unconditionally for even lengths requires proving `H_CirculantHadamard` (Ryser's Circulant Hadamard Conjecture), which is deliberately isolated as an explicit hypothesis rather than imported from an external library.

2. **Zero-Mathlib Real-Matrix Embedding Boundary:**
   In `google-deepmind/formal-conjectures` commit `9097e2f90e66`:
   - `Arxiv.«2104.00502».barker_conjecture` is stated over `List ℤ` with `|C_k(a)| ≤ 1`; our `UpstreamBridge.UpstreamBarkerConjecture` matches it verbatim via `-1 ≤ C_k(a) ∧ C_k(a) ≤ 1` (identical to Mathlib `abs_le` on `ℤ`).
   - `CirculantHadamard.circulant_hadamard_conjecture` is stated over `Fin n → ℝ` with `Hadamard.IsHadamard' (Matrix.circulant v)`; our `H_CirculantHadamard` states the exact integer `±1` counterpart over `List Int`, matching `Matrix.circulant v i j = v (j - i)` under the canonical ring injection `ℤ ↪ ℝ`, without incurring a multi-gigabyte Mathlib dependency.

3. **Classical Choice in `T2d`–`T3d`:**
   While Pillar 1 (`T1a`–`T1d`) and Pillar 2 symmetry laws (`T2a`–`T2c`) and all finite witnesses (`NonVacuity.all_known_witnesses_valid`) depend strictly on `[propext, Quot.sound]`, `T2d`–`T3d` depend on the standard three Lean axioms `[propext, Classical.choice, Quot.sound]` (due to `omega` and `by_cases` on general propositions).

4. **Platform-Specific Sandbox Note for `lake comparator`:**
   All six independent proof checkers (`lean`, `leanchecker --fresh`, `leanchecker-paranoid`, `con-leche --verified`, `con-ron --verified`, `nanoda_bin`) and `lake check --paranoid` execute natively on both Windows and Linux. `lake comparator` invokes Linux `bubblewrap` (`bwrap`), so full sandboxed Palomar Comparator enforcement executes on Ubuntu CI (`.github/workflows/ci.yml`), while `lake build PalomarChallenge` + `lake env leanexport` execute locally on all platforms.

5. **Status of Peer Review:**
   This manuscript and formalization are **not peer reviewed**.
