# Statement Fidelity Audit (`barker-hadamard-frontier`)

This document records the line-by-line fidelity correspondence between:
1. The pinned upstream Lean 4 statements in `google-deepmind/formal-conjectures` at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`;
2. The zero-Mathlib Lean 4.35.0 definitions and theorems in `lean/BarkerFrontier/` and `lean/Challenge.lean`; and
3. The informal theorem statements in `paper/main.tex`.

## 1. Upstream Target 1 — `Arxiv.«2104.00502».barker_conjecture`

- **Upstream file:** `FormalConjectures/Arxiv/2104.00502/BarkerSequence.lean`
- **Pinned commit:** `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
- **Upstream category:** `@[category research open, AMS 5 11 94]`
- **Verbatim upstream definitions and theorem:**
  ```lean
  def aperiodicAutocorrelation (a : List ℤ) (k : ℕ) : ℤ :=
    (List.zipWith (· * ·) a (a.drop k)).sum

  def IsBarkerSequence (a : List ℤ) : Prop :=
    (∀ x ∈ a, x = 1 ∨ x = -1) ∧
      ∀ k : ℕ, 0 < k → k < a.length → |aperiodicAutocorrelation a k| ≤ 1

  theorem barker_conjecture (a : List ℤ) (ha : IsBarkerSequence a) : a.length ≤ 13
  ```
- **Sovereign zero-Mathlib match (`lean/BarkerFrontier/Spec.lean` & `FormalConjecturesBridge.lean`):**
  - `BarkerFrontier.aperiodicAutocorrelation` is character-for-character identical: `(List.zipWith (· * ·) a (a.drop k)).sum`.
  - `BarkerFrontier.IsBarkerSequence` uses `Int.natAbs (aperiodicAutocorrelation a k) ≤ 1`, and `UpstreamBridge.isBarkerSequence_iff_upstream` proves the kernel-checked biconditional equivalence with `UpstreamIsBarkerSequence` (`-1 ≤ C_k ∧ C_k ≤ 1`, which is identically equivalent to Mathlib's `|x| ≤ 1` over `ℤ` via `abs_le`).
  - `UpstreamBridge.barkerConjecture_iff_upstream` (`T3c`) proves `BarkerConjectureStmt ↔ UpstreamBarkerConjecture`.
  - **Honest status:** `barker_conjecture` is **not** claimed unconditionally proved in this repository. Instead:
    - `T2f` (`odd_barker_classification`) unconditionally proves `a.length ∈ {1, 3, 5, 7, 11, 13}` and `a.length ≤ 13` for **all odd-length** Barker sequences.
    - `T1b`, `T1c`, `T1d`, `T3b` unconditionally prove that any counterexample (`a.length > 13`) must have `4 ∣ n`, `n ≥ 16`, `n = (∑ a_i)^2 = 4 u^2`, and generate an integer Circulant Hadamard matrix.
    - `T3a` / `T3d` prove the exact kernel-checked reduction `H_CirculantHadamard → UpstreamBarkerConjecture`.

## 2. Upstream Target 2 — `CirculantHadamard.circulant_hadamard_conjecture`

- **Upstream file:** `FormalConjectures/Arxiv/2402.13202/CirculantHadamard.lean`
- **Pinned commit:** `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
- **Upstream category:** `@[category research solved, AMS 15]` (upstream file cites an external Lean 4 formalization `[OAI26a]`, Sept. 23, 2026, `github.com/openai/math`, commit `adc7f1241b42e322a6451854ab7e4b4c146bf78a`, which is **not** imported into this repository).
- **Verbatim upstream statement:**
  ```lean
  theorem circulant_hadamard_conjecture {n : ℕ} (v : Fin n → ℝ)
      (hv : Hadamard.IsHadamard' (Matrix.circulant v)) : n ≤ 4
  ```
- **Sovereign zero-Mathlib counterpart (`H_CirculantHadamard` in `Spec.lean`):**
  - `circulantEntry a i j := a.getD ((j + a.length - i % a.length) % a.length) 0`, matching Mathlib's `Matrix.circulant v i j = v (j - i)` on `Fin n`.
  - `IsIntCirculantHadamard a` asserts `a` has `±1` entries and `∑_{r=0}^{n-1} M_{r,i} M_{r,j} = n · δ_{i,j}`, matching `Mᵀ M = n I` (`Hadamard.IsHadamard'`) over `ℤ ↪ ℝ`.
  - Since every entry of `a` is an integer in `{1, -1}`, embedding `Int.cast : ℤ → ℝ` maps every `IsIntCirculantHadamard a` witness faithfully to a `Hadamard.IsHadamard' (Matrix.circulant v)` matrix of order `a.length`.

## 3. Theorem-by-Theorem Audit Matrix

| ID | Lean Declaration (`PalomarSolution`) | Paper Theorem | Status in Kernel |
|---|---|---|---|
| `T1a` | `BarkerFrontier.Palomar.prove_t1a` | Theorem 2.1 (Periodic Mod-4 Law) | Unconditionally proved |
| `T1b` | `BarkerFrontier.Palomar.prove_t1b` | Corollary 2.2 ($n \equiv 2 \pmod 4$) | Unconditionally proved |
| `T1c` | `BarkerFrontier.Palomar.prove_t1c` | Theorem 2.3 (Even Barker $\Rightarrow$ Circulant Hadamard) | Unconditionally proved |
| `T1d` | `BarkerFrontier.Palomar.prove_t1d` | Theorem 2.4 (Perfect Square Law $n = (\sum a_i)^2$) | Unconditionally proved |
| `T2a` | `BarkerFrontier.Palomar.prove_t2a` | Proposition 3.1 (Exact Odd Autocorrelations) | Unconditionally proved |
| `T2b` | `BarkerFrontier.Palomar.prove_t2b` | Theorem 3.2 (Turyn–Storer Skew-Symmetry) | Unconditionally proved |
| `T2c` | `BarkerFrontier.Palomar.prove_t2c` | Theorem 3.3 (Turyn–Storer Doubling Law) | Unconditionally proved |
| `T2d` | `BarkerFrontier.Palomar.prove_t2d` | Lemma 3.4 (Run Lower Bound $2 s_e - 3 \le n$) | Unconditionally proved |
| `T2e` | `BarkerFrontier.Palomar.prove_t2e` | Lemma 3.5 (Run Upper Bound $n \le s_1 + s_e + 1$) | Unconditionally proved |
| `T2f` | `BarkerFrontier.Palomar.prove_t2f` | Theorem 3.6 (Odd-Length Barker Classification) | Unconditionally proved |
| `T3a` | `BarkerFrontier.Palomar.prove_t3a` | Theorem 4.1 (Reduction to Circulant Hadamard) | Unconditionally proved implication |
| `T3b` | `BarkerFrontier.Palomar.prove_t3b` | Theorem 4.2 (Unconditional $n > 13$ Filter) | Unconditionally proved |
| `T3c` | `BarkerFrontier.Palomar.prove_t3c` | Proposition 4.3 (Upstream Statement Equivalence) | Unconditionally proved |
| `T3d` | `BarkerFrontier.Palomar.prove_t3d` | Corollary 4.4 (Bridged Upstream Reduction) | Unconditionally proved implication |
| `ALL` | `BarkerFrontier.Palomar.prove_all_barker_theorems` | Combined 14-Theorem Package | Unconditionally proved |
