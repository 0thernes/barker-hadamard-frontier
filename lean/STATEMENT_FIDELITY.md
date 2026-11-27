# Statement Fidelity Audit (`barker-hadamard-frontier`)

Line-by-line fidelity correspondence between:
1. Pinned upstream Lean 4 statements in `google-deepmind/formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`;
2. Zero-Mathlib, zero-`Classical.choice` Lean 4.35.0 definitions and theorems in `lean/BarkerFrontier/` and `lean/Challenge.lean`;
3. Classical mathematical literature (Barker 1953; Turyn & Storer 1961; Turyn 1965; Schmidt & Willms 2016; Willms 2021) and `paper/main.tex`.

## 1. Upstream Target 1 — `Arxiv.«2104.00502».barker_conjecture`

- **Upstream file:** `FormalConjectures/Arxiv/2104.00502/BarkerSequence.lean` (commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`)
- **Upstream category:** `@[category research open, AMS 5 11 94]`
- **Verbatim upstream definitions:**
  ```lean
  def aperiodicAutocorrelation (a : List ℤ) (k : ℕ) : ℤ :=
    (List.zipWith (· * ·) a (a.drop k)).sum

  def IsBarkerSequence (a : List ℤ) : Prop :=
    (∀ x ∈ a, x = 1 ∨ x = -1) ∧
      ∀ k : ℕ, 0 < k → k < a.length → |aperiodicAutocorrelation a k| ≤ 1

  theorem barker_conjecture (a : List ℤ) (ha : IsBarkerSequence a) : a.length ≤ 13
  ```
- **Sovereign match & proof of equivalence:**
  - `BarkerFrontier.aperiodicAutocorrelation` is character-for-character identical: `(List.zipWith (· * ·) a (a.drop k)).sum`.
  - `UpstreamBridge.natAbs_le_one_iff_intAbsLeOne` constructively (`[propext, Quot.sound]`) proves `Int.natAbs x ≤ 1 ↔ (-1 ≤ x ∧ x ≤ 1)`, matching Mathlib's `abs_le` (`|x| ≤ 1`) over `ℤ`.
  - `T3c` (`UpstreamBridge.barkerConjecture_iff_upstream`) proves `BarkerConjectureStmt ↔ UpstreamBarkerConjecture` strictly on `[propext, Quot.sound]`.
  - **Honest scope:** `barker_conjecture` is **not** claimed unconditionally proved inside this zero-Mathlib kernel. Odd lengths are unconditionally classified (`T2f`: $n \in \{1,3,5,7,11,13\}$); even lengths $n > 2$ are unconditionally filtered to $n = 4u^2 \ge 36$ ($u \ge 3$) balanced-coset Circulant Hadamard matrices (`T1a`–`T1h`, `T3b`, unconditionally eliminating every length $14 \le n \le 35$); and the full conjecture is reduced by kernel-checked implication (`T3a`, `T3d`) to `H_CirculantHadamard`.

## 2. Upstream Target 2 — `CirculantHadamard.circulant_hadamard_conjecture`

- **Upstream file:** `FormalConjectures/Arxiv/2402.13202/CirculantHadamard.lean` (commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`)
- **Upstream category:** `@[category research solved, AMS 15]` (cites external formalization `[OAI26a]`, Sept. 23, 2026, `github.com/openai/math`, commit `adc7f1241b42e322a6451854ab7e4b4c146bf78a`; **not** imported into this repository).
- **Verbatim upstream statement:**
  ```lean
  theorem circulant_hadamard_conjecture {n : ℕ} (v : Fin n → ℝ)
      (hv : Hadamard.IsHadamard' (Matrix.circulant v)) : n ≤ 4
  ```
- **Sovereign match (`H_CirculantHadamard` in `Spec.lean`):**
  - `circulantEntry a i j := a.getD ((j + a.length - i % a.length) % a.length) 0` matches `Matrix.circulant v i j = v (j - i)` on `Fin n`.
  - `IsIntCirculantHadamard a` asserts `±1` entries and `∑_{r=0}^{n-1} M_{r,i} M_{r,j} = n · δ_{i,j}`, matching `Mᵀ M = n I` over `ℤ ↪ ℝ`.

## 3. Complete 19-Target Fidelity & Non-Vacuity Audit Table

| ID | Lean Declaration (`BarkerFrontier.Palomar.*`) | Paper Ref (`paper/main.tex`) | Non-Vacuity / Sharpness Check | Axioms | Epistemic Tag |
|---|---|---|---|---|---|
| `T1a` | `prove_t1a` (Periodic mod-4 congruence) | Thm 2.1 | `all_known_witnesses_valid` | `P, Q` | `[LEAN-6K]` Unconditional |
| `T1b` | `prove_t1b` ($n \equiv 2 \pmod 4 \Rightarrow n=2$) | Cor 2.2 | `barker2_valid`, `no_barker_of_length_6` | `P, Q` | `[LEAN-6K]` Unconditional |
| `T1c` | `prove_t1c` (Even $n>2 \Rightarrow$ Circ. Hadamard) | Thm 2.3 | `circulant_hadamard_order4_valid` | `P, Q` | `[LEAN-6K]` Unconditional |
| `T1d` | `prove_t1d` ($(\sum a_i)^2 = n$) | Thm 2.4 | `barker4_coset_balance_witness` | `P, Q` | `[LEAN-6K]` Unconditional |
| `T1e` | `prove_t1e` ($n = 4u^2$, even-shift vanishing, $C_k + C_{n-k} = 0$) | Thm 2.5 | `no_barker_of_length_{8,12,20,24}` | `P, Q` | `[LEAN-6K]` Unconditional |
| `T1f` | `prove_t1f` (2-coset balance $S_{\mathrm{even}} S_{\mathrm{odd}} = 0$, $A(a)^2 = n$) | Thm 2.6 | `barker4_coset_balance_witness` | `P, Q` | `[LEAN-6K]` Unconditional |
| `T1g` | `prove_t1g` (General $d$-quotient folding $\sum c_r^2 = n$, $R_s(c) = 0$) | Thm 2.7 | `barker4_quotient_folding_witness` | `P, Q` | `[LEAN-6K]` Unconditional |
| `T1h` | `prove_t1h` (Algebraic impossibility of Circ. Hadamard order $16$) | Thm 2.8 | `no_circulant_hadamard_of_order_16_witness` | `P, Q` | `[LEAN-6K]` Unconditional |
| `T2a` | `prove_t2a` (Exact odd autocorrelations) | Prop 3.1 | `barker{1,3,5,7,11,13}_valid` | `P, Q` | `[LEAN-6K]` Unconditional |
| `T2b` | `prove_t2b` (Turyn–Storer skew-symmetry) | Thm 3.2 | `barker13_valid` | `P, Q` | `[LEAN-6K]` Unconditional |
| `T2c` | `prove_t2c` (Turyn–Storer doubling law) | Thm 3.3 | `barker13_valid` | `P, Q` | `[LEAN-6K]` Unconditional |
| `T2d` | `prove_t2d` (Run lower bound $2 s_e - 3 \le n$) | Lem 3.4 | `barker13_run_endpoints_witness` | `P, Q` | `[LEAN-6K]` Unconditional |
| `T2e` | `prove_t2e` (Run upper bound $n \le s_1 + s_e + 1$) | Lem 3.5 | `barker13_run_endpoints_witness` | `P, Q` | `[LEAN-6K]` Unconditional |
| `T2f` | `prove_t2f` (Odd classification $\{1,3,5,7,11,13\}$) | Thm 3.6 | `not_all_barker_le_12`, `no_barker_of_length_{9,15}`, `relaxing_bound_to_two_admits_length_15` | `P, Q` | `[LEAN-6K]` Unconditional |
| `T3a` | `prove_t3a` (`H_CirculantHadamard → BarkerConjectureStmt`) | Thm 4.1 | `not_all_circulant_hadamard_le_3` | `P, Q` | `[LEAN-6K]` Conditional reduction |
| `T3b` | `prove_t3b` (Unconditional $n>13 \Rightarrow n = 4u^2 \ge 36$ filter) | Thm 4.2 | `no_barker_of_length_{16,28}`, `no_barker_between_14_and_35` | `P, Q` | `[LEAN-6K]` Unconditional |
| `T3c` | `prove_t3c` (`BarkerConjectureStmt ↔ UpstreamBarkerConjecture`) | Thm 4.3 | `upstream_barker{4,13}_valid` | `P, Q` | `[LEAN-6K]` Unconditional |
| `T3d` | `prove_t3d` (`H_CirculantHadamard → UpstreamBarkerConjecture`) | Thm 4.1 | `upstream_barker13_valid` | `P, Q` | `[LEAN-6K]` Conditional reduction |
| `ALL` | `prove_all_barker_theorems` (Combined 18-theorem conjunction) | Sec. 5 (Table 2) | All 7 non-vacuity & 14 adversarial theorems | `P, Q` | `[LEAN-6K]` Combined package |

Axiom legend: `P = propext`, `Q = Quot.sound`. **100% zero `Classical.choice`**, zero `sorryAx`, zero `_native`, zero custom axioms across all 40 audited declarations.
