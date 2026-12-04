# Statement Fidelity Audit (`barker-hadamard-frontier`)

Line-by-line fidelity correspondence between:
1. Pinned upstream Lean 4 statements in `google-deepmind/formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`;
2. Local zero-Mathlib, zero-`Classical.choice` Lean 4.35.0 replicas and theorems in `lean/PalomarChallenge.lean`, `lean/BarkerFrontier/FormalConjecturesBridge.lean`, `lean/BarkerFrontier/Spec.lean`, and `lean/Challenge.lean`;
3. Classical mathematical literature (Barker 1953; Turyn & Storer 1961; Turyn 1965; Schmidt & Willms 2016; Willms 2021) and `paper/main.tex`.

> **Comparator Trust Boundary (Read First):** Because this repository has zero Mathlib dependency and does not import `google-deepmind/formal-conjectures` directly, `PalomarChallenge.lean` defines a **local zero-Mathlib replica** (`BarkerFrontier.UpstreamBridge.UpstreamBarkerConjecture`, `UpstreamIsBarkerSequence`, `upstreamAperiodicAutocorrelation`, `IntAbsLeOne`). Palomar Comparator checks `T3c` (`BarkerConjectureStmt ↔ UpstreamBarkerConjecture`) and `T3d` (`H_CirculantHadamard → UpstreamBarkerConjecture`) strictly against this **local replica** — Comparator does **not** check equivalence against the upstream repository file itself. Sections 1 and 2 below provide an inspectable, verbatim side-by-side comparison against the pinned upstream commit (`9097e2f90e66d2f6244209cb1c07f7120d17ec53`) to support the external correspondence claim.

## 1. Side-by-Side Comparison — `Arxiv.«2104.00502».barker_conjecture` vs. Local Replica (`T3c`, `T3d`)

- **Pinned upstream file:** [`FormalConjectures/Arxiv/2104.00502/BarkerSequence.lean`](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Arxiv/2104.00502/BarkerSequence.lean)
- **Pinned upstream commit:** `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
- **Pinned upstream file SHA-256 (2,780 bytes):** `b461185d220969981b3d9c4f1c7aca2f999976ba2590d28e24ddaff7e1728cbc`
- **Upstream category:** `@[category research open, AMS 5 11 94]`
- **Local replica files:** `lean/PalomarChallenge.lean` (lines 100–120) and `lean/BarkerFrontier/FormalConjecturesBridge.lean` (lines 30–108)

### Verbatim Upstream Source (lines 37–51 of `BarkerSequence.lean`)

```lean
namespace Arxiv.«2104.00502»

/-- The aperiodic autocorrelation $C_k(a)=\sum_i a_i a_{i+k}$. -/
def aperiodicAutocorrelation (a : List ℤ) (k : ℕ) : ℤ :=
  (List.zipWith (· * ·) a (a.drop k)).sum

/--
A Barker sequence has $\pm 1$ entries and nontrivial autocorrelations of magnitude at most one.
-/
def IsBarkerSequence (a : List ℤ) : Prop :=
  (∀ x ∈ a, x = 1 ∨ x = -1) ∧
    ∀ k : ℕ, 0 < k → k < a.length → |aperiodicAutocorrelation a k| ≤ 1

/-- Every Barker sequence has length at most $13$. -/
@[category research open, AMS 5 11 94]
theorem barker_conjecture (a : List ℤ) (ha : IsBarkerSequence a) : a.length ≤ 13 := by
  sorry
```

### Verbatim Local Zero-Mathlib Replica (`lean/PalomarChallenge.lean`, lines 100–120)

```lean
namespace BarkerFrontier.UpstreamBridge

abbrev upstreamAperiodicAutocorrelation (a : List Int) (k : Nat) : Int :=
  (List.zipWith (· * ·) a (a.drop k)).sum

def IntAbsLeOne (x : Int) : Prop :=
  -1 ≤ x ∧ x ≤ 1

def UpstreamIsBarkerSequence (a : List Int) : Prop :=
  (∀ x ∈ a, x = 1 ∨ x = -1) ∧
    ∀ k : Nat, 0 < k → k < a.length → IntAbsLeOne (upstreamAperiodicAutocorrelation a k)

def UpstreamBarkerConjecture : Prop :=
  ∀ a : List Int, UpstreamIsBarkerSequence a → a.length ≤ 13

end BarkerFrontier.UpstreamBridge
```

### Token-by-Token Correspondence Table (External Inspection)

| Component | Upstream (`9097e2f90e66`, `BarkerSequence.lean`) | Local Replica (`PalomarChallenge.lean` / `FormalConjecturesBridge.lean`) | Exact Difference & Mathematical Equivalence |
|---|---|---|---|
| Carrier types | `List ℤ`, `ℕ`, `ℤ` (Mathlib notation) | `List Int`, `Nat`, `Int` (Lean 4 core) | Definitional notation aliases (`ℤ = Int`, `ℕ = Nat`). |
| Autocorrelation body | `(List.zipWith (· * ·) a (a.drop k)).sum` | `(List.zipWith (· * ·) a (a.drop k)).sum` | Character-for-character identical expression. |
| Entry predicate | `∀ x ∈ a, x = 1 ∨ x = -1` | `∀ x ∈ a, x = 1 ∨ x = -1` | Character-for-character identical. |
| Sidelobe bound | `\|aperiodicAutocorrelation a k\| ≤ 1` (Mathlib `abs` on `ℤ`) | `IntAbsLeOne (upstreamAperiodicAutocorrelation a k)` where `IntAbsLeOne x := -1 ≤ x ∧ x ≤ 1` | Avoids Mathlib's `abs` import; matches Mathlib's `abs_le` (`\|x\| ≤ 1 ↔ -1 ≤ x ∧ x ≤ 1`) over `ℤ`. Internally, `natAbs_le_one_iff_intAbsLeOne` proves `Int.natAbs x ≤ 1 ↔ IntAbsLeOne x` constructively (`[propext, Quot.sound]`). |
| Conjecture statement | `theorem barker_conjecture (a : List ℤ) (ha : IsBarkerSequence a) : a.length ≤ 13` | `def UpstreamBarkerConjecture : Prop := ∀ a : List Int, UpstreamIsBarkerSequence a → a.length ≤ 13` | Same universal implication packaged as a `Prop` so `T3c` (`BarkerConjectureStmt ↔ UpstreamBarkerConjecture`) and `T3d` (`H_CirculantHadamard → UpstreamBarkerConjecture`) can quantify over it directly. |
| Unit tests | `isBarkerSequence_length_thirteen`, `isBarkerSequence_length_four`, `not_isBarkerSequence_constant_four` | `upstream_barker13_valid`, `upstream_barker4_valid`, `not_barker_constant_four` (`WitnessesAndAdversarial.lean`) | All three upstream test cases are also proved for the local replica. |

- **What Comparator verifies vs. what is external:**
  - **Checked by Comparator (`T3c`, `T3d`):** `BarkerConjectureStmt ↔ UpstreamBarkerConjecture` (`T3c`) and `H_CirculantHadamard → UpstreamBarkerConjecture` (`T3d`), where `UpstreamBarkerConjecture` is the **local replica** defined inside `PalomarChallenge.lean`.
  - **External correspondence (human-inspectable above):** That `UpstreamBarkerConjecture` faithfully transcribes `Arxiv.«2104.00502».barker_conjecture` at `google-deepmind/formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` without importing Mathlib or `FormalConjecturesUtil`.
  - **Honest scope:** `barker_conjecture` is **not** claimed unconditionally proved inside this zero-Mathlib kernel. Odd lengths are unconditionally classified (`T2f`: $n \in \{1,3,5,7,11,13\}$); even lengths $n > 2$ are unconditionally filtered to $n = 4u^2 \ge 36$ ($u \ge 3$) balanced-coset Circulant Hadamard matrices (`T1a`–`T1h`, `T3b`, unconditionally eliminating every length $14 \le n \le 35$); and the conjecture replica is reduced by kernel-checked implication (`T3a`, `T3d`) to `H_CirculantHadamard`.

## 2. Side-by-Side Comparison — `CirculantHadamard.circulant_hadamard_conjecture` vs. `H_CirculantHadamard`

- **Pinned upstream file:** [`FormalConjectures/Arxiv/2402.13202/CirculantHadamard.lean`](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Arxiv/2402.13202/CirculantHadamard.lean)
- **Pinned upstream commit:** `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
- **Pinned upstream file SHA-256 (2,689 bytes):** `860fec3103fafd24d8174282eb5615c73ed92a4a8935481ffed6e8c294f39dec`
- **Upstream category:** `@[category research solved, AMS 15]` (cites external formalization `[OAI26a]`, Sept. 23, 2026, `github.com/openai/math`, commit `adc7f1241b42e322a6451854ab7e4b4c146bf78a`; **not** imported into this repository).

### Verbatim Upstream Statement (lines 61–63 of `CirculantHadamard.lean`)

```lean
theorem circulant_hadamard_conjecture {n : ℕ} (v : Fin n → ℝ)
    (hv : Hadamard.IsHadamard' (Matrix.circulant v)) : n ≤ 4 := by
  sorry
```

### Verbatim Local Integer Hypothesis (`lean/PalomarChallenge.lean`, lines 51–65)

```lean
def circulantEntry (a : List Int) (i j : Nat) : Int :=
  a.getD ((j + a.length - i % a.length) % a.length) 0

def IsIntCirculantHadamard (a : List Int) : Prop :=
  IsPmOneList a ∧
    ∀ i j : Nat, i < a.length → j < a.length →
      sumRange (fun r => circulantEntry a r i * circulantEntry a r j) 0 a.length =
        if i = j then (a.length : Int) else 0

def H_CirculantHadamard : Prop :=
  ∀ a : List Int, IsIntCirculantHadamard a → a.length ≤ 4
```

- **External correspondence note (outside Comparator):**
  - `circulantEntry a i j` computes `a[(j - i) mod n]`, matching Mathlib's `Matrix.circulant v i j = v (j - i)` on `Fin n`.
  - `IsIntCirculantHadamard a` states the `±1` entry and `Mᵀ M = n I` orthogonality conditions over `List Int` (matching `Hadamard.IsHadamard'` over `Fin n → ℝ` via the canonical ring embedding `ℤ ↪ ℝ`, since any `±1`-valued real matrix has integer entries). This embedding is external to Comparator because `ℝ` and Mathlib's `Matrix.circulant` are not imported.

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
| `T3c` | `prove_t3c` (`BarkerConjectureStmt ↔ UpstreamBarkerConjecture`, local replica bridge; external upstream correspondence inspected in Sec. 1) | Thm 4.3 | `upstream_barker{4,13}_valid` | `P, Q` | `[LEAN-6K]` Unconditional (local replica) |
| `T3d` | `prove_t3d` (`H_CirculantHadamard → UpstreamBarkerConjecture`, conditional reduction to local replica) | Thm 4.1 | `upstream_barker13_valid` | `P, Q` | `[LEAN-6K]` Conditional reduction (local replica) |
| `ALL` | `prove_all_barker_theorems` (Combined 18-theorem conjunction) | Sec. 5 (Table 2) | All 7 non-vacuity & 14 adversarial theorems | `P, Q` | `[LEAN-6K]` Combined package |

Axiom legend: `P = propext`, `Q = Quot.sound`. **100% zero `Classical.choice`**, zero `sorryAx`, zero `_native`, zero custom axioms across all 40 audited declarations.
