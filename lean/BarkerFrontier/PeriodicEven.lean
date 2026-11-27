module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import BarkerFrontier.Spec

/-!
# Pillar 1: Periodic Autocorrelation Congruence & Even-Length Circulant Hadamard Reduction

Proves in pure zero-Mathlib Lean 4.35.0:
- `T1a` (`periodic_autocorr_mod_four`): For every `±1` list `a` of length `n` and `0 < u < n`,
  `C(a, u) + C(a, n - u) ≡ n (mod 4)`.
- `T1b` (`even_mod_four_eq_two_impossible`): No Barker sequence has length `n ≡ 2 (mod 4)` with `n ≥ 6`.
- `T1c` (`even_barker_is_circulant_hadamard`): Every even-length Barker sequence of length `n > 2`
  satisfies `4 ∣ n`, zero nontrivial periodic autocorrelation, and `IsIntCirculantHadamard a`.
- `T1d` (`circulant_hadamard_length_is_square`): Every integer circulant Hadamard sequence `a`
  satisfies `(∑ a_i)^2 = a.length`, so every even Barker length `n > 2` is a perfect square `4 u^2`.
-/

@[expose] public section

namespace BarkerFrontier

/-- Periodic autocorrelation splits cleanly into `C(a, u) + C(a, n - u)`. -/
theorem periodic_eq_aperiodic_add (a : List Int) (u : Nat) (hu : u ≤ a.length) :
    periodicAutocorrelation a u =
      aperiodicAutocorrelation a u + aperiodicAutocorrelation a (a.length - u) := by
  unfold periodicAutocorrelation
  rw [aperiodicAutocorrelation_eq_sumRange, aperiodicAutocorrelation_eq_sumRange]
  have hsplit : a.length - u + u = a.length := by omega
  have hL := sumRange_add_split (fun i => a.getD i 0 * a.getD ((i + u) % a.length) 0) 0 (a.length - u) u
  rw [hsplit] at hL
  rw [hL]
  have h1 :
      sumRange (fun i => a.getD i 0 * a.getD ((i + u) % a.length) 0) 0 (a.length - u) =
        sumRange (fun i => a.getD i 0 * a.getD (i + u) 0) 0 (a.length - u) := by
    apply sumRange_congr
    intro i hi
    have hlt : i + u < a.length := by omega
    simp [Nat.mod_eq_of_lt hlt]
  have h2 :
      sumRange (fun i => a.getD i 0 * a.getD ((i + u) % a.length) 0) (0 + (a.length - u)) u =
        sumRange (fun i => a.getD i 0 * a.getD (i + (a.length - u)) 0) 0 (a.length - (a.length - u)) := by
    have hlen : a.length - (a.length - u) = u := by omega
    rw [hlen, Nat.zero_add]
    have hs := sumRange_shift (fun i => a.getD i 0 * a.getD ((i + u) % a.length) 0) 0 (a.length - u) u
    simp only [Nat.zero_add] at hs
    rw [← hs]
    apply sumRange_congr
    intro j hj
    simp only [Nat.zero_add]
    have hmod : (j + (a.length - u) + u) % a.length = j := by
      have heq : j + (a.length - u) + u = j + a.length := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, Int.mul_comm]
  rw [h1, h2]

/-- Core algebraic identity: for `x, y ∈ {1, -1}`, `x * y ≡ x - y + 1 (mod 4)`. -/
theorem pm_one_mul_mod4 {x y : Int} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    (x * y - (x - y + 1)) % 4 = 0 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

theorem sumRange_mod4_zero {f : Nat → Int} {lo len : Nat}
    (hf : ∀ i : Nat, i < len → f (lo + i) % 4 = 0) :
    sumRange f lo len % 4 = 0 := by
  induction len with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange]
    have h1 := ih (fun i hi => hf i (by omega))
    have h2 := hf k (by omega)
    omega

/-- Cyclic shift preserves the total sum of a list. -/
theorem sumRange_cyclic_shift (a : List Int) (u : Nat) (hu : u ≤ a.length) :
    sumRange (fun i => a.getD ((i + u) % a.length) 0) 0 a.length =
      sumRange (fun i => a.getD i 0) 0 a.length := by
  have hsplit : a.length - u + u = a.length := by omega
  have hL := sumRange_add_split (fun i => a.getD ((i + u) % a.length) 0) 0 (a.length - u) u
  rw [hsplit] at hL
  rw [hL]
  have h1 :
      sumRange (fun i => a.getD ((i + u) % a.length) 0) 0 (a.length - u) =
        sumRange (fun i => a.getD i 0) u (a.length - u) := by
    have hs := sumRange_shift (fun i => a.getD i 0) 0 u (a.length - u)
    simp only [Nat.zero_add] at hs
    rw [← hs]
    apply sumRange_congr
    intro i hi
    simp only [Nat.zero_add]
    rw [Nat.mod_eq_of_lt (by omega)]
  have h2 :
      sumRange (fun i => a.getD ((i + u) % a.length) 0) (0 + (a.length - u)) u =
        sumRange (fun i => a.getD i 0) 0 u := by
    simp only [Nat.zero_add]
    have hs := sumRange_shift (fun i => a.getD ((i + u) % a.length) 0) 0 (a.length - u) u
    simp only [Nat.zero_add] at hs
    rw [← hs]
    apply sumRange_congr
    intro j hj
    simp only [Nat.zero_add]
    have heq : j + (a.length - u) + u = j + a.length := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2]
  have hsplit2 : u + (a.length - u) = a.length := by omega
  have hR := sumRange_add_split (fun i => a.getD i 0) 0 u (a.length - u)
  rw [hsplit2] at hR
  rw [hR]
  simp only [Nat.zero_add]
  omega

/-- **Theorem T1a (`periodic_autocorr_mod_four`):**
    For any `±1` list `a` of length `n` and any `u ≤ n`,
    `R_u(a) = C_u(a) + C_{n-u}(a) ≡ n (mod 4)`. -/
theorem periodic_autocorr_mod_four {a : List Int} (ha : IsPmOneList a)
    {u : Nat} (hu : u ≤ a.length) :
    (periodicAutocorrelation a u - (a.length : Int)) % 4 = 0 := by
  unfold periodicAutocorrelation
  have hdiff :
      sumRange (fun i => a.getD i 0 * a.getD ((i + u) % a.length) 0 -
        (a.getD i 0 - a.getD ((i + u) % a.length) 0 + 1)) 0 a.length % 4 = 0 := by
    apply sumRange_mod4_zero
    intro i hi
    simp only [Nat.zero_add]
    have hnpos : 0 < a.length := by omega
    exact pm_one_mul_mod4 (getD_pm_one ha hi) (getD_pm_one ha (Nat.mod_lt _ hnpos))
  rw [sumRange_sub_fn, sumRange_add_fn, sumRange_sub_fn, sumRange_const,
      sumRange_cyclic_shift a u hu] at hdiff
  simpa using hdiff

/-- **Theorem T1b (`even_mod_four_eq_two_impossible`):**
    No Barker sequence has length `n ≡ 2 (mod 4)` with `n ≥ 6`. -/
theorem even_mod_four_eq_two_impossible {a : List Int} (ha : IsBarkerSequence a)
    (hmod : a.length % 4 = 2) : a.length = 2 := by
  by_cases hle : a.length ≤ 2
  · omega
  · have hge6 : 6 ≤ a.length := by omega
    have h2 : aperiodicAutocorrelation a 2 = 0 := by
      rw [aperiodicAutocorrelation_eq_sumRange]
      apply sumRange_eq_zero_of_even_abs_le_one
      · intro i hi
        simp only [Nat.zero_add]
        exact pm_one_mul (getD_pm_one ha.1 (by omega)) (getD_pm_one ha.1 (by omega))
      · omega
      · rw [← aperiodicAutocorrelation_eq_sumRange]
        exact ha.2 2 (by omega) (by omega)
    have hn2 : aperiodicAutocorrelation a (a.length - 2) = 0 := by
      rw [aperiodicAutocorrelation_eq_sumRange]
      apply sumRange_eq_zero_of_even_abs_le_one
      · intro i hi
        simp only [Nat.zero_add]
        exact pm_one_mul (getD_pm_one ha.1 (by omega)) (getD_pm_one ha.1 (by omega))
      · omega
      · rw [← aperiodicAutocorrelation_eq_sumRange]
        exact ha.2 (a.length - 2) (by omega) (by omega)
    have hper := periodic_autocorr_mod_four ha.1 (u := 2) (by omega)
    rw [periodic_eq_aperiodic_add a 2 (by omega), h2, hn2] at hper
    omega

/-- For even-length Barker sequences with `n > 2`, every nontrivial periodic autocorrelation vanishes. -/
theorem even_barker_periodic_zero {a : List Int} (ha : IsBarkerSequence a)
    (heven : a.length % 2 = 0) (hgt : 2 < a.length) :
    a.length % 4 = 0 ∧ ∀ u : Nat, 0 < u → u < a.length → periodicAutocorrelation a u = 0 := by
  have h4 : a.length % 4 = 0 := by
    by_cases h2 : a.length % 4 = 2
    · have := even_mod_four_eq_two_impossible ha h2
      omega
    · omega
  refine ⟨h4, ?_⟩
  intro u hu hult
  have hper := periodic_autocorr_mod_four ha.1 (u := u) (by omega)
  rw [periodic_eq_aperiodic_add a u (by omega)] at hper ⊢
  have h1 := ha.2 u hu hult
  have h2 := ha.2 (a.length - u) (by omega) (by omega)
  omega

/-- Column inner product of a circulant matrix equals a periodic autocorrelation. -/
theorem circulant_gram_eq_periodic (a : List Int) {i j : Nat}
    (hi : i < a.length) (hj : j < a.length) :
    sumRange (fun r => circulantEntry a r i * circulantEntry a r j) 0 a.length =
      periodicAutocorrelation a ((j + a.length - i) % a.length) := by
  let n := a.length
  let d := (j + n - i) % n
  have hsplit : (i + 1) + (n - (i + 1)) = n := by omega
  have hL := sumRange_add_split (fun r => circulantEntry a r i * circulantEntry a r j) 0 (i + 1) (n - (i + 1))
  rw [hsplit] at hL
  rw [hL]
  have hpart1 :
      sumRange (fun r => circulantEntry a r i * circulantEntry a r j) 0 (i + 1) =
        sumRange (fun k => a.getD k 0 * a.getD ((k + d) % n) 0) 0 (i + 1) := by
    rw [← sumRange_reverse (fun k => a.getD k 0 * a.getD ((k + d) % n) 0) (i + 1)]
    apply sumRange_congr
    intro r hr
    simp only [Nat.zero_add, circulantEntry]
    have hrn : r < n := by omega
    have h1 : (i + n - r % n) % n = i + 1 - 1 - r := by
      rw [Nat.mod_eq_of_lt hrn]
      have : i + n - r = (i - r) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    have h2 : (j + n - r % n) % n = (i + 1 - 1 - r + d) % n := by
      rw [Nat.mod_eq_of_lt hrn]
      have hd1 : ((i - r) + d) % n = ((i - r) + (j + n - i)) % n := by
        dsimp [d]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hd2 : i + 1 - 1 - r = i - r := by omega
      rw [hd2, hd1]
      have heq : i - r + (j + n - i) = j + n - r := by omega
      rw [heq]
    rw [h1, h2]
  have hpart2 :
      sumRange (fun r => circulantEntry a r i * circulantEntry a r j) (0 + (i + 1)) (n - (i + 1)) =
        sumRange (fun k => a.getD k 0 * a.getD ((k + d) % n) 0) (i + 1) (n - (i + 1)) := by
    simp only [Nat.zero_add]
    have hs1 := sumRange_shift (fun r => circulantEntry a r i * circulantEntry a r j) 0 (i + 1) (n - (i + 1))
    have hs2 := sumRange_shift (fun k => a.getD k 0 * a.getD ((k + d) % n) 0) 0 (i + 1) (n - (i + 1))
    simp only [Nat.zero_add] at hs1 hs2
    rw [← hs1, ← hs2]
    rw [← sumRange_reverse (fun t => a.getD (t + (i + 1)) 0 * a.getD ((t + (i + 1) + d) % n) 0) (n - (i + 1))]
    apply sumRange_congr
    intro t ht
    simp only [Nat.zero_add, circulantEntry]
    have hrn : t + (i + 1) < n := by omega
    have h1 : (i + n - (t + (i + 1)) % n) % n = n - (i + 1) - 1 - t + (i + 1) := by
      rw [Nat.mod_eq_of_lt hrn]
      have hlt : i + n - (t + (i + 1)) < n := by omega
      rw [Nat.mod_eq_of_lt hlt]
      omega
    have h2 : (j + n - (t + (i + 1)) % n) % n = (n - (i + 1) - 1 - t + (i + 1) + d) % n := by
      rw [Nat.mod_eq_of_lt hrn]
      let k := n - (i + 1) - 1 - t + (i + 1)
      have hk : k = i + n - (t + (i + 1)) := by omega
      have hd1 : (k + d) % n = (k + (j + n - i)) % n := by
        dsimp [d]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      change (j + n - (t + (i + 1))) % n = (k + d) % n
      rw [hd1, hk]
      have heq : i + n - (t + (i + 1)) + (j + n - i) = (j + n - (t + (i + 1))) + n := by omega
      rw [heq, Nat.add_mod_right]
    rw [h1, h2]
  rw [hpart1, hpart2]
  unfold periodicAutocorrelation
  have hR := sumRange_add_split (fun k => a.getD k 0 * a.getD ((k + d) % n) 0) 0 (i + 1) (n - (i + 1))
  rw [hsplit] at hR
  change _ = sumRange (fun k => a.getD k 0 * a.getD ((k + d) % n) 0) 0 n
  rw [hR]
  simp only [Nat.zero_add]

/-- At shift `0`, periodic autocorrelation of a `±1` list equals `a.length`. -/
theorem periodic_zero_eq_length {a : List Int} (ha : IsPmOneList a) :
    periodicAutocorrelation a 0 = (a.length : Int) := by
  unfold periodicAutocorrelation
  have h1 :
      sumRange (fun i => a.getD i 0 * a.getD ((i + 0) % a.length) 0) 0 a.length =
        sumRange (fun _ => (1 : Int)) 0 a.length := by
    apply sumRange_congr
    intro i hi
    simp only [Nat.zero_add, Nat.add_zero, Nat.mod_eq_of_lt hi]
    exact pm_one_sq (getD_pm_one ha hi)
  rw [h1, sumRange_const, Int.mul_one]

/-- **Theorem T1c (`even_barker_is_circulant_hadamard`):**
    Every even-length Barker sequence of length `n > 2` has `4 ∣ n` and generates
    an exact integer Circulant Hadamard matrix. -/
theorem even_barker_is_circulant_hadamard {a : List Int} (ha : IsBarkerSequence a)
    (heven : a.length % 2 = 0) (hgt : 2 < a.length) :
    a.length % 4 = 0 ∧ IsIntCirculantHadamard a := by
  obtain ⟨h4, hper0⟩ := even_barker_periodic_zero ha heven hgt
  refine ⟨h4, ha.1, ?_⟩
  intro i j hi hj
  rw [circulant_gram_eq_periodic a hi hj]
  by_cases hij : i = j
  · subst hij
    have hmod : (i + a.length - i) % a.length = 0 := by
      have : i + a.length - i = a.length := by omega
      rw [this, Nat.mod_self]
    rw [hmod]
    simp [periodic_zero_eq_length ha.1]
  · simp only [hij, ↓reduceIte]
    have hpos : 0 < (j + a.length - i) % a.length := by
      by_cases hlt : i < j
      · have : j + a.length - i = (j - i) + a.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [Nat.mod_eq_of_lt (by omega)]
        omega
    exact hper0 _ hpos (Nat.mod_lt _ (by omega))

/-- Double sum of `circulantEntry` Gram matrix gives `(∑ a_i)^2 = ∑_{u=0}^{n-1} R_u(a)`. -/
theorem sum_periodic_eq_sq_sum (a : List Int) :
    sumRange (fun u => periodicAutocorrelation a u) 0 a.length =
      sumRange (fun i => a.getD i 0) 0 a.length * sumRange (fun i => a.getD i 0) 0 a.length := by
  let n := a.length
  have hswap : ∀ m : Nat,
      sumRange (fun u => sumRange (fun i => a.getD i 0 * a.getD ((i + u) % n) 0) 0 n) 0 m =
        sumRange (fun i => a.getD i 0 * sumRange (fun u => a.getD ((i + u) % n) 0) 0 m) 0 n := by
    intro m
    induction m with
    | zero =>
      simp only [sumRange, Int.mul_zero]
      rw [sumRange_const, Int.mul_zero]
    | succ k ih =>
      simp only [sumRange]
      rw [ih, ← sumRange_add_fn]
      apply sumRange_congr
      intro i _
      rw [Int.mul_add]
  unfold periodicAutocorrelation
  rw [hswap n]
  have hinner :
      sumRange (fun i => a.getD i 0 * sumRange (fun u => a.getD ((i + u) % n) 0) 0 n) 0 n =
        sumRange (fun i => a.getD i 0 * sumRange (fun j => a.getD j 0) 0 n) 0 n := by
    apply sumRange_congr
    intro i hi
    simp only [Nat.zero_add]
    congr 1
    have hc :
        sumRange (fun u => a.getD ((i + u) % n) 0) 0 n =
          sumRange (fun u => a.getD ((u + i) % n) 0) 0 n := by
      apply sumRange_congr
      intro u _
      simp only [Nat.zero_add]
      rw [Nat.add_comm]
    rw [hc]
    exact sumRange_cyclic_shift a i (by omega)
  rw [hinner]
  have hfactor : ∀ (f : Nat → Int) (c : Int) (len : Nat),
      sumRange (fun i => f i * c) 0 len = sumRange f 0 len * c := by
    intro f c len
    induction len with
    | zero => simp [sumRange]
    | succ k ih => simp only [sumRange, ih, Int.add_mul]
  exact hfactor (fun i => a.getD i 0) (sumRange (fun j => a.getD j 0) 0 n) n

/-- **Theorem T1d (`circulant_hadamard_length_is_square`):**
    Every integer Circulant Hadamard matrix of order `n` has `(∑ a_i)^2 = n`. -/
theorem circulant_hadamard_length_is_square {a : List Int} (h : IsIntCirculantHadamard a) :
    sumRange (fun i => a.getD i 0) 0 a.length * sumRange (fun i => a.getD i 0) 0 a.length =
      (a.length : Int) := by
  rw [← sum_periodic_eq_sq_sum]
  cases hn : a.length with
  | zero => simp [sumRange]
  | succ m =>
    rw [sumRange_succ_left]
    have h0 : periodicAutocorrelation a 0 = ((m + 1 : Nat) : Int) := by
      rw [periodic_zero_eq_length h.1, hn]
    have hrest : sumRange (fun u => periodicAutocorrelation a u) 1 m = 0 := by
      have hzero :
          sumRange (fun u => periodicAutocorrelation a u) 1 m =
            sumRange (fun _ => (0 : Int)) 1 m := by
        apply sumRange_congr
        intro k hk
        have hu : 1 + k < a.length := by omega
        have hgram := circulant_gram_eq_periodic a (i := 0) (j := 1 + k) (by omega) hu
        have hmod : (1 + k + a.length - 0) % a.length = 1 + k := by
          have : 1 + k + a.length - 0 = (1 + k) + a.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hu]
        rw [hmod] at hgram
        have hne : (0 : Nat) ≠ 1 + k := by omega
        rw [← hgram, h.2 0 (1 + k) (by omega) hu]
        simp [hne]
      rw [hzero, sumRange_const, Int.mul_zero]
    rw [h0, hrest, Int.add_zero]

end BarkerFrontier
