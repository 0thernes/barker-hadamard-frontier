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

/-- **Theorem T1e (`even_barker_four_times_square`):**
    Every even-length Barker sequence of length `n > 2` has length `n = 4 * u * u` for some
    `u ≥ 1`, vanishes at every even shift `0 < k < n`, and satisfies `C_k(a) + C_{n-k}(a) = 0`
    for every nontrivial shift `0 < k < n`. -/
theorem even_barker_four_times_square {a : List Int} (ha : IsBarkerSequence a)
    (heven : a.length % 2 = 0) (hgt : 2 < a.length) :
    (∃ u : Nat, 1 ≤ u ∧ a.length = 4 * u * u) ∧
    (∀ k : Nat, 0 < k → k < a.length → k % 2 = 0 → aperiodicAutocorrelation a k = 0) ∧
    (∀ k : Nat, 0 < k → k < a.length →
      aperiodicAutocorrelation a k + aperiodicAutocorrelation a (a.length - k) = 0) := by
  obtain ⟨h4, hper0⟩ := even_barker_periodic_zero ha heven hgt
  obtain ⟨_, hcirc⟩ := even_barker_is_circulant_hadamard ha heven hgt
  have hsq := circulant_hadamard_length_is_square hcirc
  let s := sumRange (fun i => a.getD i 0) 0 a.length
  let k := s.natAbs
  have hk_sq : k * k = a.length := by
    have hmul : (s * s).natAbs = k * k := Int.natAbs_mul s s
    have hlen : ((a.length : Int)).natAbs = a.length := rfl
    have heq : (s * s).natAbs = ((a.length : Int)).natAbs := congrArg Int.natAbs hsq
    omega
  have hk_even : k % 2 = 0 := by
    have hmod : (k * k) % 2 = (k % 2 * (k % 2)) % 2 := Nat.mul_mod k k 2
    rw [hk_sq] at hmod
    have ha2 : a.length % 2 = 0 := heven
    rw [ha2] at hmod
    have hlt2 : k % 2 < 2 := Nat.mod_lt k (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt2 with h0 | h1
    · omega
    · rw [h1] at hmod; omega
  let u := k / 2
  have hku : k = 2 * u := by omega
  have hlen_u : a.length = 4 * u * u := by
    rw [← hk_sq, hku]
    calc
      2 * u * (2 * u) = 2 * (u * (2 * u)) := Nat.mul_assoc 2 u (2 * u)
      _ = 2 * (2 * (u * u)) := by rw [Nat.mul_left_comm u 2 u]
      _ = 4 * (u * u) := by rw [← Nat.mul_assoc]
      _ = 4 * u * u := (Nat.mul_assoc 4 u u).symm
  have hu1 : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with hu0 | hup
    · rw [hu0] at hlen_u; omega
    · exact hup
  refine ⟨⟨u, hu1, hlen_u⟩, ?_, ?_⟩
  · intro shift hs0 hslt hsev
    rw [aperiodicAutocorrelation_eq_sumRange]
    apply sumRange_eq_zero_of_even_abs_le_one
    · intro i hi
      simp only [Nat.zero_add]
      exact pm_one_mul (getD_pm_one ha.1 (by omega)) (getD_pm_one ha.1 (by omega))
    · omega
    · rw [← aperiodicAutocorrelation_eq_sumRange]
      exact ha.2 shift hs0 hslt
  · intro shift hs0 hslt
    have hp := hper0 shift hs0 hslt
    rw [periodic_eq_aperiodic_add a shift (by omega)] at hp
    exact hp

/-- Alternating entry sum `∑_{i=0}^{n-1} (-1)^i a_i`. -/
def altSum (a : List Int) : Int :=
  sumRange (fun i => altSign i * a.getD i 0) 0 a.length

/-- Even-indexed coset sum `∑_{j=0}^{n/2 - 1} a_{2j}`. -/
def evenCosetSum (a : List Int) : Int :=
  sumRange (fun j => a.getD (2 * j) 0) 0 (a.length / 2)

/-- Odd-indexed coset sum `∑_{j=0}^{n/2 - 1} a_{2j+1}`. -/
def oddCosetSum (a : List Int) : Int :=
  sumRange (fun j => a.getD (2 * j + 1) 0) 0 (a.length / 2)

theorem mod_even_parity {x n : Nat} (heven : n % 2 = 0) : (x % n) % 2 = x % 2 := by
  have hdm := Nat.div_add_mod x n
  have h2 : n = 2 * (n / 2) := by omega
  have hmul : (n * (x / n)) % 2 = 0 := by
    rw [h2, Nat.mul_assoc, Nat.mul_mod_right]
  have hadd : (n * (x / n) + x % n) % 2 = ((n * (x / n)) % 2 + (x % n) % 2) % 2 :=
    Nat.add_mod _ _ 2
  rw [hdm, hmul, Nat.zero_add, Nat.mod_mod] at hadd
  exact hadd.symm

theorem altSign_mod_of_even {x n : Nat} (heven : n % 2 = 0) :
    altSign (x % n) = altSign x :=
  (altSign_eq_iff_mod2 (x % n) x).mpr (mod_even_parity heven)

theorem altSum_cyclic_shift (a : List Int) (u : Nat) (hu : u ≤ a.length) (heven : a.length % 2 = 0) :
    sumRange (fun i => altSign ((i + u) % a.length) * a.getD ((i + u) % a.length) 0) 0 a.length =
      altSum a := by
  unfold altSum
  have hsplit : a.length - u + u = a.length := by omega
  have hL := sumRange_add_split
    (fun i => altSign ((i + u) % a.length) * a.getD ((i + u) % a.length) 0) 0 (a.length - u) u
  rw [hsplit] at hL
  rw [hL]
  have h1 :
      sumRange (fun i => altSign ((i + u) % a.length) * a.getD ((i + u) % a.length) 0) 0 (a.length - u) =
        sumRange (fun i => altSign i * a.getD i 0) u (a.length - u) := by
    have hs := sumRange_shift (fun i => altSign i * a.getD i 0) 0 u (a.length - u)
    simp only [Nat.zero_add] at hs
    rw [← hs]
    apply sumRange_congr
    intro i hi
    simp only [Nat.zero_add]
    rw [Nat.mod_eq_of_lt (by omega)]
  have h2 :
      sumRange (fun i => altSign ((i + u) % a.length) * a.getD ((i + u) % a.length) 0)
        (0 + (a.length - u)) u =
        sumRange (fun i => altSign i * a.getD i 0) 0 u := by
    simp only [Nat.zero_add]
    have hs := sumRange_shift
      (fun i => altSign ((i + u) % a.length) * a.getD ((i + u) % a.length) 0) 0 (a.length - u) u
    simp only [Nat.zero_add] at hs
    rw [← hs]
    apply sumRange_congr
    intro j hj
    simp only [Nat.zero_add]
    have heq : j + (a.length - u) + u = j + a.length := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2]
  have hsplit2 : u + (a.length - u) = a.length := by omega
  have hR := sumRange_add_split (fun i => altSign i * a.getD i 0) 0 u (a.length - u)
  rw [hsplit2] at hR
  rw [hR]
  simp only [Nat.zero_add]
  have _ := heven
  omega

theorem sum_alt_periodic_eq_sq_altSum (a : List Int) (heven : a.length % 2 = 0) :
    sumRange (fun u => altSign u * periodicAutocorrelation a u) 0 a.length =
      altSum a * altSum a := by
  let n := a.length
  have hswap : ∀ m : Nat,
      sumRange (fun u => altSign u * sumRange (fun i => a.getD i 0 * a.getD ((i + u) % n) 0) 0 n) 0 m =
        sumRange (fun i => (altSign i * a.getD i 0) *
          sumRange (fun u => altSign ((i + u) % n) * a.getD ((i + u) % n) 0) 0 m) 0 n := by
    intro m
    induction m with
    | zero =>
      simp only [sumRange, Int.mul_zero]
      rw [sumRange_const, Int.mul_zero]
    | succ k ih =>
      simp only [sumRange]
      rw [ih, ← sumRange_mul_left, ← sumRange_add_fn]
      apply sumRange_congr
      intro i _
      simp only [Nat.zero_add]
      rw [Int.mul_add]
      have hterm :
          altSign k * (a.getD i 0 * a.getD ((i + k) % n) 0) =
            altSign i * a.getD i 0 * (altSign ((i + k) % n) * a.getD ((i + k) % n) 0) := by
        rw [altSign_mod_of_even heven, altSign_add]
        rcases altSign_pm_one i with hi | hi <;> rcases altSign_pm_one k with hk | hk <;>
          rw [hi, hk] <;> simp [Int.neg_mul, Int.mul_neg]
      rw [hterm]
  unfold periodicAutocorrelation
  rw [hswap n]
  have hinner :
      sumRange (fun i => (altSign i * a.getD i 0) *
        sumRange (fun u => altSign ((i + u) % n) * a.getD ((i + u) % n) 0) 0 n) 0 n =
        sumRange (fun i => (altSign i * a.getD i 0) * altSum a) 0 n := by
    apply sumRange_congr
    intro i hi
    simp only [Nat.zero_add]
    congr 1
    have hc :
        sumRange (fun u => altSign ((i + u) % n) * a.getD ((i + u) % n) 0) 0 n =
          sumRange (fun u => altSign ((u + i) % n) * a.getD ((u + i) % n) 0) 0 n := by
      apply sumRange_congr
      intro u _
      simp only [Nat.zero_add]
      rw [Nat.add_comm]
    rw [hc]
    exact altSum_cyclic_shift a i (by omega) heven
  rw [hinner]
  have hfactor : ∀ (f : Nat → Int) (c : Int) (len : Nat),
      sumRange (fun i => f i * c) 0 len = sumRange f 0 len * c := by
    intro f c len
    induction len with
    | zero => simp [sumRange]
    | succ k ih => simp only [sumRange, ih, Int.add_mul]
  exact hfactor (fun i => altSign i * a.getD i 0) (altSum a) n

theorem sum_even_len_split_cosets (a : List Int) :
    ∀ m : Nat,
      sumRange (fun i => a.getD i 0) 0 (2 * m) =
        sumRange (fun j => a.getD (2 * j) 0) 0 m + sumRange (fun j => a.getD (2 * j + 1) 0) 0 m := by
  intro m
  induction m with
  | zero => simp [sumRange]
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2, sumRange, sumRange, ih, sumRange, sumRange]
    simp only [Nat.zero_add]
    omega

theorem altSum_even_len_split_cosets (a : List Int) :
    ∀ m : Nat,
      sumRange (fun i => altSign i * a.getD i 0) 0 (2 * m) =
        sumRange (fun j => a.getD (2 * j) 0) 0 m - sumRange (fun j => a.getD (2 * j + 1) 0) 0 m := by
  intro m
  induction m with
  | zero => simp [sumRange]
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2, sumRange, sumRange, ih, sumRange, sumRange]
    simp only [Nat.zero_add]
    have hs1 : altSign (2 * k) = 1 := altSign_two_mul k
    have hs2 : altSign (2 * k + 1) = -1 := by rw [altSign_succ, hs1]
    rw [hs1, hs2]
    omega

/-- **Theorem T1f (`circulant_hadamard_coset_balance`):**
    For every even-order integer Circulant Hadamard generator `a` of order `n`,
    its alternating character sum satisfies `(altSum a)^2 = n`, and its even-indexed
    and odd-indexed coset sums satisfy `S_even * S_odd = 0` and `S_even^2 + S_odd^2 = n`
    (so one coset is perfectly balanced with sum `0` and the other has sum `±√n`). -/
theorem circulant_hadamard_coset_balance {a : List Int} (h : IsIntCirculantHadamard a)
    (heven : a.length % 2 = 0) :
    altSum a * altSum a = (a.length : Int) ∧
    evenCosetSum a * oddCosetSum a = 0 ∧
    evenCosetSum a * evenCosetSum a + oddCosetSum a * oddCosetSum a = (a.length : Int) := by
  have halt_sq : altSum a * altSum a = (a.length : Int) := by
    rw [← sum_alt_periodic_eq_sq_altSum a heven]
    cases hn : a.length with
    | zero => simp [sumRange]
    | succ m =>
      rw [sumRange_succ_left]
      have h0 : altSign 0 * periodicAutocorrelation a 0 = ((m + 1 : Nat) : Int) := by
        rw [altSign_zero, Int.one_mul, periodic_zero_eq_length h.1, hn]
      have hrest : sumRange (fun u => altSign u * periodicAutocorrelation a u) 1 m = 0 := by
        have hzero :
            sumRange (fun u => altSign u * periodicAutocorrelation a u) 1 m =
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
  have hsum_sq := circulant_hadamard_length_is_square h
  have h2m : a.length = 2 * (a.length / 2) := by omega
  have hsum_split : sumRange (fun i => a.getD i 0) 0 a.length = evenCosetSum a + oddCosetSum a := by
    unfold evenCosetSum oddCosetSum
    have hsp := sum_even_len_split_cosets a (a.length / 2)
    rw [← h2m] at hsp
    exact hsp
  have halt_split : altSum a = evenCosetSum a - oddCosetSum a := by
    unfold altSum evenCosetSum oddCosetSum
    have hsp := altSum_even_len_split_cosets a (a.length / 2)
    rw [← h2m] at hsp
    exact hsp
  have halt_sq_orig : altSum a * altSum a = (a.length : Int) := halt_sq
  rw [hsum_split] at hsum_sq
  rw [halt_split] at halt_sq
  have hexp1 :
      (evenCosetSum a + oddCosetSum a) * (evenCosetSum a + oddCosetSum a) =
        evenCosetSum a * evenCosetSum a + 2 * (evenCosetSum a * oddCosetSum a) +
          oddCosetSum a * oddCosetSum a := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (oddCosetSum a) (evenCosetSum a)]
    omega
  have hexp2 :
      (evenCosetSum a - oddCosetSum a) * (evenCosetSum a - oddCosetSum a) =
        evenCosetSum a * evenCosetSum a - 2 * (evenCosetSum a * oddCosetSum a) +
          oddCosetSum a * oddCosetSum a := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (oddCosetSum a) (evenCosetSum a)]
    omega
  rw [hexp1] at hsum_sq
  rw [hexp2] at halt_sq
  exact ⟨halt_sq_orig, by omega, by omega⟩

/-! ### General `d`-Coset Quotient Folding (`T1g`) and Algebraic Impossibility of Order `16` (`T1h`) -/

/-- `r`-th coset sum modulo `d`: `c_r(a, d) = ∑_{q=0}^{n/d - 1} a[q * d + r]`. -/
def cosetSum (a : List Int) (d r : Nat) : Int :=
  sumRange (fun q => a.getD (q * d + r) 0) 0 (a.length / d)

theorem circulant_hadamard_periodic_zero {a : List Int} (h : IsIntCirculantHadamard a)
    {u : Nat} (hu0 : 0 < u) (hult : u < a.length) :
    periodicAutocorrelation a u = 0 := by
  have hgram := circulant_gram_eq_periodic a (i := 0) (j := u) (by omega) hult
  have hmod : (u + a.length - 0) % a.length = u := by
    have : u + a.length - 0 = u + a.length := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hult]
  rw [hmod] at hgram
  have hne : (0 : Nat) ≠ u := by omega
  rw [← hgram, h.2 0 u (by omega) hult]
  simp [hne]

theorem sumRange_cyclic_shift_fn (f : Nat → Int) (m shift : Nat) (hshift : shift ≤ m) :
    sumRange (fun t => f ((t + shift) % m)) 0 m = sumRange f 0 m := by
  have hsplit : m - shift + shift = m := by omega
  have hL := sumRange_add_split (fun t => f ((t + shift) % m)) 0 (m - shift) shift
  rw [hsplit] at hL
  rw [hL]
  have h1 :
      sumRange (fun t => f ((t + shift) % m)) 0 (m - shift) =
        sumRange f shift (m - shift) := by
    have hs := sumRange_shift f 0 shift (m - shift)
    simp only [Nat.zero_add] at hs
    rw [← hs]
    apply sumRange_congr
    intro i hi
    simp only [Nat.zero_add]
    rw [Nat.mod_eq_of_lt (by omega)]
  have h2 :
      sumRange (fun t => f ((t + shift) % m)) (0 + (m - shift)) shift =
        sumRange f 0 shift := by
    simp only [Nat.zero_add]
    have hs := sumRange_shift (fun t => f ((t + shift) % m)) 0 (m - shift) shift
    simp only [Nat.zero_add] at hs
    rw [← hs]
    apply sumRange_congr
    intro j hj
    simp only [Nat.zero_add]
    have heq : j + (m - shift) + shift = j + m := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2]
  have hsplit2 : shift + (m - shift) = m := by omega
  have hR := sumRange_add_split f 0 shift (m - shift)
  rw [hsplit2] at hR
  rw [hR]
  simp only [Nat.zero_add]
  omega

theorem sumRange_mul_split (f : Nat → Int) (m d : Nat) :
    sumRange f 0 (m * d) = sumRange (fun r => sumRange (fun p => f (p * d + r)) 0 m) 0 d := by
  induction m with
  | zero =>
    simp only [Nat.zero_mul, sumRange]
    rw [sumRange_const, Int.mul_zero]
  | succ k ih =>
    have hmul : (k + 1) * d = k * d + d := by rw [Nat.add_mul, Nat.one_mul]
    rw [hmul]
    have hsp := sumRange_add_split f 0 (k * d) d
    rw [hsp, Nat.zero_add, ih]
    have hshift := sumRange_shift f 0 (k * d) d
    simp only [Nat.zero_add] at hshift
    rw [← hshift]
    have hcomm :
        sumRange (fun i => f (i + k * d)) 0 d = sumRange (fun r => f (k * d + r)) 0 d := by
      apply sumRange_congr
      intro r _
      simp only [Nat.zero_add]
      rw [Nat.add_comm]
    rw [hcomm, ← sumRange_add_fn]
    apply sumRange_congr
    intro r _
    simp only [Nat.zero_add, sumRange]

theorem mul_add_mod_mul {X m d rem : Nat} (hm : 0 < m) (hrem : rem < d) :
    (X * d + rem) % (m * d) = (X % m) * d + rem := by
  have hdm : m * (X / m) + X % m = X := Nat.div_add_mod X m
  have h1 : X * d + rem = (m * d) * (X / m) + ((X % m) * d + rem) := by
    have h2 : (m * (X / m) + X % m) * d + rem = (m * d) * (X / m) + ((X % m) * d + rem) := by
      rw [Nat.add_mul, Nat.mul_right_comm m (X / m) d, Nat.add_assoc]
    rw [hdm] at h2
    exact h2
  have hxm : X % m + 1 ≤ m := Nat.mod_lt X hm
  have hle : (X % m + 1) * d ≤ m * d := Nat.mul_le_mul_right d hxm
  rw [Nat.add_mul, Nat.one_mul] at hle
  rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

theorem quotient_corr_eq_periodic_sum (a : List Int) {d s : Nat} (hd : 0 < d)
    (hdiv : a.length % d = 0) (_hs : s < d) :
    sumRange (fun t => periodicAutocorrelation a (t * d + s)) 0 (a.length / d) =
      sumRange (fun r => cosetSum a d r * cosetSum a d ((r + s) % d)) 0 d := by
  let n := a.length
  let m := n / d
  have hmd : m * d = n := by
    have hdm := Nat.div_add_mod n d
    rw [hdiv, Nat.add_zero, Nat.mul_comm] at hdm
    exact hdm
  cases hm0 : m with
  | zero =>
    change sumRange (fun t => periodicAutocorrelation a (t * d + s)) 0 m = _
    rw [hm0]
    simp only [sumRange]
    have hcos0 : ∀ r : Nat, cosetSum a d r = 0 := by
      intro r
      unfold cosetSum
      change sumRange (fun q => a.getD (q * d + r) 0) 0 m = 0
      rw [hm0]; rfl
    have hz :
        sumRange (fun r => cosetSum a d r * cosetSum a d ((r + s) % d)) 0 d =
          sumRange (fun _ => (0 : Int)) 0 d := by
      apply sumRange_congr
      intro r _
      simp only [Nat.zero_add, hcos0, Int.mul_zero]
    rw [hz, sumRange_const, Int.mul_zero]
  | succ m' =>
    have hmpos : 0 < m := by omega
    have hswap : ∀ k : Nat,
        sumRange (fun t => sumRange (fun i => a.getD i 0 * a.getD ((i + (t * d + s)) % n) 0) 0 n) 0 k =
          sumRange (fun i => a.getD i 0 *
            sumRange (fun t => a.getD ((i + (t * d + s)) % n) 0) 0 k) 0 n := by
      intro k
      induction k with
      | zero =>
        simp only [sumRange, Int.mul_zero]
        rw [sumRange_const, Int.mul_zero]
      | succ j ih =>
        simp only [sumRange]
        rw [ih, ← sumRange_add_fn]
        apply sumRange_congr
        intro i _
        rw [Int.mul_add]
    unfold periodicAutocorrelation
    change sumRange (fun t => sumRange (fun i => a.getD i 0 * a.getD ((i + (t * d + s)) % n) 0) 0 n) 0 m = _
    rw [hswap m, ← hmd, sumRange_mul_split _ m d]
    apply sumRange_congr
    intro r hr
    simp only [Nat.zero_add]
    have hinner :
        sumRange (fun p => a.getD (p * d + r) 0 *
          sumRange (fun t => a.getD ((p * d + r + (t * d + s)) % (m * d)) 0) 0 m) 0 m =
          sumRange (fun p => a.getD (p * d + r) 0 * cosetSum a d ((r + s) % d)) 0 m := by
      apply sumRange_congr
      intro p hp
      simp only [Nat.zero_add]
      congr 1
      let qc := (r + s) / d
      let rs := (r + s) % d
      have hrs_lt : rs < d := Nat.mod_lt (r + s) hd
      have hrs_eq : qc * d + rs = r + s := by
        have hdm := Nat.div_add_mod (r + s) d
        rw [Nat.mul_comm] at hdm
        exact hdm
      have hterm :
          sumRange (fun t => a.getD ((p * d + r + (t * d + s)) % (m * d)) 0) 0 m =
            sumRange (fun t => a.getD (((t + (p + qc) % m) % m) * d + rs) 0) 0 m := by
        apply sumRange_congr
        intro t _
        simp only [Nat.zero_add]
        have hsum_eq : p * d + r + (t * d + s) = (t + (p + qc)) * d + rs := by
          have h1 : p * d + r + (t * d + s) = (p * d + t * d) + (r + s) := by omega
          rw [h1, ← hrs_eq, Nat.add_mul, Nat.add_mul]
          omega
        rw [hsum_eq, mul_add_mod_mul hmpos hrs_lt]
        have hmod2 : (t + (p + qc)) % m = (t + (p + qc) % m) % m := by
          rw [Nat.add_mod t ((p + qc) % m), Nat.mod_mod, ← Nat.add_mod]
        rw [hmod2]
      rw [hterm]
      have hsh_le : (p + qc) % m ≤ m := Nat.le_of_lt (Nat.mod_lt _ hmpos)
      exact sumRange_cyclic_shift_fn (fun q => a.getD (q * d + rs) 0) m ((p + qc) % m) hsh_le
    rw [hinner]
    have hfactor : ∀ (f : Nat → Int) (c : Int) (len : Nat),
        sumRange (fun p => f p * c) 0 len = sumRange f 0 len * c := by
      intro f c len
      induction len with
      | zero => simp [sumRange]
      | succ k ih => simp only [sumRange, ih, Int.add_mul]
    exact hfactor (fun p => a.getD (p * d + r) 0) (cosetSum a d ((r + s) % d)) m

/-- **Theorem T1g (`circulant_hadamard_quotient_folding`):**
    For every integer Circulant Hadamard generator `a` of order `n` and every divisor
    `d ∣ n` (`d > 0`), the `d`-coset folded sequence `c_r = ∑_{q=0}^{n/d-1} a[q*d + r]`
    satisfies `∑_{r=0}^{d-1} c_r^2 = n` and `∑_{r=0}^{d-1} c_r c_{(r+s) mod d} = 0`
    for every nontrivial shift `0 < s < d`. -/
theorem circulant_hadamard_quotient_folding {a : List Int} (h : IsIntCirculantHadamard a)
    {d : Nat} (hd : 0 < d) (hdiv : a.length % d = 0) :
    sumRange (fun r => cosetSum a d r * cosetSum a d r) 0 d = (a.length : Int) ∧
    ∀ s : Nat, 0 < s → s < d →
      sumRange (fun r => cosetSum a d r * cosetSum a d ((r + s) % d)) 0 d = 0 := by
  have hmd : (a.length / d) * d = a.length := by
    have hdm := Nat.div_add_mod a.length d
    rw [hdiv, Nat.add_zero, Nat.mul_comm] at hdm
    exact hdm
  constructor
  · have hq0 := quotient_corr_eq_periodic_sum a hd hdiv (s := 0) hd
    have hsimp :
        sumRange (fun r => cosetSum a d r * cosetSum a d ((r + 0) % d)) 0 d =
          sumRange (fun r => cosetSum a d r * cosetSum a d r) 0 d := by
      apply sumRange_congr
      intro r hr
      simp only [Nat.zero_add, Nat.add_zero, Nat.mod_eq_of_lt hr]
    rw [hsimp] at hq0
    rw [← hq0]
    cases hm : a.length / d with
    | zero =>
      have hn0 : a.length = 0 := by rw [← hmd, hm, Nat.zero_mul]
      rw [hn0]; simp [sumRange]
    | succ m' =>
      rw [sumRange_succ_left]
      have h0 : periodicAutocorrelation a (0 * d + 0) = (a.length : Int) := by
        simp only [Nat.zero_mul, Nat.add_zero]
        exact periodic_zero_eq_length h.1
      have hrest : sumRange (fun t => periodicAutocorrelation a (t * d + 0)) 1 m' = 0 := by
        have hz :
            sumRange (fun t => periodicAutocorrelation a (t * d + 0)) 1 m' =
              sumRange (fun _ => (0 : Int)) 1 m' := by
          apply sumRange_congr
          intro k hk
          have hpos : 0 < (1 + k) * d + 0 := by
            have h1 : 1 * d ≤ (1 + k) * d := Nat.mul_le_mul_right d (by omega)
            rw [Nat.one_mul] at h1; omega
          have hlt : (1 + k) * d + 0 < a.length := by
            have h1 : (1 + k + 1) * d ≤ (m' + 1) * d := Nat.mul_le_mul_right d (by omega)
            rw [← hm, hmd, Nat.add_mul, Nat.one_mul] at h1
            omega
          exact circulant_hadamard_periodic_zero h hpos hlt
        rw [hz, sumRange_const, Int.mul_zero]
      rw [h0, hrest, Int.add_zero]
  · intro s hs0 hslt
    have hqs := quotient_corr_eq_periodic_sum a hd hdiv hslt
    rw [← hqs]
    have hz :
        sumRange (fun t => periodicAutocorrelation a (t * d + s)) 0 (a.length / d) =
          sumRange (fun _ => (0 : Int)) 0 (a.length / d) := by
      apply sumRange_congr
      intro t ht
      simp only [Nat.zero_add]
      have hlt : t * d + s < a.length := by
        have h1 : (t + 1) * d ≤ (a.length / d) * d := Nat.mul_le_mul_right d (by omega)
        rw [hmd, Nat.add_mul, Nat.one_mul] at h1
        omega
      exact circulant_hadamard_periodic_zero h (by omega) hlt
    rw [hz, sumRange_const, Int.mul_zero]

/-- Cyclic rotation of `a` by `sh` positions (`(rotateList a sh)[i] = a[(i + sh) mod n]`). -/
def rotateList (a : List Int) (sh : Nat) : List Int :=
  (List.range a.length).map (fun i => a.getD ((i + sh) % a.length) 0)

theorem rotateList_length (a : List Int) (sh : Nat) :
    (rotateList a sh).length = a.length := by
  simp [rotateList]

theorem rotateList_getD (a : List Int) (sh : Nat) {i : Nat} (hi : i < a.length) :
    (rotateList a sh).getD i 0 = a.getD ((i + sh) % a.length) 0 := by
  simp [rotateList, List.getD_eq_getElem?_getD, hi]

theorem rotateList_pm_one {a : List Int} (ha : IsPmOneList a) (sh : Nat) :
    IsPmOneList (rotateList a sh) := by
  intro x hx
  unfold rotateList at hx
  rw [List.mem_map] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  rw [List.mem_range] at hi
  exact getD_pm_one ha (Nat.mod_lt _ (by omega))

theorem rotateList_periodic (a : List Int) (sh u : Nat) :
    periodicAutocorrelation (rotateList a sh) u = periodicAutocorrelation a u := by
  cases hn : a.length with
  | zero =>
    unfold periodicAutocorrelation
    rw [rotateList_length, hn]; rfl
  | succ m =>
    have hnpos : 0 < a.length := by omega
    unfold periodicAutocorrelation
    rw [rotateList_length]
    have hcongr :
        sumRange (fun i => (rotateList a sh).getD i 0 * (rotateList a sh).getD ((i + u) % a.length) 0)
          0 a.length =
        sumRange (fun i => a.getD (((i + sh % a.length) % a.length)) 0 *
          a.getD ((((i + sh % a.length) % a.length) + u) % a.length) 0) 0 a.length := by
      apply sumRange_congr
      intro i hi
      simp only [Nat.zero_add]
      rw [rotateList_getD a sh hi, rotateList_getD a sh (Nat.mod_lt _ hnpos)]
      have h1 : (i + sh) % a.length = (i + sh % a.length) % a.length := by
        rw [Nat.add_mod i (sh % a.length), Nat.mod_mod, ← Nat.add_mod]
      have h2 : ((i + u) % a.length + sh) % a.length =
          ((i + sh % a.length) % a.length + u) % a.length := by
        calc ((i + u) % a.length + sh) % a.length
            = (i + u + sh) % a.length := by
                rw [Nat.add_mod ((i + u) % a.length) sh, Nat.mod_mod, ← Nat.add_mod]
          _ = (i + sh + u) % a.length := by congr 1; omega
          _ = ((i + sh) % a.length + u) % a.length := by
                rw [Nat.add_mod ((i + sh) % a.length) u, Nat.mod_mod, ← Nat.add_mod]
          _ = ((i + sh % a.length) % a.length + u) % a.length := by rw [h1]
      rw [h1, h2]
    rw [hcongr]
    exact sumRange_cyclic_shift_fn
      (fun j => a.getD j 0 * a.getD ((j + u) % a.length) 0)
      a.length (sh % a.length) (Nat.le_of_lt (Nat.mod_lt sh hnpos))

theorem rotateList_circulant_hadamard {a : List Int} (h : IsIntCirculantHadamard a) (sh : Nat) :
    IsIntCirculantHadamard (rotateList a sh) := by
  refine ⟨rotateList_pm_one h.1 sh, ?_⟩
  intro i j hi hj
  rw [circulant_gram_eq_periodic (rotateList a sh) hi hj, rotateList_length] at ⊢
  rw [rotateList_periodic a sh]
  rw [rotateList_length] at hi hj
  rw [← circulant_gram_eq_periodic a hi hj]
  exact h.2 i j hi hj

/-- Pure algebraic parity lemma: 8 ternary values `y_0..y_7 ∈ {-1, 0, 1}` with `∑ y_r^2 = 4`
    and `R_1(y) = 0` cannot have all four antipodal products `y_r * y_{r+4} = 0`. -/
private theorem ternary8_pair_nonzero {y0 y1 y2 y3 y4 y5 y6 y7 : Int}
    (h0 : y0 = -1 ∨ y0 = 0 ∨ y0 = 1) (h1 : y1 = -1 ∨ y1 = 0 ∨ y1 = 1)
    (h2 : y2 = -1 ∨ y2 = 0 ∨ y2 = 1) (h3 : y3 = -1 ∨ y3 = 0 ∨ y3 = 1)
    (h4 : y4 = -1 ∨ y4 = 0 ∨ y4 = 1) (h5 : y5 = -1 ∨ y5 = 0 ∨ y5 = 1)
    (h6 : y6 = -1 ∨ y6 = 0 ∨ y6 = 1) (h7 : y7 = -1 ∨ y7 = 0 ∨ y7 = 1)
    (hsq : y0*y0 + y1*y1 + y2*y2 + y3*y3 + y4*y4 + y5*y5 + y6*y6 + y7*y7 = 4)
    (hr1 : y0*y1 + y1*y2 + y2*y3 + y3*y4 + y4*y5 + y5*y6 + y6*y7 + y7*y0 = 0) :
    ¬ (y0 * y4 = 0 ∧ y1 * y5 = 0 ∧ y2 * y6 = 0 ∧ y3 * y7 = 0) := by
  rintro ⟨hp0, hp1, hp2, hp3⟩
  have pair_le : ∀ u v : Int, (u = -1 ∨ u = 0 ∨ u = 1) → (v = -1 ∨ v = 0 ∨ v = 1) →
      u * v = 0 → u * u + v * v ≤ 1 := by
    intro u v hu hv hp
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> omega
  have hl0 := pair_le y0 y4 h0 h4 hp0
  have hl1 := pair_le y1 y5 h1 h5 hp1
  have hl2 := pair_le y2 y6 h2 h6 hp2
  have hl3 := pair_le y3 y7 h3 h7 hp3
  have he0 : y0*y0 + y4*y4 = 1 := by omega
  have he1 : y1*y1 + y5*y5 = 1 := by omega
  have he2 : y2*y2 + y6*y6 = 1 := by omega
  have he3 : y3*y3 + y7*y7 = 1 := by omega
  have mod2_pair : ∀ u v u' v' : Int,
      (u = -1 ∨ u = 0 ∨ u = 1) → (v = -1 ∨ v = 0 ∨ v = 1) →
      (u' = -1 ∨ u' = 0 ∨ u' = 1) → (v' = -1 ∨ v' = 0 ∨ v' = 1) →
      u*u + u'*u' = 1 → v*v + v'*v' = 1 →
      (u*v + u'*v' - (1 + u*u + v*v)) % 2 = 0 := by
    intro u v u' v' hu hv hu' hv' e1 e2
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl <;> omega
  have mod2_wrap : ∀ u v u' v' : Int,
      (u = -1 ∨ u = 0 ∨ u = 1) → (v = -1 ∨ v = 0 ∨ v = 1) →
      (u' = -1 ∨ u' = 0 ∨ u' = 1) → (v' = -1 ∨ v' = 0 ∨ v' = 1) →
      u*u + u'*u' = 1 → v*v + v'*v' = 1 →
      (u*v' + u'*v - (u*u + v*v)) % 2 = 0 := by
    intro u v u' v' hu hv hu' hv' e1 e2
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl <;> omega
  have hm0 := mod2_pair y0 y1 y4 y5 h0 h1 h4 h5 he0 he1
  have hm1 := mod2_pair y1 y2 y5 y6 h1 h2 h5 h6 he1 he2
  have hm2 := mod2_pair y2 y3 y6 y7 h2 h3 h6 h7 he2 he3
  have hm3 := mod2_wrap y3 y0 y7 y4 h3 h0 h7 h4 he3 he0
  omega

/-- Case A of order-16 impossibility: even indices periodic mod 8, odd indices anti-periodic mod 8. -/
private theorem order16_caseA_impossible {b : List Int} (hb : IsIntCirculantHadamard b)
    (hbn : b.length = 16)
    (h0 : b.getD 0 0 = b.getD 8 0) (h2 : b.getD 2 0 = b.getD 10 0)
    (h4 : b.getD 4 0 = b.getD 12 0) (h6 : b.getD 6 0 = b.getD 14 0)
    (h1 : b.getD 9 0 = - b.getD 1 0) (h3 : b.getD 11 0 = - b.getD 3 0)
    (h5 : b.getD 13 0 = - b.getD 5 0) (h7 : b.getD 15 0 = - b.getD 7 0)
    (hy2 : b.getD 0 0 * b.getD 2 0 + b.getD 2 0 * b.getD 4 0 +
           b.getD 4 0 * b.getD 6 0 + b.getD 6 0 * b.getD 0 0 = 0) : False := by
  have hr2 := circulant_hadamard_periodic_zero hb (u := 2) (by omega) (by omega)
  unfold periodicAutocorrelation at hr2
  rw [hbn] at hr2
  change 0 + b.getD 0 0 * b.getD 2 0 + b.getD 1 0 * b.getD 3 0 +
      b.getD 2 0 * b.getD 4 0 + b.getD 3 0 * b.getD 5 0 +
      b.getD 4 0 * b.getD 6 0 + b.getD 5 0 * b.getD 7 0 +
      b.getD 6 0 * b.getD 8 0 + b.getD 7 0 * b.getD 9 0 +
      b.getD 8 0 * b.getD 10 0 + b.getD 9 0 * b.getD 11 0 +
      b.getD 10 0 * b.getD 12 0 + b.getD 11 0 * b.getD 13 0 +
      b.getD 12 0 * b.getD 14 0 + b.getD 13 0 * b.getD 15 0 +
      b.getD 14 0 * b.getD 0 0 + b.getD 15 0 * b.getD 1 0 = 0 at hr2
  rw [← h0, ← h2, ← h4, ← h6, h1, h3, h5, h7] at hr2
  simp only [Int.mul_neg, Int.neg_mul, Int.neg_neg] at hr2
  have hb1 := getD_pm_one hb.1 (i := 1) (by omega)
  have hb3 := getD_pm_one hb.1 (i := 3) (by omega)
  have hb5 := getD_pm_one hb.1 (i := 5) (by omega)
  have hb7 := getD_pm_one hb.1 (i := 7) (by omega)
  rcases hb1 with hv1 | hv1 <;> rcases hb3 with hv3 | hv3 <;>
    rcases hb5 with hv5 | hv5 <;> rcases hb7 with hv7 | hv7 <;>
    rw [hv1, hv3, hv5, hv7] at hr2 <;> omega

/-- Case B of order-16 impossibility: indices `{0,1,4,5}` periodic mod 8, `{2,3,6,7}` anti-periodic mod 8. -/
private theorem order16_caseB_impossible {b : List Int} (hb : IsIntCirculantHadamard b)
    (hbn : b.length = 16)
    (h0 : b.getD 0 0 = b.getD 8 0) (h1 : b.getD 1 0 = b.getD 9 0)
    (h4 : b.getD 4 0 = b.getD 12 0) (h5 : b.getD 5 0 = b.getD 13 0)
    (h2 : b.getD 10 0 = - b.getD 2 0) (h3 : b.getD 11 0 = - b.getD 3 0)
    (h6 : b.getD 14 0 = - b.getD 6 0) (h7 : b.getD 15 0 = - b.getD 7 0)
    (hy1 : b.getD 0 0 * b.getD 1 0 + b.getD 4 0 * b.getD 5 0 = 0)
    (hy3 : b.getD 1 0 * b.getD 4 0 + b.getD 5 0 * b.getD 0 0 = 0) : False := by
  have hr1 := circulant_hadamard_periodic_zero hb (u := 1) (by omega) (by omega)
  have hr3 := circulant_hadamard_periodic_zero hb (u := 3) (by omega) (by omega)
  unfold periodicAutocorrelation at hr1 hr3
  rw [hbn] at hr1 hr3
  change 0 + b.getD 0 0 * b.getD 1 0 + b.getD 1 0 * b.getD 2 0 +
      b.getD 2 0 * b.getD 3 0 + b.getD 3 0 * b.getD 4 0 +
      b.getD 4 0 * b.getD 5 0 + b.getD 5 0 * b.getD 6 0 +
      b.getD 6 0 * b.getD 7 0 + b.getD 7 0 * b.getD 8 0 +
      b.getD 8 0 * b.getD 9 0 + b.getD 9 0 * b.getD 10 0 +
      b.getD 10 0 * b.getD 11 0 + b.getD 11 0 * b.getD 12 0 +
      b.getD 12 0 * b.getD 13 0 + b.getD 13 0 * b.getD 14 0 +
      b.getD 14 0 * b.getD 15 0 + b.getD 15 0 * b.getD 0 0 = 0 at hr1
  change 0 + b.getD 0 0 * b.getD 3 0 + b.getD 1 0 * b.getD 4 0 +
      b.getD 2 0 * b.getD 5 0 + b.getD 3 0 * b.getD 6 0 +
      b.getD 4 0 * b.getD 7 0 + b.getD 5 0 * b.getD 8 0 +
      b.getD 6 0 * b.getD 9 0 + b.getD 7 0 * b.getD 10 0 +
      b.getD 8 0 * b.getD 11 0 + b.getD 9 0 * b.getD 12 0 +
      b.getD 10 0 * b.getD 13 0 + b.getD 11 0 * b.getD 14 0 +
      b.getD 12 0 * b.getD 15 0 + b.getD 13 0 * b.getD 0 0 +
      b.getD 14 0 * b.getD 1 0 + b.getD 15 0 * b.getD 2 0 = 0 at hr3
  rw [← h0, ← h1, ← h4, ← h5, h2, h3, h6, h7] at hr1 hr3
  simp only [Int.mul_neg, Int.neg_mul, Int.neg_neg] at hr1 hr3
  have hb2 := getD_pm_one hb.1 (i := 2) (by omega)
  have hb3 := getD_pm_one hb.1 (i := 3) (by omega)
  have hb6 := getD_pm_one hb.1 (i := 6) (by omega)
  have hb7 := getD_pm_one hb.1 (i := 7) (by omega)
  rcases hb2 with hv2 | hv2 <;> rcases hb3 with hv3 | hv3 <;>
    rcases hb6 with hv6 | hv6 <;> rcases hb7 with hv7 | hv7 <;>
    rw [hv2, hv3, hv6, hv7] at hr1 hr3 <;> omega

/-- **Theorem T1h (`no_circulant_hadamard_of_order_16`):**
    Pure elementary algebraic proof (zero brute-force search, strictly `[propext, Quot.sound]`):
    no integer Circulant Hadamard matrix of order `16` exists. -/
theorem no_circulant_hadamard_of_order_16 {a : List Int} (h : IsIntCirculantHadamard a) :
    a.length ≠ 16 := by
  intro hn
  have hfold := circulant_hadamard_quotient_folding h (d := 8) (by omega) (by omega)
  have hf0 := hfold.1
  have hf1 := hfold.2 1 (by omega) (by omega)
  have hf2 := hfold.2 2 (by omega) (by omega)
  have hf3 := hfold.2 3 (by omega) (by omega)
  have hf4 := hfold.2 4 (by omega) (by omega)
  have hcos_eq : ∀ r : Nat, cosetSum a 8 r = a.getD r 0 + a.getD (r + 8) 0 := by
    intro r
    unfold cosetSum
    rw [hn]
    change 0 + a.getD (0 * 8 + r) 0 + a.getD ((0 + 1) * 8 + r) 0 = a.getD r 0 + a.getD (r + 8) 0
    simp only [Nat.zero_add, Nat.zero_mul, Nat.one_mul, Nat.add_comm 8 r]
    omega
  rw [hn] at hf0
  change 0 + cosetSum a 8 0 * cosetSum a 8 0 + cosetSum a 8 1 * cosetSum a 8 1 +
      cosetSum a 8 2 * cosetSum a 8 2 + cosetSum a 8 3 * cosetSum a 8 3 +
      cosetSum a 8 4 * cosetSum a 8 4 + cosetSum a 8 5 * cosetSum a 8 5 +
      cosetSum a 8 6 * cosetSum a 8 6 + cosetSum a 8 7 * cosetSum a 8 7 = (16 : Int) at hf0
  change 0 + cosetSum a 8 0 * cosetSum a 8 1 + cosetSum a 8 1 * cosetSum a 8 2 +
      cosetSum a 8 2 * cosetSum a 8 3 + cosetSum a 8 3 * cosetSum a 8 4 +
      cosetSum a 8 4 * cosetSum a 8 5 + cosetSum a 8 5 * cosetSum a 8 6 +
      cosetSum a 8 6 * cosetSum a 8 7 + cosetSum a 8 7 * cosetSum a 8 0 = 0 at hf1
  change 0 + cosetSum a 8 0 * cosetSum a 8 2 + cosetSum a 8 1 * cosetSum a 8 3 +
      cosetSum a 8 2 * cosetSum a 8 4 + cosetSum a 8 3 * cosetSum a 8 5 +
      cosetSum a 8 4 * cosetSum a 8 6 + cosetSum a 8 5 * cosetSum a 8 7 +
      cosetSum a 8 6 * cosetSum a 8 0 + cosetSum a 8 7 * cosetSum a 8 1 = 0 at hf2
  change 0 + cosetSum a 8 0 * cosetSum a 8 3 + cosetSum a 8 1 * cosetSum a 8 4 +
      cosetSum a 8 2 * cosetSum a 8 5 + cosetSum a 8 3 * cosetSum a 8 6 +
      cosetSum a 8 4 * cosetSum a 8 7 + cosetSum a 8 5 * cosetSum a 8 0 +
      cosetSum a 8 6 * cosetSum a 8 1 + cosetSum a 8 7 * cosetSum a 8 2 = 0 at hf3
  change 0 + cosetSum a 8 0 * cosetSum a 8 4 + cosetSum a 8 1 * cosetSum a 8 5 +
      cosetSum a 8 2 * cosetSum a 8 6 + cosetSum a 8 3 * cosetSum a 8 7 +
      cosetSum a 8 4 * cosetSum a 8 0 + cosetSum a 8 5 * cosetSum a 8 1 +
      cosetSum a 8 6 * cosetSum a 8 2 + cosetSum a 8 7 * cosetSum a 8 3 = 0 at hf4
  let y : Nat → Int := fun r => (a.getD r 0 + a.getD (r + 8) 0) / 2
  have hy_props : ∀ r : Nat, r < 8 →
      cosetSum a 8 r = 2 * y r ∧
      (y r = -1 ∨ y r = 0 ∨ y r = 1) ∧
      (y r = 0 → a.getD (r + 8) 0 = - a.getD r 0) ∧
      (y r ≠ 0 → a.getD r 0 = a.getD (r + 8) 0 ∧ y r = a.getD r 0) := by
    intro r hr
    rw [hcos_eq r]
    dsimp [y]
    rcases getD_pm_one h.1 (i := r) (by omega) with ha1 | ha1 <;>
      rcases getD_pm_one h.1 (i := r + 8) (by omega) with ha2 | ha2 <;>
      rw [ha1, ha2] <;>
      refine ⟨by decide, by decide, by decide, by decide⟩
  obtain ⟨hc0, ht0, hz0, hnz0⟩ := hy_props 0 (by omega)
  obtain ⟨hc1, ht1, hz1, hnz1⟩ := hy_props 1 (by omega)
  obtain ⟨hc2, ht2, hz2, hnz2⟩ := hy_props 2 (by omega)
  obtain ⟨hc3, ht3, hz3, hnz3⟩ := hy_props 3 (by omega)
  obtain ⟨hc4, ht4, hz4, hnz4⟩ := hy_props 4 (by omega)
  obtain ⟨hc5, ht5, hz5, hnz5⟩ := hy_props 5 (by omega)
  obtain ⟨hc6, ht6, hz6, hnz6⟩ := hy_props 6 (by omega)
  obtain ⟨hc7, ht7, hz7, hnz7⟩ := hy_props 7 (by omega)
  have h22 : ∀ u v : Int, (2 * u) * (2 * v) = 4 * (u * v) := by
    intro u v
    calc (2 * u) * (2 * v) = 2 * (u * (2 * v)) := Int.mul_assoc 2 u (2 * v)
      _ = 2 * (2 * (u * v)) := by rw [Int.mul_left_comm u 2 v]
      _ = (2 * 2) * (u * v) := (Int.mul_assoc 2 2 (u * v)).symm
      _ = 4 * (u * v) := rfl
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7] at hf0 hf1 hf2 hf3 hf4
  simp only [h22] at hf0 hf1 hf2 hf3 hf4
  have hsq : y 0 * y 0 + y 1 * y 1 + y 2 * y 2 + y 3 * y 3 +
             y 4 * y 4 + y 5 * y 5 + y 6 * y 6 + y 7 * y 7 = 4 := by omega
  have hr1 : y 0 * y 1 + y 1 * y 2 + y 2 * y 3 + y 3 * y 4 +
             y 4 * y 5 + y 5 * y 6 + y 6 * y 7 + y 7 * y 0 = 0 := by omega
  have hr2 : y 0 * y 2 + y 1 * y 3 + y 2 * y 4 + y 3 * y 5 +
             y 4 * y 6 + y 5 * y 7 + y 6 * y 0 + y 7 * y 1 = 0 := by omega
  have hr3 : y 0 * y 3 + y 1 * y 4 + y 2 * y 5 + y 3 * y 6 +
             y 4 * y 7 + y 5 * y 0 + y 6 * y 1 + y 7 * y 2 = 0 := by omega
  have hr4 : y 0 * y 4 + y 1 * y 5 + y 2 * y 6 + y 3 * y 7 = 0 := by
    rw [Int.mul_comm (y 4) (y 0), Int.mul_comm (y 5) (y 1),
        Int.mul_comm (y 6) (y 2), Int.mul_comm (y 7) (y 3)] at hf4
    omega
  have hnot_all_zero := ternary8_pair_nonzero ht0 ht1 ht2 ht3 ht4 ht5 ht6 ht7 hsq hr1
  have hpair_val : ∀ u v : Int, (u = -1 ∨ u = 0 ∨ u = 1) → (v = -1 ∨ v = 0 ∨ v = 1) →
      (u * v ≠ 0 → u * u + v * v = 2 ∧ u ≠ 0 ∧ v ≠ 0) ∧
      (u * v = -1 ∨ u * v = 0 ∨ u * v = 1) ∧
      (u * u + v * v = 0 → u = 0 ∧ v = 0) := by
    intro u v hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      refine ⟨by decide, by decide, by decide⟩
  obtain ⟨hp0_nz, hp0_v, hp0_z⟩ := hpair_val (y 0) (y 4) ht0 ht4
  obtain ⟨hp1_nz, hp1_v, hp1_z⟩ := hpair_val (y 1) (y 5) ht1 ht5
  obtain ⟨hp2_nz, hp2_v, hp2_z⟩ := hpair_val (y 2) (y 6) ht2 ht6
  obtain ⟨hp3_nz, hp3_v, hp3_z⟩ := hpair_val (y 3) (y 7) ht3 ht7
  have hrot : ∀ sh i : Nat, i < 16 → (rotateList a sh).getD i 0 = a.getD ((i + sh) % 16) 0 := by
    intro sh i hi
    rw [rotateList_getD a sh (by omega), hn]
  have hrun_caseA : ∀ sh : Nat,
      a.getD ((0 + sh) % 16) 0 = a.getD ((8 + sh) % 16) 0 →
      a.getD ((2 + sh) % 16) 0 = a.getD ((10 + sh) % 16) 0 →
      a.getD ((4 + sh) % 16) 0 = a.getD ((12 + sh) % 16) 0 →
      a.getD ((6 + sh) % 16) 0 = a.getD ((14 + sh) % 16) 0 →
      a.getD ((9 + sh) % 16) 0 = - a.getD ((1 + sh) % 16) 0 →
      a.getD ((11 + sh) % 16) 0 = - a.getD ((3 + sh) % 16) 0 →
      a.getD ((13 + sh) % 16) 0 = - a.getD ((5 + sh) % 16) 0 →
      a.getD ((15 + sh) % 16) 0 = - a.getD ((7 + sh) % 16) 0 →
      (a.getD ((0 + sh) % 16) 0 * a.getD ((2 + sh) % 16) 0 +
       a.getD ((2 + sh) % 16) 0 * a.getD ((4 + sh) % 16) 0 +
       a.getD ((4 + sh) % 16) 0 * a.getD ((6 + sh) % 16) 0 +
       a.getD ((6 + sh) % 16) 0 * a.getD ((0 + sh) % 16) 0 = 0) → False := by
    intro sh e0 e2 e4 e6 o1 o3 o5 o7 s2
    apply order16_caseA_impossible (rotateList_circulant_hadamard h sh) (by rw [rotateList_length, hn])
    all_goals repeat rw [hrot sh _ (by decide)]
    · exact e0
    · exact e2
    · exact e4
    · exact e6
    · exact o1
    · exact o3
    · exact o5
    · exact o7
    · exact s2
  have hrun_caseB : ∀ sh : Nat,
      a.getD ((0 + sh) % 16) 0 = a.getD ((8 + sh) % 16) 0 →
      a.getD ((1 + sh) % 16) 0 = a.getD ((9 + sh) % 16) 0 →
      a.getD ((4 + sh) % 16) 0 = a.getD ((12 + sh) % 16) 0 →
      a.getD ((5 + sh) % 16) 0 = a.getD ((13 + sh) % 16) 0 →
      a.getD ((10 + sh) % 16) 0 = - a.getD ((2 + sh) % 16) 0 →
      a.getD ((11 + sh) % 16) 0 = - a.getD ((3 + sh) % 16) 0 →
      a.getD ((14 + sh) % 16) 0 = - a.getD ((6 + sh) % 16) 0 →
      a.getD ((15 + sh) % 16) 0 = - a.getD ((7 + sh) % 16) 0 →
      a.getD ((0 + sh) % 16) 0 * a.getD ((1 + sh) % 16) 0 +
        a.getD ((4 + sh) % 16) 0 * a.getD ((5 + sh) % 16) 0 = 0 →
      a.getD ((1 + sh) % 16) 0 * a.getD ((4 + sh) % 16) 0 +
        a.getD ((5 + sh) % 16) 0 * a.getD ((0 + sh) % 16) 0 = 0 → False := by
    intro sh e0 e1 e4 e5 o2 o3 o6 o7 s1 s3
    apply order16_caseB_impossible (rotateList_circulant_hadamard h sh) (by rw [rotateList_length, hn])
    all_goals repeat rw [hrot sh _ (by decide)]
    · exact e0
    · exact e1
    · exact e4
    · exact e5
    · exact o2
    · exact o3
    · exact o6
    · exact o7
    · exact s1
    · exact s3
  -- Split on which two of the four antipodal pairs {0,4}, {1,5}, {2,6}, {3,7} are nonzero!
  have hsq_nonneg : ∀ u : Int, (u = -1 ∨ u = 0 ∨ u = 1) → 0 ≤ u * u := by
    intro u hu; rcases hu with rfl | rfl | rfl <;> omega
  have hnn0 := hsq_nonneg (y 0) ht0; have hnn1 := hsq_nonneg (y 1) ht1
  have hnn2 := hsq_nonneg (y 2) ht2; have hnn3 := hsq_nonneg (y 3) ht3
  have hnn4 := hsq_nonneg (y 4) ht4; have hnn5 := hsq_nonneg (y 5) ht5
  have hnn6 := hsq_nonneg (y 6) ht6; have hnn7 := hsq_nonneg (y 7) ht7
  rcases Decidable.em (y 0 * y 4 = 0) with h04z | h04nz
  · rcases Decidable.em (y 1 * y 5 = 0) with h15z | h15nz
    · rcases Decidable.em (y 2 * y 6 = 0) with h26z | h26nz
      · rcases Decidable.em (y 3 * y 7 = 0) with h37z | h37nz
        · exact hnot_all_zero ⟨h04z, h15z, h26z, h37z⟩
        · omega
      · -- Pairs {2,6} and {3,7} nonzero => rotate by 2 -> Case B
        have h37nz : y 3 * y 7 ≠ 0 := by omega
        obtain ⟨hs26, h2nz, h6nz⟩ := hp2_nz h26nz
        obtain ⟨hs37, h3nz, h7nz⟩ := hp3_nz h37nz
        obtain ⟨h0z, h4z⟩ := hp0_z (by omega)
        obtain ⟨h1z, h5z⟩ := hp1_z (by omega)
        have ⟨e2, hy2⟩ := hnz2 h2nz; have ⟨e3, hy3⟩ := hnz3 h3nz
        have ⟨e6, hy6⟩ := hnz6 h6nz; have ⟨e7, hy7⟩ := hnz7 h7nz
        have h0_neg : a.getD 8 0 = - a.getD 0 0 := hz0 h0z
        have h1_neg : a.getD 9 0 = - a.getD 1 0 := hz1 h1z
        have h4_neg : a.getD 12 0 = - a.getD 4 0 := hz4 h4z
        have h5_neg : a.getD 13 0 = - a.getD 5 0 := hz5 h5z
        rw [h0z, h1z, h4z, h5z] at hr1 hr3
        simp only [Int.zero_mul, Int.mul_zero, Int.zero_add, Int.add_zero] at hr1 hr3
        have hr1' : a.getD 2 0 * a.getD 3 0 + a.getD 6 0 * a.getD 7 0 = 0 := by
          rw [← hy2, ← hy3, ← hy6, ← hy7]; omega
        have hr3' : a.getD 3 0 * a.getD 6 0 + a.getD 7 0 * a.getD 2 0 = 0 := by
          rw [← hy2, ← hy3, ← hy6, ← hy7]; omega
        exact hrun_caseB 2 e2 e3 e6 e7 h4_neg h5_neg
          (by omega : a.getD 0 0 = - a.getD 8 0) (by omega : a.getD 1 0 = - a.getD 9 0) hr1' hr3'
    · rcases Decidable.em (y 2 * y 6 = 0) with h26z | h26nz
      · -- Pairs {1,5} and {3,7} nonzero => rotate by 1 -> Case A
        have h37nz : y 3 * y 7 ≠ 0 := by omega
        obtain ⟨hs15, h1nz, h5nz⟩ := hp1_nz h15nz
        obtain ⟨hs37, h3nz, h7nz⟩ := hp3_nz h37nz
        obtain ⟨h0z, h4z⟩ := hp0_z (by omega)
        obtain ⟨h2z, h6z⟩ := hp2_z (by omega)
        have ⟨e1, hy1⟩ := hnz1 h1nz; have ⟨e3, hy3⟩ := hnz3 h3nz
        have ⟨e5, hy5⟩ := hnz5 h5nz; have ⟨e7, hy7⟩ := hnz7 h7nz
        have h0_neg : a.getD 8 0 = - a.getD 0 0 := hz0 h0z
        have h2_neg : a.getD 10 0 = - a.getD 2 0 := hz2 h2z
        have h4_neg : a.getD 12 0 = - a.getD 4 0 := hz4 h4z
        have h6_neg : a.getD 14 0 = - a.getD 6 0 := hz6 h6z
        rw [h0z, h2z, h4z, h6z] at hr2
        simp only [Int.mul_zero, Int.zero_add, Int.add_zero] at hr2
        have hr2' : a.getD 1 0 * a.getD 3 0 + a.getD 3 0 * a.getD 5 0 +
                    a.getD 5 0 * a.getD 7 0 + a.getD 7 0 * a.getD 1 0 = 0 := by
          rw [← hy1, ← hy3, ← hy5, ← hy7]; omega
        exact hrun_caseA 1 e1 e3 e5 e7 h2_neg h4_neg h6_neg
          (by omega : a.getD 0 0 = - a.getD 8 0) hr2'
      · -- Pairs {1,5} and {2,6} nonzero => rotate by 1 -> Case B
        obtain ⟨hs15, h1nz, h5nz⟩ := hp1_nz h15nz
        obtain ⟨hs26, h2nz, h6nz⟩ := hp2_nz h26nz
        obtain ⟨h0z, h4z⟩ := hp0_z (by omega)
        obtain ⟨h3z, h7z⟩ := hp3_z (by omega)
        have ⟨e1, hy1⟩ := hnz1 h1nz; have ⟨e2, hy2⟩ := hnz2 h2nz
        have ⟨e5, hy5⟩ := hnz5 h5nz; have ⟨e6, hy6⟩ := hnz6 h6nz
        have h0_neg : a.getD 8 0 = - a.getD 0 0 := hz0 h0z
        have h3_neg : a.getD 11 0 = - a.getD 3 0 := hz3 h3z
        have h4_neg : a.getD 12 0 = - a.getD 4 0 := hz4 h4z
        have h7_neg : a.getD 15 0 = - a.getD 7 0 := hz7 h7z
        rw [h0z, h3z, h4z, h7z] at hr1 hr3
        simp only [Int.zero_mul, Int.mul_zero, Int.zero_add, Int.add_zero] at hr1 hr3
        have hr1' : a.getD 1 0 * a.getD 2 0 + a.getD 5 0 * a.getD 6 0 = 0 := by
          rw [← hy1, ← hy2, ← hy5, ← hy6]; omega
        have hr3' : a.getD 2 0 * a.getD 5 0 + a.getD 6 0 * a.getD 1 0 = 0 := by
          rw [← hy1, ← hy2, ← hy5, ← hy6]; omega
        exact hrun_caseB 1 e1 e2 e5 e6 h3_neg h4_neg h7_neg
          (by omega : a.getD 0 0 = - a.getD 8 0) hr1' hr3'
  · rcases Decidable.em (y 1 * y 5 = 0) with h15z | h15nz
    · rcases Decidable.em (y 2 * y 6 = 0) with h26z | h26nz
      · -- Pairs {0,4} and {3,7} nonzero => rotate by 3 -> Case B
        have h37nz : y 3 * y 7 ≠ 0 := by omega
        obtain ⟨hs04, h0nz, h4nz⟩ := hp0_nz h04nz
        obtain ⟨hs37, h3nz, h7nz⟩ := hp3_nz h37nz
        obtain ⟨h1z, h5z⟩ := hp1_z (by omega)
        obtain ⟨h2z, h6z⟩ := hp2_z (by omega)
        have ⟨e0, hy0⟩ := hnz0 h0nz; have ⟨e3, hy3⟩ := hnz3 h3nz
        have ⟨e4, hy4⟩ := hnz4 h4nz; have ⟨e7, hy7⟩ := hnz7 h7nz
        have h1_neg : a.getD 9 0 = - a.getD 1 0 := hz1 h1z
        have h2_neg : a.getD 10 0 = - a.getD 2 0 := hz2 h2z
        have h5_neg : a.getD 13 0 = - a.getD 5 0 := hz5 h5z
        have h6_neg : a.getD 14 0 = - a.getD 6 0 := hz6 h6z
        rw [h1z, h2z, h5z, h6z] at hr1 hr3
        simp only [Int.zero_mul, Int.mul_zero, Int.zero_add, Int.add_zero] at hr1 hr3
        have hr1' : a.getD 3 0 * a.getD 4 0 + a.getD 7 0 * a.getD 8 0 = 0 := by
          rw [← e0, ← hy0, ← hy3, ← hy4, ← hy7]; omega
        have hr3' : a.getD 4 0 * a.getD 7 0 + a.getD 8 0 * a.getD 3 0 = 0 := by
          rw [← e0, ← hy0, ← hy3, ← hy4, ← hy7]; omega
        exact hrun_caseB 3 e3 e4 e7 e0.symm h5_neg h6_neg
          (by omega : a.getD 1 0 = - a.getD 9 0) (by omega : a.getD 2 0 = - a.getD 10 0) hr1' hr3'
      · -- Pairs {0,4} and {2,6} nonzero => rotate by 0 -> Case A
        obtain ⟨hs04, h0nz, h4nz⟩ := hp0_nz h04nz
        obtain ⟨hs26, h2nz, h6nz⟩ := hp2_nz h26nz
        obtain ⟨h1z, h5z⟩ := hp1_z (by omega)
        obtain ⟨h3z, h7z⟩ := hp3_z (by omega)
        have ⟨e0, hy0⟩ := hnz0 h0nz; have ⟨e2, hy2⟩ := hnz2 h2nz
        have ⟨e4, hy4⟩ := hnz4 h4nz; have ⟨e6, hy6⟩ := hnz6 h6nz
        have h1_neg : a.getD 9 0 = - a.getD 1 0 := hz1 h1z
        have h3_neg : a.getD 11 0 = - a.getD 3 0 := hz3 h3z
        have h5_neg : a.getD 13 0 = - a.getD 5 0 := hz5 h5z
        have h7_neg : a.getD 15 0 = - a.getD 7 0 := hz7 h7z
        rw [h1z, h3z, h5z, h7z] at hr2
        simp only [Int.mul_zero, Int.add_zero] at hr2
        have hr2' : a.getD 0 0 * a.getD 2 0 + a.getD 2 0 * a.getD 4 0 +
                    a.getD 4 0 * a.getD 6 0 + a.getD 6 0 * a.getD 0 0 = 0 := by
          rw [← hy0, ← hy2, ← hy4, ← hy6]; omega
        exact order16_caseA_impossible h hn e0 e2 e4 e6 h1_neg h3_neg h5_neg h7_neg hr2'
    · -- Pairs {0,4} and {1,5} nonzero => rotate by 0 -> Case B
      obtain ⟨hs04, h0nz, h4nz⟩ := hp0_nz h04nz
      obtain ⟨hs15, h1nz, h5nz⟩ := hp1_nz h15nz
      obtain ⟨h2z, h6z⟩ := hp2_z (by omega)
      obtain ⟨h3z, h7z⟩ := hp3_z (by omega)
      have ⟨e0, hy0⟩ := hnz0 h0nz; have ⟨e1, hy1⟩ := hnz1 h1nz
      have ⟨e4, hy4⟩ := hnz4 h4nz; have ⟨e5, hy5⟩ := hnz5 h5nz
      have h2_neg := hz2 h2z; have h3_neg := hz3 h3z
      have h6_neg := hz6 h6z; have h7_neg := hz7 h7z
      rw [h2z, h3z, h6z, h7z] at hr1 hr3
      simp only [Int.zero_mul, Int.mul_zero, Int.zero_add, Int.add_zero] at hr1 hr3
      have hr1' : a.getD 0 0 * a.getD 1 0 + a.getD 4 0 * a.getD 5 0 = 0 := by
        rw [← hy0, ← hy1, ← hy4, ← hy5]; omega
      have hr3' : a.getD 1 0 * a.getD 4 0 + a.getD 5 0 * a.getD 0 0 = 0 := by
        rw [← hy0, ← hy1, ← hy4, ← hy5]; omega
      exact order16_caseB_impossible h hn e0 e1 e4 e5 h2_neg h3_neg h6_neg h7_neg hr1' hr3'

end BarkerFrontier
