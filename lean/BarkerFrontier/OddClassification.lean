module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import BarkerFrontier.OddSymmetry

/-!
# Pillar 2 (Part 2): Complete Odd-Length Barker Classification
(Turyn & Storer 1961; Schmidt & Willms 2015/2016)

Proves in pure zero-Mathlib Lean 4.35.0 (strictly constructive axioms `[propext, Quot.sound]`):
- Run-endpoint decomposition `0 = s_0 < s_1 < ... < s_e` where `s_1 ∣ s_j` for `j < e` and `s_1 ∤ s_e`.
- `T2d` (`odd_run_lower_bound`, Schmidt–Willms Lemma 3): `s_1` and `s_e` are odd, `3 ≤ s_1`,
  and `2 * s_e - 3 ≤ n` (proved via exact involution half-counting + 3-spacing bound).
- `T2e` (`odd_run_upper_bound`, Schmidt–Willms Lemma 4): `n ≤ s_1 + s_e + 1`
  (proved via the exact one-step telescoping identity `H(k+1) - H(k)`).
- `T2f` (`odd_barker_classification`): Every odd-length Barker sequence has
  `a.length ∈ {1, 3, 5, 7, 11, 13}` and in particular `a.length ≤ 13`.
-/

@[expose] public section

namespace BarkerFrontier

/-! ### Computable run-boundary scanner (zero `Classical.choice`) -/

/-- First index `≥ i` (within `fuel` steps) where `a.getD idx 0 ≠ v`, else `i + fuel`. -/
def firstDiff (a : List Int) (v : Int) : Nat → Nat → Nat
  | i, 0 => i
  | i, fuel + 1 =>
    if a.getD i 0 ≠ v then i else firstDiff a v (i + 1) fuel

theorem firstDiff_zero (a : List Int) (v : Int) (i : Nat) :
    firstDiff a v i 0 = i := rfl

theorem firstDiff_succ (a : List Int) (v : Int) (i fuel : Nat) :
    firstDiff a v i (fuel + 1) =
      if a.getD i 0 ≠ v then i else firstDiff a v (i + 1) fuel := rfl

theorem firstDiff_ge (a : List Int) (v : Int) (i fuel : Nat) :
    i ≤ firstDiff a v i fuel := by
  induction fuel generalizing i with
  | zero => exact Nat.le_refl _
  | succ f ih =>
    rw [firstDiff_succ]
    split
    · exact Nat.le_refl _
    · have := ih (i + 1); omega

theorem firstDiff_le (a : List Int) (v : Int) (i fuel : Nat) :
    firstDiff a v i fuel ≤ i + fuel := by
  induction fuel generalizing i with
  | zero => simp [firstDiff_zero]
  | succ f ih =>
    rw [firstDiff_succ]
    split
    · omega
    · have := ih (i + 1); omega

theorem firstDiff_eq_v {a : List Int} {v : Int} {i fuel : Nat} :
    ∀ k : Nat, i ≤ k → k < firstDiff a v i fuel → a.getD k 0 = v := by
  induction fuel generalizing i with
  | zero =>
    intro k h1 h2
    rw [firstDiff_zero] at h2
    omega
  | succ f ih =>
    intro k h1 h2
    rw [firstDiff_succ] at h2
    split at h2
    · omega
    · rename_i hnot
      by_cases hki : k = i
      · subst hki
        exact Decidable.byContradiction hnot
      · exact ih k (by omega) h2

theorem firstDiff_ne_of_lt {a : List Int} {v : Int} {i fuel : Nat}
    (hlt : firstDiff a v i fuel < i + fuel) :
    a.getD (firstDiff a v i fuel) 0 ≠ v := by
  induction fuel generalizing i with
  | zero =>
    rw [firstDiff_zero] at hlt
    omega
  | succ f ih =>
    rw [firstDiff_succ] at hlt ⊢
    split at hlt
    · rename_i hne
      split
      · exact hne
      · rename_i hnot; exact absurd hne hnot
    · rename_i hnot
      split
      · rename_i hne; exact absurd hne hnot
      · exact ih (by omega)

/-- If some index `t ∈ [i, i + fuel)` differs from `v`, then `firstDiff a v i fuel ≤ t`. -/
theorem firstDiff_le_witness {a : List Int} {v : Int} {i fuel t : Nat}
    (h1 : i ≤ t) (h2 : t < i + fuel) (hne : a.getD t 0 ≠ v) :
    firstDiff a v i fuel ≤ t := by
  induction fuel generalizing i with
  | zero => omega
  | succ f ih =>
    rw [firstDiff_succ]
    split
    · exact h1
    · rename_i hnot
      have hti : i < t := by
        by_cases heq : t = i
        · subst heq; exact absurd hne hnot
        · omega
      exact ih (by omega) (by omega)

/-- `j`-th run endpoint `s_j` of a list `a` (`s_0 = 0`, `s_{j+1}` = end of run starting at `s_j`). -/
def runEnd (a : List Int) : Nat → Nat
  | 0 => 0
  | j + 1 =>
    if runEnd a j < a.length then
      firstDiff a (a.getD (runEnd a j) 0) (runEnd a j) (a.length - runEnd a j)
    else
      a.length

theorem runEnd_zero (a : List Int) : runEnd a 0 = 0 := rfl

theorem runEnd_succ (a : List Int) (j : Nat) :
    runEnd a (j + 1) =
      if runEnd a j < a.length then
        firstDiff a (a.getD (runEnd a j) 0) (runEnd a j) (a.length - runEnd a j)
      else
        a.length := rfl

theorem runEnd_le_len (a : List Int) (j : Nat) : runEnd a j ≤ a.length := by
  cases j with
  | zero => exact Nat.zero_le _
  | succ k =>
    rw [runEnd_succ]
    split
    · have := firstDiff_le a (a.getD (runEnd a k) 0) (runEnd a k) (a.length - runEnd a k)
      omega
    · exact Nat.le_refl _

theorem runEnd_strict_mono {a : List Int} {j : Nat} (hlt : runEnd a j < a.length) :
    runEnd a j < runEnd a (j + 1) := by
  rw [runEnd_succ]
  split
  · cases hdiff : a.length - runEnd a j with
    | zero => omega
    | succ f =>
      rw [firstDiff_succ]
      split
      · rename_i hne; exact absurd rfl hne
      · have := firstDiff_ge a (a.getD (runEnd a j) 0) (runEnd a j + 1) f
        omega
  · rename_i hnot; exact absurd hlt hnot

theorem runEnd_step_le (a : List Int) (j : Nat) : runEnd a j ≤ runEnd a (j + 1) := by
  by_cases hj : runEnd a j < a.length
  · have := runEnd_strict_mono hj; omega
  · have hle := runEnd_le_len a j
    rw [runEnd_succ]
    split
    · rename_i hlt; exact absurd hlt hj
    · exact hle

theorem runEnd_mono (a : List Int) {u v : Nat} (h : u ≤ v) : runEnd a u ≤ runEnd a v := by
  have haux : ∀ d : Nat, runEnd a u ≤ runEnd a (u + d) := by
    intro d
    induction d with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      have hstep := runEnd_step_le a (u + k)
      have heq : u + (k + 1) = (u + k) + 1 := by omega
      rw [heq]
      exact Nat.le_trans ih hstep
  have hv : v = u + (v - u) := by omega
  rw [hv]
  exact haux (v - u)

theorem runEnd_const {a : List Int} (j : Nat) {k : Nat}
    (h1 : runEnd a j ≤ k) (h2 : k < runEnd a (j + 1)) :
    a.getD k 0 = a.getD (runEnd a j) 0 := by
  rw [runEnd_succ] at h2
  split at h2
  · exact firstDiff_eq_v k h1 h2
  · have := runEnd_le_len a j; omega

theorem runEnd_boundary_ne {a : List Int} {j : Nat}
    (hlt : runEnd a (j + 1) < a.length) :
    a.getD (runEnd a (j + 1)) 0 ≠ a.getD (runEnd a j) 0 := by
  have hj : runEnd a j < a.length := by
    have hle := runEnd_le_len a j
    by_cases heq : runEnd a j < a.length
    · exact heq
    · rw [runEnd_succ] at hlt
      split at hlt
      · rename_i hc; exact absurd hc heq
      · omega
  rw [runEnd_succ] at hlt ⊢
  split at hlt
  · split
    · exact firstDiff_ne_of_lt (a := a) (v := a.getD (runEnd a j) 0)
        (i := runEnd a j) (fuel := a.length - runEnd a j) (by omega)
    · rename_i hnot; exact absurd hj hnot
  · rename_i hnot; exact absurd hj hnot

/-- On a `±1` list starting with `a[0] = 1`, the `j`-th run has value `altSign j`. -/
theorem runEnd_start_val {a : List Int} (ha : IsPmOneList a) (h0 : a.getD 0 0 = 1) :
    ∀ j : Nat, runEnd a j < a.length → a.getD (runEnd a j) 0 = altSign j := by
  intro j
  induction j with
  | zero =>
    intro _
    exact h0
  | succ k ih =>
    intro hlt
    have hk : runEnd a k < a.length := by
      have hle := runEnd_step_le a k
      omega
    have hprev := ih hk
    have hne := runEnd_boundary_ne hlt
    rw [hprev] at hne
    have hpm := getD_pm_one ha hlt
    rw [altSign_succ]
    rcases altSign_pm_one k with hs | hs <;> rw [hs] at hne ⊢ <;> rcases hpm with hv | hv <;> omega

theorem runEnd_val_in_run {a : List Int} (ha : IsPmOneList a) (h0 : a.getD 0 0 = 1)
    (j : Nat) {k : Nat} (h1 : runEnd a j ≤ k) (h2 : k < runEnd a (j + 1)) :
    a.getD k 0 = altSign j := by
  have hj : runEnd a j < a.length := by
    have := runEnd_le_len a (j + 1); omega
  rw [runEnd_const j h1 h2, runEnd_start_val ha h0 j hj]

/-- Convenience specialization for the initial `+1` run `[0, runEnd a 1)`. -/
theorem first_run_val {a : List Int} (ha : IsPmOneList a) (h0 : a.getD 0 0 = 1)
    {k : Nat} (hk : k < runEnd a 1) :
    a.getD k 0 = 1 :=
  runEnd_val_in_run ha h0 0 (Nat.zero_le k) hk

/-- Every sign change `a[i] ≠ a[i+1]` inside `[0, runEnd a e - 1)` is `runEnd a t - 1`
    for some `1 ≤ t < e`. -/
theorem sign_change_is_runEnd {a : List Int} :
    ∀ (e i : Nat), i + 1 < runEnd a e → a.getD i 0 ≠ a.getD (i + 1) 0 →
      ∃ t : Nat, 1 ≤ t ∧ t < e ∧ i + 1 = runEnd a t := by
  intro e
  induction e with
  | zero =>
    intro i hi; rw [runEnd_zero] at hi; exfalso; omega
  | succ m ih =>
    intro i hi hne
    by_cases hlt : i + 1 < runEnd a m
    · obtain ⟨t, h1, h2, h3⟩ := ih i hlt hne
      exact ⟨t, h1, by omega, h3⟩
    · by_cases heq : i + 1 = runEnd a m
      · refine ⟨m, ?_, by omega, heq⟩
        by_cases hm0 : m = 0
        · subst hm0; rw [runEnd_zero] at heq; omega
        · omega
      · have h1 := runEnd_const (a := a) m (k := i) (by omega) (by omega)
        have h2 := runEnd_const (a := a) m (k := i + 1) (by omega) hi
        exact absurd (h1.trans h2.symm) hne

/-- Sign-change adjacency relation from `odd_skew_symmetry`:
    `a[i] * a[i+1] = - (a[n - 2 - i] * a[n - 1 - i])`. -/
theorem odd_adj_skew {a : List Int} (ha : IsBarkerSequence a) (hodd : a.length % 2 = 1)
    {i : Nat} (hi : i + 1 < a.length) :
    a.getD i 0 * a.getD (i + 1) 0 =
      - (a.getD (a.length - 2 - i) 0 * a.getD (a.length - 1 - i) 0) := by
  have h1 := odd_skew_symmetry ha hodd (k := i) (by omega)
  have h2 := odd_skew_symmetry ha hodd (k := i + 1) hi
  have hmul :
      (a.getD i 0 * a.getD (a.length - 1 - i) 0) *
        (a.getD (i + 1) 0 * a.getD (a.length - 1 - (i + 1)) 0) =
      altSign ((a.length - 1) / 2 + i) * altSign ((a.length - 1) / 2 + (i + 1)) := by
    rw [h1, h2]
  have hrhs : altSign ((a.length - 1) / 2 + i) * altSign ((a.length - 1) / 2 + (i + 1)) = -1 := by
    have hidx : (a.length - 1) / 2 + (i + 1) = ((a.length - 1) / 2 + i) + 1 := by omega
    rw [hidx, altSign_succ, Int.mul_neg, altSign_sq]
  rw [hrhs] at hmul
  have hsub : a.length - 1 - (i + 1) = a.length - 2 - i := by omega
  rw [hsub] at hmul
  have hpm1 := pm_one_mul (getD_pm_one ha.1 (i := i) (by omega)) (getD_pm_one ha.1 (i := i + 1) hi)
  have hpm2 := pm_one_mul (getD_pm_one ha.1 (i := a.length - 2 - i) (by omega))
    (getD_pm_one ha.1 (i := a.length - 1 - i) (by omega))
  have hprod : (a.getD i 0 * a.getD (i + 1) 0) *
      (a.getD (a.length - 2 - i) 0 * a.getD (a.length - 1 - i) 0) = -1 := by
    rw [← hmul]
    rw [Int.mul_assoc (a.getD i 0), Int.mul_comm (a.getD (a.length - 2 - i) 0),
        Int.mul_left_comm (a.getD (i + 1) 0), ← Int.mul_assoc (a.getD i 0)]
  rcases hpm1 with h1v | h1v <;> rcases hpm2 with h2v | h2v <;> rw [h1v, h2v] at hprod ⊢ <;> omega

theorem adj_ne_iff_mul_neg_one {a : List Int} (ha : IsPmOneList a) {i : Nat} (hi : i + 1 < a.length) :
    a.getD i 0 ≠ a.getD (i + 1) 0 ↔ a.getD i 0 * a.getD (i + 1) 0 = -1 := by
  rcases getD_pm_one ha (i := i) (by omega) with h1 | h1 <;>
    rcases getD_pm_one ha (i := i + 1) hi with h2 | h2 <;>
    rw [h1, h2] <;> decide

theorem adj_eq_iff_mul_one {a : List Int} (ha : IsPmOneList a) {i : Nat} (hi : i + 1 < a.length) :
    a.getD i 0 = a.getD (i + 1) 0 ↔ a.getD i 0 * a.getD (i + 1) 0 = 1 := by
  rcases getD_pm_one ha (i := i) (by omega) with h1 | h1 <;>
    rcases getD_pm_one ha (i := i + 1) hi with h2 | h2 <;>
    rw [h1, h2] <;> decide

/-! ### Involution half-counting & 3-spacing bound (Lemma 3) -/

/-- Count of sign changes `a[i] ≠ a[i+1]` for `i ∈ [lo, lo + len)`. -/
def changeCount (a : List Int) (lo : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 => changeCount a lo len + if a.getD (lo + len) 0 ≠ a.getD (lo + len + 1) 0 then 1 else 0

theorem changeCount_zero (a : List Int) (lo : Nat) : changeCount a lo 0 = 0 := rfl

theorem changeCount_succ (a : List Int) (lo len : Nat) :
    changeCount a lo (len + 1) =
      changeCount a lo len + if a.getD (lo + len) 0 ≠ a.getD (lo + len + 1) 0 then 1 else 0 := rfl

theorem changeCount_succ_left (a : List Int) (lo len : Nat) :
    changeCount a lo (len + 1) =
      (if a.getD lo 0 ≠ a.getD (lo + 1) 0 then 1 else 0) + changeCount a (lo + 1) len := by
  induction len with
  | zero =>
    rw [changeCount_succ, changeCount_zero, changeCount_zero]
    simp only [Nat.add_zero, Nat.zero_add]
  | succ k ih =>
    rw [changeCount_succ, ih, changeCount_succ]
    have h1 : lo + (k + 1) = lo + 1 + k := by omega
    rw [h1]
    omega

/-- **Lemma 3A (Involution Half-Count):**
    On any symmetric interval `[lo, lo + 2k)` centered at `(n - 2) / 2`
    (i.e. `2 * lo + 2 * k = n - 1`), exactly `k` indices are sign changes. -/
theorem changeCount_symmetric_eq_half {a : List Int} (ha : IsBarkerSequence a)
    (hodd : a.length % 2 = 1) :
    ∀ (k lo : Nat), 2 * lo + 2 * k = a.length - 1 → changeCount a lo (2 * k) = k := by
  intro k
  induction k with
  | zero =>
    intro lo _; rfl
  | succ m ih =>
    intro lo hsym
    have hstep : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [hstep, changeCount_succ, changeCount_succ_left]
    have hmid := ih (lo + 1) (by omega)
    rw [hmid]
    have hhi : lo + (2 * m + 1) = a.length - 2 - lo := by omega
    have hsk := odd_adj_skew ha hodd (i := lo) (by omega)
    rw [hhi]
    have h1eq : a.length - 2 - lo + 1 = a.length - 1 - lo := by omega
    have hlt_hi : a.length - 2 - lo + 1 < a.length := by omega
    have hlt_lo : lo + 1 < a.length := by omega
    have hlt_lo1 : lo + 1 < a.length := hlt_lo
    rw [h1eq]
    rcases Decidable.em (a.getD lo 0 = a.getD (lo + 1) 0) with hceq | hc
    · have hm1 : a.getD lo 0 * a.getD (lo + 1) 0 = 1 := by
        rw [hceq]; exact pm_one_sq (getD_pm_one ha.1 hlt_lo1)
      have hm2 : a.getD (a.length - 2 - lo) 0 * a.getD (a.length - 1 - lo) 0 = -1 := by omega
      have hne2 := adj_ne_iff_mul_neg_one ha.1 (i := a.length - 2 - lo) hlt_hi
      rw [h1eq] at hne2
      have hc2 : a.getD (a.length - 2 - lo) 0 ≠ a.getD (a.length - 1 - lo) 0 := hne2.mpr hm2
      have hif1 : (if a.getD lo 0 ≠ a.getD (lo + 1) 0 then 1 else 0) = 0 := by
        split
        · rename_i h; exact absurd hceq h
        · rfl
      have hif2 : (if a.getD (a.length - 2 - lo) 0 ≠ a.getD (a.length - 1 - lo) 0 then 1 else 0) = 1 := by
        split
        · rfl
        · rename_i h; exact absurd hc2 h
      rw [hif1, hif2]; omega
    · have hm1 : a.getD lo 0 * a.getD (lo + 1) 0 = -1 :=
        (adj_ne_iff_mul_neg_one ha.1 (i := lo) hlt_lo).mp hc
      have hm2 : a.getD (a.length - 2 - lo) 0 * a.getD (a.length - 1 - lo) 0 = 1 := by omega
      have hne2 := adj_ne_iff_mul_neg_one ha.1 (i := a.length - 2 - lo) hlt_hi
      rw [h1eq] at hne2
      have hnot : ¬(a.getD (a.length - 2 - lo) 0 ≠ a.getD (a.length - 1 - lo) 0) := by
        intro hc2; have hneg := hne2.mp hc2; rw [hm2] at hneg; exact absurd hneg (by decide)
      have hif1 : (if a.getD lo 0 ≠ a.getD (lo + 1) 0 then 1 else 0) = 1 := by
        split
        · rfl
        · rename_i h; exact absurd hc h
      have hif2 : (if a.getD (a.length - 2 - lo) 0 ≠ a.getD (a.length - 1 - lo) 0 then 1 else 0) = 0 := by
        split
        · rename_i h; exact absurd h hnot
        · rfl
      rw [hif1, hif2]; omega

/-- **Lemma 3B (3-Spacing Upper Bound):**
    If any two distinct sign changes inside `[lo, lo + len)` are at distance `≥ 3`,
    then `3 * changeCount a lo len ≤ len + 2`. -/
theorem changeCount_spaced_bound (a : List Int) :
    ∀ (len lo : Nat),
      (∀ x y : Nat, lo ≤ x → x < y → y < lo + len →
        a.getD x 0 ≠ a.getD (x + 1) 0 → a.getD y 0 ≠ a.getD (y + 1) 0 → x + 3 ≤ y) →
      3 * changeCount a lo len ≤ len + 2 := by
  intro len
  suffices hstrong : ∀ m : Nat, ∀ l : Nat, l ≤ m → ∀ lo : Nat,
      (∀ x y : Nat, lo ≤ x → x < y → y < lo + l →
        a.getD x 0 ≠ a.getD (x + 1) 0 → a.getD y 0 ≠ a.getD (y + 1) 0 → x + 3 ≤ y) →
      3 * changeCount a lo l ≤ l + 2 by
    exact fun lo hsp => hstrong len len (Nat.le_refl _) lo hsp
  intro m
  induction m with
  | zero =>
    intro l hl lo _
    have hl0 : l = 0 := by omega
    subst hl0; rw [changeCount_zero]; omega
  | succ k ih =>
    intro l hl lo hsp
    cases l with
    | zero => rw [changeCount_zero]; omega
    | succ r =>
      rw [changeCount_succ_left]
      split
      · rename_i hc
        cases r with
        | zero => rw [changeCount_zero]; omega
        | succ r1 =>
          rw [changeCount_succ_left]
          split
          · rename_i h1
            have := hsp lo (lo + 1) (by omega) (by omega) (by omega) hc h1
            omega
          · cases r1 with
            | zero => rw [changeCount_zero]; omega
            | succ r2 =>
              rw [changeCount_succ_left]
              split
              · rename_i h2
                have heq2 : lo + 1 + 1 = lo + 2 := by omega
                have h2' : a.getD (lo + 2) 0 ≠ a.getD (lo + 2 + 1) 0 := by
                  rw [← heq2]; exact h2
                have := hsp lo (lo + 2) (by omega) (by omega) (by omega) hc h2'
                omega
              · have hsub := ih r2 (by omega) (lo + 3) (fun x y h1 h2 h3 hx hy =>
                  hsp x y (by omega) h2 (by omega) hx hy)
                have heq3 : lo + 1 + 1 + 1 = lo + 3 := by omega
                rw [heq3]
                omega
      · have hsub := ih r (by omega) (lo + 1) (fun x y h1 h2 h3 hx hy =>
          hsp x y (by omega) h2 (by omega) hx hy)
        omega

/-- First run length `s1 := runEnd a 1` satisfies `3 ≤ s1`, `s1 % 2 = 1`, `2 * s1 - 1 ≤ n`. -/
theorem first_run_odd_ge_three {a : List Int} (ha : IsBarkerSequence a) (hodd : a.length % 2 = 1)
    (hn5 : 5 < a.length) (h0 : a.getD 0 0 = 1) (h1 : a.getD 1 0 = 1) :
    3 ≤ runEnd a 1 ∧ runEnd a 1 % 2 = 1 ∧ 2 * runEnd a 1 - 1 ≤ a.length := by
  have hdiff_end : a.getD (a.length - 2) 0 ≠ a.getD (a.length - 1) 0 := by
    have hsk := odd_adj_skew ha hodd (i := 0) (by omega)
    rw [h0, h1] at hsk
    have hsub0 : a.length - 2 - 0 = a.length - 2 := by omega
    have hsub1 : a.length - 1 - 0 = a.length - 1 := by omega
    rw [hsub0, hsub1] at hsk
    have hplus : a.length - 2 + 1 = a.length - 1 := by omega
    have hneg : a.getD (a.length - 2) 0 * a.getD (a.length - 1) 0 = -1 := by omega
    have hne := adj_ne_iff_mul_neg_one ha.1 (i := a.length - 2) (by omega)
    rw [hplus] at hne
    exact hne.mpr hneg
  have hs1_lt : runEnd a 1 < a.length := by
    rw [runEnd_succ]
    have h0lt : runEnd a 0 < a.length := by rw [runEnd_zero]; omega
    split
    · rw [runEnd_zero, Nat.sub_zero, h0]
      rcases Decidable.em (a.getD (a.length - 1) 0 = 1) with hlast1 | hlast
      · have hpen : a.getD (a.length - 2) 0 ≠ 1 := by
          intro heq
          apply hdiff_end
          omega
        have := firstDiff_le_witness (a := a) (v := 1) (i := 0) (fuel := a.length)
          (t := a.length - 2) (by omega) (by omega) hpen
        omega
      · have := firstDiff_le_witness (a := a) (v := 1) (i := 0) (fuel := a.length)
          (t := a.length - 1) (by omega) (by omega) hlast
        omega
    · rename_i hnot; exact absurd h0lt hnot
  have hs1_ge2 : 2 ≤ runEnd a 1 := by
    by_cases hge : 2 ≤ runEnd a 1
    · exact hge
    · exfalso
      have hs1_pos : 0 < runEnd a 1 := runEnd_strict_mono (a := a) (j := 0) (by rw [runEnd_zero]; omega)
      have hs1_eq1 : runEnd a 1 = 1 := by omega
      have hne := runEnd_boundary_ne (a := a) (j := 0) hs1_lt
      rw [runEnd_zero, hs1_eq1, h0, h1] at hne
      exact hne rfl
  have h2s1 : 2 * runEnd a 1 - 1 ≤ a.length := by
    by_cases hle : 2 * runEnd a 1 - 1 ≤ a.length
    · exact hle
    · exfalso
      let i := a.length - runEnd a 1
      have h1a : a.getD i 0 = 1 := first_run_val ha.1 h0 (by omega)
      have h2a : a.getD (i + 1) 0 = 1 := first_run_val ha.1 h0 (by omega)
      have h3a : a.getD (a.length - 2 - i) 0 = 1 := first_run_val ha.1 h0 (by omega)
      have h4a : a.getD (a.length - 1 - i) 0 = 1 := first_run_val ha.1 h0 (by omega)
      have hsk := odd_adj_skew ha hodd (i := i) (by omega)
      rw [h1a, h2a, h3a, h4a] at hsk
      omega
  have hs1_odd : runEnd a 1 % 2 = 1 := by
    by_cases hodd1 : runEnd a 1 % 2 = 1
    · exact hodd1
    · exfalso
      let r := runEnd a 1 / 2
      have hr1 : 1 ≤ r := by omega
      have hr2 : 2 * r + 2 < a.length := by omega
      have hdbl := odd_doubling_law ha hodd (k := r) hr1 hr2
      have hL1 : a.getD (r - 1) 0 = 1 := first_run_val ha.1 h0 (by omega)
      have hL2 : a.getD r 0 = 1 := first_run_val ha.1 h0 (by omega)
      have hR1 : a.getD (2 * r - 1) 0 = 1 := first_run_val ha.1 h0 (by omega)
      have hR2 : a.getD (2 * r) 0 = -1 := by
        have heq : 2 * r = runEnd a 1 := by omega
        rw [heq]
        exact runEnd_start_val ha.1 h0 1 hs1_lt
      rw [hL1, hL2, hR1, hR2] at hdbl
      omega
  exact ⟨by omega, hs1_odd, h2s1⟩

/-- Computable search for the smallest `e ≥ 1` with `runEnd a 1 ∤ runEnd a e`. -/
def firstNonDivRun (a : List Int) (s1 : Nat) : Nat → Nat → Nat
  | j, 0 => j
  | j, fuel + 1 =>
    if runEnd a j % s1 ≠ 0 then j else firstNonDivRun a s1 (j + 1) fuel

theorem firstNonDivRun_zero (a : List Int) (s1 j : Nat) :
    firstNonDivRun a s1 j 0 = j := rfl

theorem firstNonDivRun_succ (a : List Int) (s1 j fuel : Nat) :
    firstNonDivRun a s1 j (fuel + 1) =
      if runEnd a j % s1 ≠ 0 then j else firstNonDivRun a s1 (j + 1) fuel := rfl

theorem firstNonDivRun_ge (a : List Int) (s1 j fuel : Nat) :
    j ≤ firstNonDivRun a s1 j fuel := by
  induction fuel generalizing j with
  | zero => exact Nat.le_refl _
  | succ f ih =>
    rw [firstNonDivRun_succ]
    split
    · exact Nat.le_refl _
    · have := ih (j + 1); omega

theorem firstNonDivRun_div_before {a : List Int} {s1 j fuel : Nat} :
    ∀ t : Nat, j ≤ t → t < firstNonDivRun a s1 j fuel → runEnd a t % s1 = 0 := by
  induction fuel generalizing j with
  | zero =>
    intro t h1 h2; rw [firstNonDivRun_zero] at h2; omega
  | succ f ih =>
    intro t h1 h2
    rw [firstNonDivRun_succ] at h2
    split at h2
    · omega
    · rename_i hnot
      by_cases htj : t = j
      · subst htj; exact Decidable.byContradiction hnot
      · exact ih t (by omega) h2

theorem firstNonDivRun_witness {a : List Int} {s1 j fuel t : Nat}
    (h1 : j ≤ t) (h2 : t < j + fuel) (hnd : runEnd a t % s1 ≠ 0) :
    firstNonDivRun a s1 j fuel ≤ t ∧ runEnd a (firstNonDivRun a s1 j fuel) % s1 ≠ 0 := by
  induction fuel generalizing j with
  | zero => omega
  | succ f ih =>
    rw [firstNonDivRun_succ]
    split
    · rename_i hcur; exact ⟨h1, hcur⟩
    · rename_i hnot
      have hlt : j < t := by
        by_cases heq : t = j
        · subst heq; exact absurd hnd hnot
        · omega
      exact ih (by omega) (by omega)

/-- Existence of the first run endpoint `e ≥ 2` not divisible by `s1 = runEnd a 1`. -/
theorem exists_first_nondiv_run {a : List Int} (ha : IsBarkerSequence a) (hodd : a.length % 2 = 1)
    (hn5 : 5 < a.length) (h0 : a.getD 0 0 = 1) (h1 : a.getD 1 0 = 1) :
    ∃ e : Nat,
      2 ≤ e ∧
      runEnd a e ≤ a.length ∧
      runEnd a e % runEnd a 1 ≠ 0 ∧
      (∀ t : Nat, t < e → runEnd a t % runEnd a 1 = 0) ∧
      (∀ t : Nat, t < e → runEnd a t < a.length) := by
  obtain ⟨hs1_ge3, _, _⟩ := first_run_odd_ge_three ha hodd hn5 h0 h1
  have hge_idx : ∀ k : Nat, k ≤ runEnd a k ∨ runEnd a k = a.length := by
    intro k
    induction k with
    | zero => exact Or.inl (Nat.zero_le _)
    | succ j ih =>
      rcases ih with hle | heq
      · by_cases hlt : runEnd a j < a.length
        · have := runEnd_strict_mono hlt
          exact Or.inl (by omega)
        · right
          rw [runEnd_succ]
          split
          · rename_i hc; exact absurd hc hlt
          · rfl
      · right
        rw [runEnd_succ]
        split
        · rename_i hc; omega
        · rfl
  have hreach : runEnd a a.length = a.length := by
    rcases hge_idx a.length with hle | heq
    · have := runEnd_le_len a a.length; omega
    · exact heq
  have hex_m : ∃ m : Nat, m ≤ a.length ∧ runEnd a m = a.length ∧ ∀ t < m, runEnd a t < a.length := by
    suffices haux : ∀ k : Nat, runEnd a k = a.length →
        ∃ m : Nat, m ≤ k ∧ runEnd a m = a.length ∧ ∀ t < m, runEnd a t < a.length from
      haux a.length hreach
    intro k
    induction k with
    | zero =>
      intro h; rw [runEnd_zero] at h; omega
    | succ j ih =>
      intro hj1
      by_cases hj : runEnd a j = a.length
      · obtain ⟨m, hm1, hm2, hm3⟩ := ih hj
        exact ⟨m, by omega, hm2, hm3⟩
      · refine ⟨j + 1, Nat.le_refl _, hj1, ?_⟩
        intro t ht
        have hjlt : runEnd a j < a.length := by
          have := runEnd_le_len a j; omega
        have := runEnd_mono a (u := t) (v := j) (by omega)
        omega
  obtain ⟨m, hm_le, hm_eq, hm_lt⟩ := hex_m
  have hm_pos : 1 ≤ m := by
    by_cases hm0 : m = 0
    · subst hm0; rw [runEnd_zero] at hm_eq; omega
    · omega
  have hpen : runEnd a (m - 1) = a.length - 1 := by
    have hlt1 : runEnd a (m - 1) < a.length := hm_lt (m - 1) (by omega)
    by_cases heq_pen : runEnd a (m - 1) = a.length - 1
    · exact heq_pen
    · exfalso
      have hle2 : runEnd a (m - 1) ≤ a.length - 2 := by omega
      have hsucc : m - 1 + 1 = m := by omega
      have h1eq := runEnd_const (a := a) (m - 1) (k := a.length - 2) hle2 (by rw [hsucc, hm_eq]; omega)
      have h2eq := runEnd_const (a := a) (m - 1) (k := a.length - 1) (by omega) (by rw [hsucc, hm_eq]; omega)
      have hsk := odd_adj_skew ha hodd (i := 0) (by omega)
      rw [h0, h1] at hsk
      have hsub0 : a.length - 2 - 0 = a.length - 2 := by omega
      have hsub1 : a.length - 1 - 0 = a.length - 1 := by omega
      rw [hsub0, hsub1] at hsk
      have heq12 : a.getD (a.length - 2) 0 = a.getD (a.length - 1) 0 := h1eq.trans h2eq.symm
      rw [heq12, pm_one_sq (getD_pm_one ha.1 (i := a.length - 1) (by omega))] at hsk
      omega
  have hex_nd : ∃ w : Nat, w ≤ m ∧ runEnd a w % runEnd a 1 ≠ 0 := by
    by_cases hdiv : runEnd a m % runEnd a 1 = 0
    · refine ⟨m - 1, by omega, ?_⟩
      rw [hm_eq] at hdiv
      rw [hpen]
      intro hdiv1
      have hdm1 := Nat.div_add_mod a.length (runEnd a 1)
      have hdm2 := Nat.div_add_mod (a.length - 1) (runEnd a 1)
      have hcmp : a.length / runEnd a 1 ≤ (a.length - 1) / runEnd a 1 ∨
          (a.length - 1) / runEnd a 1 + 1 ≤ a.length / runEnd a 1 := by omega
      rcases hcmp with hle | hge
      · have := Nat.mul_le_mul_left (runEnd a 1) hle; omega
      · have hstep := Nat.mul_le_mul_left (runEnd a 1) hge
        rw [Nat.mul_add, Nat.mul_one] at hstep
        omega
    · exact ⟨m, Nat.le_refl _, hdiv⟩
  obtain ⟨w, hw_le, hw_nd⟩ := hex_nd
  let e := firstNonDivRun a (runEnd a 1) 1 (m + 1)
  have hw1 : 1 ≤ w := by
    by_cases hw0 : w = 0
    · subst hw0; rw [runEnd_zero] at hw_nd; simp at hw_nd
    · omega
  obtain ⟨he_le, he_nd⟩ := firstNonDivRun_witness (a := a) (s1 := runEnd a 1) (j := 1) (fuel := m + 1)
    hw1 (by omega) hw_nd
  have he_ge2 : 2 ≤ e := by
    have hge1 := firstNonDivRun_ge a (runEnd a 1) 1 (m + 1)
    by_cases he1 : e = 1
    · have he1' : firstNonDivRun a (runEnd a 1) 1 (m + 1) = 1 := he1
      rw [he1'] at he_nd
      exact absurd (Nat.mod_self (runEnd a 1)) he_nd
    · omega
  refine ⟨e, he_ge2, runEnd_le_len a e, he_nd, ?_, ?_⟩
  · intro t ht
    by_cases ht0 : t = 0
    · subst ht0; rw [runEnd_zero]; simp
    · exact firstNonDivRun_div_before t (by omega) ht
  · intro t ht
    exact hm_lt t (by omega)

/-- **Theorem T2d (`odd_run_lower_bound`, Schmidt–Willms Lemma 3):**
    For `e` the first non-divisible run index, `2 * s_e - 3 ≤ n`, `s_e < n`, and `s_e % 2 = 1`. -/
theorem odd_run_lower_bound {a : List Int} (ha : IsBarkerSequence a) (hodd : a.length % 2 = 1)
    (hn5 : 5 < a.length) (h0 : a.getD 0 0 = 1) (h1 : a.getD 1 0 = 1)
    {e : Nat} (he2 : 2 ≤ e) (he_le : runEnd a e ≤ a.length)
    (he_nd : runEnd a e % runEnd a 1 ≠ 0)
    (he_div : ∀ t : Nat, t < e → runEnd a t % runEnd a 1 = 0) :
    2 * runEnd a e - 3 ≤ a.length ∧ runEnd a e < a.length ∧ runEnd a e % 2 = 1 := by
  obtain ⟨hs1_ge3, hs1_odd, h2s1⟩ := first_run_odd_ge_three ha hodd hn5 h0 h1
  have hspacing : ∀ x y : Nat, x < y → y + 1 < runEnd a e →
      a.getD x 0 ≠ a.getD (x + 1) 0 → a.getD y 0 ≠ a.getD (y + 1) 0 → x + 3 ≤ y := by
    intro x y hxy hy hx_ne hy_ne
    obtain ⟨tx, htx1, htx2, htx3⟩ := sign_change_is_runEnd e x (by omega) hx_ne
    obtain ⟨ty, hty1, hty2, hty3⟩ := sign_change_is_runEnd e y hy hy_ne
    have hdx := he_div tx htx2
    have hdy := he_div ty hty2
    rw [← htx3] at hdx
    rw [← hty3] at hdy
    have hq1 : x + 1 = runEnd a 1 * ((x + 1) / runEnd a 1) := by
      have hdm := Nat.div_add_mod (x + 1) (runEnd a 1)
      omega
    have hq2 : y + 1 = runEnd a 1 * ((y + 1) / runEnd a 1) := by
      have hdm := Nat.div_add_mod (y + 1) (runEnd a 1)
      omega
    have hltq : (x + 1) / runEnd a 1 < (y + 1) / runEnd a 1 := by
      by_cases hlt : (x + 1) / runEnd a 1 < (y + 1) / runEnd a 1
      · exact hlt
      · exfalso
        have hle : (y + 1) / runEnd a 1 ≤ (x + 1) / runEnd a 1 := by omega
        have := Nat.mul_le_mul_left (runEnd a 1) hle
        omega
    have hdiff : runEnd a 1 * ((x + 1) / runEnd a 1) + runEnd a 1 ≤
        runEnd a 1 * ((y + 1) / runEnd a 1) := by
      have hstep : runEnd a 1 * ((x + 1) / runEnd a 1 + 1) ≤ runEnd a 1 * ((y + 1) / runEnd a 1) :=
        Nat.mul_le_mul_left (runEnd a 1) hltq
      rw [Nat.mul_add, Nat.mul_one] at hstep
      exact hstep
    omega
  have h2se : 2 * runEnd a e - 3 ≤ a.length := by
    by_cases hle : 2 * runEnd a e - 3 ≤ a.length
    · exact hle
    · exfalso
      let lo := a.length - runEnd a e
      let k := (2 * runEnd a e - a.length - 1) / 2
      have hk2 : 2 ≤ k := by omega
      have hsym : 2 * lo + 2 * k = a.length - 1 := by omega
      have hhalf := changeCount_symmetric_eq_half ha hodd k lo hsym
      have hbound := changeCount_spaced_bound a (2 * k) lo (fun x y h1 h2 h3 hx hy =>
        hspacing x y h2 (by omega) hx hy)
      rw [hhalf] at hbound
      have hk_eq : k = 2 := by omega
      have hpair1 : (a.getD lo 0 ≠ a.getD (lo + 1) 0) ∨
          (a.getD (lo + 3) 0 ≠ a.getD (lo + 4) 0) := by
        have hsk := odd_adj_skew ha hodd (i := lo) (by omega)
        have h1e : a.length - 2 - lo = lo + 3 := by omega
        have h2e : a.length - 1 - lo = lo + 4 := by omega
        rw [h1e, h2e] at hsk
        have h34 : lo + 3 + 1 = lo + 4 := by omega
        have hpm_lo := pm_one_mul (getD_pm_one ha.1 (i := lo) (by omega))
          (getD_pm_one ha.1 (i := lo + 1) (by omega))
        have hlt_lo : lo + 1 < a.length := by omega
        have hlt_lo3 : lo + 3 + 1 < a.length := by omega
        rcases hpm_lo with h | h
        · right
          have hneg : a.getD (lo + 3) 0 * a.getD (lo + 4) 0 = -1 := by omega
          have hn2 := adj_ne_iff_mul_neg_one ha.1 (i := lo + 3) hlt_lo3
          rw [h34] at hn2
          exact hn2.mpr hneg
        · left
          exact (adj_ne_iff_mul_neg_one ha.1 (i := lo) hlt_lo).mpr h
      have hpair2 : (a.getD (lo + 1) 0 ≠ a.getD (lo + 2) 0) ∨
          (a.getD (lo + 2) 0 ≠ a.getD (lo + 3) 0) := by
        have hsk := odd_adj_skew ha hodd (i := lo + 1) (by omega)
        have h1e : a.length - 2 - (lo + 1) = lo + 2 := by omega
        have h2e : a.length - 1 - (lo + 1) = lo + 3 := by omega
        have h12 : lo + 1 + 1 = lo + 2 := by omega
        have h23 : lo + 2 + 1 = lo + 3 := by omega
        rw [h1e, h2e, h12] at hsk
        have hpm_lo1 := pm_one_mul (getD_pm_one ha.1 (i := lo + 1) (by omega))
          (getD_pm_one ha.1 (i := lo + 2) (by omega))
        have hlt_lo1 : lo + 1 + 1 < a.length := by omega
        have hlt_lo2 : lo + 2 + 1 < a.length := by omega
        rcases hpm_lo1 with h | h
        · right
          have hneg : a.getD (lo + 2) 0 * a.getD (lo + 3) 0 = -1 := by omega
          have hn2 := adj_ne_iff_mul_neg_one ha.1 (i := lo + 2) hlt_lo2
          rw [h23] at hn2
          exact hn2.mpr hneg
        · left
          have hn1 := adj_ne_iff_mul_neg_one ha.1 (i := lo + 1) hlt_lo1
          rw [h12] at hn1
          exact hn1.mpr h
      rcases hpair1 with hp1 | hp1 <;> rcases hpair2 with hp2 | hp2
      · have := hspacing lo (lo + 1) (by omega) (by omega) hp1 hp2; omega
      · have := hspacing lo (lo + 2) (by omega) (by omega) hp1 hp2; omega
      · have := hspacing (lo + 1) (lo + 3) (by omega) (by omega) hp2 hp1; omega
      · have := hspacing (lo + 2) (lo + 3) (by omega) (by omega) hp2 hp1; omega
  have hs1_lt_se : runEnd a 1 < runEnd a e := by
    have h1lt : runEnd a 1 < a.length := by omega
    have h12 : runEnd a 1 < runEnd a 2 := runEnd_strict_mono h1lt
    have h2e : runEnd a 2 ≤ runEnd a e := runEnd_mono a he2
    omega
  have hse_lt : runEnd a e < a.length := by omega
  have hse_odd : runEnd a e % 2 = 1 := by
    by_cases hodd_se : runEnd a e % 2 = 1
    · exact hodd_se
    · exfalso
      let r := runEnd a e / 2
      have hr1 : 1 ≤ r := by omega
      have hr2 : 2 * r + 2 < a.length := by omega
      have hdbl := odd_doubling_law ha hodd (k := r) hr1 hr2
      have hne_se : a.getD (runEnd a e - 1) 0 ≠ a.getD (runEnd a e) 0 := by
        have hsucc : e - 1 + 1 = e := by omega
        have hlt_em1 : runEnd a (e - 1) < a.length := by
          have := runEnd_mono a (u := e - 1) (v := e) (by omega)
          omega
        have hstep := runEnd_strict_mono hlt_em1
        rw [hsucc] at hstep
        have hprev : a.getD (runEnd a e - 1) 0 = altSign (e - 1) :=
          runEnd_val_in_run ha.1 h0 (e - 1) (k := runEnd a e - 1) (by omega) (by rw [hsucc]; omega)
        have hcur : a.getD (runEnd a e) 0 = altSign e := runEnd_start_val ha.1 h0 e hse_lt
        have heq_e : e = (e - 1) + 1 := by omega
        have hcur' : a.getD (runEnd a e) 0 = - altSign (e - 1) := by
          rw [hcur, heq_e]; exact altSign_succ (e - 1)
        rw [hprev, hcur']
        rcases altSign_pm_one (e - 1) with h | h <;> rw [h] <;> decide
      have hmul_se : a.getD (2 * r - 1) 0 * a.getD (2 * r) 0 = -1 := by
        have heq : 2 * r = runEnd a e := by omega
        rw [heq]
        have hplus : runEnd a e - 1 + 1 = runEnd a e := by omega
        have hiff := adj_ne_iff_mul_neg_one ha.1 (i := runEnd a e - 1) (by omega)
        rw [hplus] at hiff
        exact hiff.mp hne_se
      rw [hmul_se] at hdbl
      have hne_r : a.getD (r - 1) 0 ≠ a.getD r 0 := by
        have hplus : r - 1 + 1 = r := by omega
        have hiff := adj_ne_iff_mul_neg_one ha.1 (i := r - 1) (by omega)
        rw [hplus] at hiff
        exact hiff.mpr hdbl
      have hne_r' : a.getD (r - 1) 0 ≠ a.getD (r - 1 + 1) 0 := by
        have hplus : r - 1 + 1 = r := by omega
        rw [hplus]; exact hne_r
      obtain ⟨t, ht1, ht2, ht3⟩ := sign_change_is_runEnd (a := a) e (r - 1) (by omega) hne_r'
      have hdiv_t := he_div t ht2
      have hrt : r = runEnd a t := by omega
      rw [← hrt] at hdiv_t
      have hse2r : runEnd a e = 2 * r := by omega
      have hdiv_se : runEnd a e % runEnd a 1 = 0 := by
        rw [hse2r, Nat.mul_mod, hdiv_t]; simp
      exact he_nd hdiv_se
  exact ⟨h2se, hse_lt, hse_odd⟩

/-! ### Telescoping sum identity & Lemma 4 (`n ≤ s_1 + s_e + 1`) -/

/-- Exact telescoping potential `H(a, v, k) = (-1)^k (a[v - k] - a[v - 1 - k])`. -/
def teleH (a : List Int) (v k : Nat) : Int :=
  altSign k * (a.getD (v - k) 0 - a.getD (v - 1 - k) 0)

theorem teleH_diff (a : List Int) (v k : Nat) (hk : k + 2 ≤ v) :
    teleH a v (k + 1) - teleH a v k =
      altSign k * (a.getD (v - 2 - k) 0 - a.getD (v - k) 0) := by
  unfold teleH
  rw [altSign_succ]
  have h1 : v - (k + 1) = v - 1 - k := by omega
  have h2 : v - 1 - (k + 1) = v - 2 - k := by omega
  rw [h1, h2]
  rcases altSign_pm_one k with hs | hs <;> rw [hs] <;> omega

theorem sumRange_teleH (a : List Int) (v lo len : Nat) (hbound : lo + len + 1 ≤ v) :
    sumRange (fun k => altSign k * (a.getD (v - 2 - k) 0 - a.getD (v - k) 0)) lo len =
      teleH a v (lo + len) - teleH a v lo := by
  induction len with
  | zero => simp [sumRange]
  | succ m ih =>
    simp only [sumRange]
    rw [ih (by omega), ← teleH_diff a v (lo + m) (by omega)]
    have : lo + (m + 1) = lo + m + 1 := by omega
    rw [this]
    omega

/-- **Theorem T2e (`odd_run_upper_bound`, Schmidt–Willms Lemma 4):**
    For `e` the first non-divisible run index, `n ≤ s_1 + s_e + 1`. -/
theorem odd_run_upper_bound {a : List Int} (ha : IsBarkerSequence a) (hodd : a.length % 2 = 1)
    (hn5 : 5 < a.length) (h0 : a.getD 0 0 = 1) (h1 : a.getD 1 0 = 1)
    {e : Nat} (he2 : 2 ≤ e) (he_le : runEnd a e ≤ a.length)
    (he_nd : runEnd a e % runEnd a 1 ≠ 0)
    (he_div : ∀ t : Nat, t < e → runEnd a t % runEnd a 1 = 0) :
    a.length ≤ runEnd a 1 + runEnd a e + 1 := by
  obtain ⟨hs1_ge3, hs1_odd, _⟩ := first_run_odd_ge_three ha hodd hn5 h0 h1
  obtain ⟨h2se, hse_lt, hse_odd⟩ := odd_run_lower_bound ha hodd hn5 h0 h1 he2 he_le he_nd he_div
  by_cases hle_goal : a.length ≤ runEnd a 1 + runEnd a e + 1
  · exact hle_goal
  · exfalso
    let v := runEnd a 1 + runEnd a e
    have hveven : v % 2 = 0 := by omega
    have hn_ge : v + 3 ≤ a.length := by omega
    have hf1 := odd_folded_autocorr ha hodd (u := v) (by omega) (by omega) hveven
    have hf2 := odd_folded_autocorr ha hodd (u := v + 2) (by omega) (by omega) (by omega)
    have hC1 := odd_autocorr_exact ha hodd (u := a.length - v + 1) (by omega) (by omega)
    have hC2 := odd_autocorr_exact ha hodd (u := a.length - (v + 2) + 1) (by omega) (by omega)
    have hev1 : ¬((a.length - v + 1) % 2 = 1) := by omega
    have hev2 : ¬((a.length - (v + 2) + 1) % 2 = 1) := by omega
    simp only [hev1, ↓reduceIte] at hC1
    simp only [hev2, ↓reduceIte] at hC2
    rw [hC1, altSign_sq] at hf1
    rw [hC2, altSign_sq] at hf2
    have hv_split : v + 2 - 1 = (v - 1) + 2 := by omega
    rw [hv_split, sumRange, sumRange] at hf2
    simp only [Nat.zero_add] at hf2
    have ht1 : v + 2 - 2 - (v - 1) = 1 := by omega
    have ht2 : v + 2 - 2 - (v - 1 + 1) = 0 := by omega
    have hv1_eq : v - 1 + 1 = v := by omega
    have hsgn1 : altSign (v - 1) = -1 := by unfold altSign; simp [show (v - 1) % 2 ≠ 0 by omega]
    have hsgn2 : altSign v = 1 := by unfold altSign; simp [hveven]
    rw [ht1, ht2, hv1_eq, h0, h1, hsgn1, hsgn2] at hf2
    have hdiff_zero :
        sumRange (fun k => a.getD k 0 * altSign k * (a.getD (v - 2 - k) 0 - a.getD (v - k) 0)) 0 (v - 1) +
          a.getD (v - 1) 0 - a.getD v 0 = 0 := by
      have hsub :
          sumRange (fun k => a.getD k 0 * altSign k * (a.getD (v - 2 - k) 0 - a.getD (v - k) 0)) 0 (v - 1) =
            sumRange (fun k => a.getD k 0 * a.getD (v - 2 - k) 0 * altSign k) 0 (v - 1) -
              sumRange (fun k => a.getD k 0 * a.getD (v + 2 - 2 - k) 0 * altSign k) 0 (v - 1) := by
        rw [← sumRange_sub_fn]
        apply sumRange_congr
        intro k hk
        simp only [Nat.zero_add]
        have hvv : v + 2 - 2 - k = v - k := by omega
        rw [hvv]
        rcases getD_pm_one ha.1 (i := k) (by omega) with hk1 | hk1 <;>
          rcases altSign_pm_one k with hs | hs <;>
          rw [hk1, hs] <;> omega
      rw [hsub, ← hf1]
      omega
    have hsplit_se : v - 1 = runEnd a e + (runEnd a 1 - 1) := by omega
    have hsplit_sum := sumRange_add_split
      (fun k => a.getD k 0 * altSign k * (a.getD (v - 2 - k) 0 - a.getD (v - k) 0))
      0 (runEnd a e) (runEnd a 1 - 1)
    rw [← hsplit_se, Nat.zero_add] at hsplit_sum
    rw [hsplit_sum] at hdiff_zero
    have htail :
        sumRange (fun k => a.getD k 0 * altSign k * (a.getD (v - 2 - k) 0 - a.getD (v - k) 0))
          (runEnd a e) (runEnd a 1 - 1) = -2 * altSign e := by
      have hs1_sub : runEnd a 1 - 1 = (runEnd a 1 - 2) + 1 := by omega
      rw [hs1_sub, sumRange_succ_left]
      have hrest :
          sumRange (fun k => a.getD k 0 * altSign k * (a.getD (v - 2 - k) 0 - a.getD (v - k) 0))
            (runEnd a e + 1) (runEnd a 1 - 2) = 0 := by
        have hz :
            sumRange (fun k => a.getD k 0 * altSign k * (a.getD (v - 2 - k) 0 - a.getD (v - k) 0))
              (runEnd a e + 1) (runEnd a 1 - 2) =
              sumRange (fun _ => (0 : Int)) (runEnd a e + 1) (runEnd a 1 - 2) := by
          apply sumRange_congr
          intro i hi
          have hv1 : a.getD (v - 2 - (runEnd a e + 1 + i)) 0 = 1 :=
            first_run_val ha.1 h0 (by omega)
          have hv2 : a.getD (v - (runEnd a e + 1 + i)) 0 = 1 :=
            first_run_val ha.1 h0 (by omega)
          rw [hv1, hv2]; omega
        rw [hz, sumRange_const, Int.mul_zero]
      rw [hrest, Int.add_zero]
      have ha_se : a.getD (runEnd a e) 0 = altSign e := runEnd_start_val ha.1 h0 e hse_lt
      have hsgn_se : altSign (runEnd a e) = -1 := by
        unfold altSign; simp [show runEnd a e % 2 ≠ 0 by omega]
      have hv1 : a.getD (v - 2 - runEnd a e) 0 = 1 := first_run_val ha.1 h0 (by omega)
      have hv2 : a.getD (v - runEnd a e) 0 = -1 := by
        have : v - runEnd a e = runEnd a 1 := by omega
        rw [this]
        exact runEnd_start_val ha.1 h0 1 (by omega)
      rw [ha_se, hsgn_se, hv1, hv2]
      rcases altSign_pm_one e with hs | hs <;> rw [hs] <;> decide
    have hH0 : teleH a v 0 = a.getD v 0 - a.getD (v - 1) 0 := by
      unfold teleH; simp [altSign]
    have hH1 : teleH a v (runEnd a 1) = -2 * altSign e := by
      unfold teleH
      have hsgn : altSign (runEnd a 1) = -1 := by
        unfold altSign; simp [show runEnd a 1 % 2 ≠ 0 by omega]
      have hv1 : v - runEnd a 1 = runEnd a e := by omega
      have hv2 : v - 1 - runEnd a 1 = runEnd a e - 1 := by omega
      rw [hsgn, hv1, hv2]
      have hcur : a.getD (runEnd a e) 0 = altSign e := runEnd_start_val ha.1 h0 e hse_lt
      have hprev : a.getD (runEnd a e - 1) 0 = - altSign e := by
        have hsucc : e - 1 + 1 = e := by omega
        have hlt_em1 : runEnd a (e - 1) < a.length := by
          have := runEnd_mono a (u := e - 1) (v := e) (by omega)
          omega
        have hstep := runEnd_strict_mono hlt_em1
        rw [hsucc] at hstep
        have hv := runEnd_val_in_run ha.1 h0 (e - 1) (k := runEnd a e - 1) (by omega) (by rw [hsucc]; omega)
        have heq_e : e = (e - 1) + 1 := by omega
        have hsgn_e : altSign e = - altSign (e - 1) := by rw [heq_e]; exact altSign_succ (e - 1)
        rw [hv, hsgn_e]
        rcases altSign_pm_one (e - 1) with h | h <;> rw [h] <;> decide
      rw [hcur, hprev]
      rcases altSign_pm_one e with h | h <;> rw [h] <;> decide
    have hHe : teleH a v (runEnd a e) = 2 := by
      unfold teleH
      have hsgn : altSign (runEnd a e) = -1 := by
        unfold altSign; simp [show runEnd a e % 2 ≠ 0 by omega]
      have hv1 : v - runEnd a e = runEnd a 1 := by omega
      have hv2 : v - 1 - runEnd a e = runEnd a 1 - 1 := by omega
      rw [hsgn, hv1, hv2]
      have hcur : a.getD (runEnd a 1) 0 = -1 := runEnd_start_val ha.1 h0 1 (by omega)
      have hprev : a.getD (runEnd a 1 - 1) 0 = 1 := first_run_val ha.1 h0 (by omega)
      rw [hcur, hprev]; decide
    have hHmid : ∀ j : Nat, 2 ≤ j → j < e → teleH a v (runEnd a j) = 0 := by
      intro j hj2 hje
      unfold teleH
      have hs1_lt_sj : runEnd a 1 < runEnd a j := by
        have h12 := runEnd_strict_mono (a := a) (j := 1) (by omega)
        have h11 : (1 : Nat) + 1 = 2 := rfl
        rw [h11] at h12
        have := runEnd_mono a hj2
        omega
      have hsj_lt_se : runEnd a j < runEnd a e := by
        have hprev_lt : runEnd a j < a.length := by
          have := runEnd_mono a (u := j) (v := e) (by omega); omega
        have hstep := runEnd_strict_mono hprev_lt
        have := runEnd_mono a (u := j + 1) (v := e) (by omega)
        omega
      have heq_adj : a.getD (v - runEnd a j) 0 = a.getD (v - 1 - runEnd a j) 0 := by
        by_cases heqa : a.getD (v - runEnd a j) 0 = a.getD (v - 1 - runEnd a j) 0
        · exact heqa
        · exfalso
          have hne' : a.getD (v - 1 - runEnd a j) 0 ≠ a.getD (v - 1 - runEnd a j + 1) 0 := by
            have : v - 1 - runEnd a j + 1 = v - runEnd a j := by omega
            rw [this]; exact fun h => heqa h.symm
          obtain ⟨t, ht1, ht2, ht3⟩ := sign_change_is_runEnd (a := a) e (v - 1 - runEnd a j) (by omega) hne'
          have hdiv_t := he_div t ht2
          have hdiv_j := he_div j hje
          have hsum_mod : (v - runEnd a j) % runEnd a 1 = 0 := by
            have : v - 1 - runEnd a j + 1 = v - runEnd a j := by omega
            rw [← this, ht3]; exact hdiv_t
          have hse_mod : runEnd a e % runEnd a 1 = 0 := by
            have hadd : runEnd a 1 + runEnd a e = (v - runEnd a j) + runEnd a j := by omega
            have hmod_l : (runEnd a 1 + runEnd a e) % runEnd a 1 = runEnd a e % runEnd a 1 :=
              Nat.add_mod_left (runEnd a 1) (runEnd a e)
            have hmod_r : ((v - runEnd a j) + runEnd a j) % runEnd a 1 = 0 := by
              rw [Nat.add_mod, hsum_mod, hdiv_j]; simp
            rw [← hmod_l, hadd, hmod_r]
          exact he_nd hse_mod
      rw [heq_adj]; omega
    have hprefix : ∀ r : Nat, 1 ≤ r → r ≤ e →
        sumRange (fun k => a.getD k 0 * altSign k * (a.getD (v - 2 - k) 0 - a.getD (v - k) 0))
          0 (runEnd a r) =
          if r = 1 then
            -2 * altSign e - (a.getD v 0 - a.getD (v - 1) 0)
          else if r < e then
            -4 * altSign e - (a.getD v 0 - a.getD (v - 1) 0)
          else
            -6 * altSign e - (a.getD v 0 - a.getD (v - 1) 0) := by
      intro r
      induction r with
      | zero => intro h; omega
      | succ q ih =>
        intro _ hqle
        have hq_le_q1 : runEnd a q ≤ runEnd a (q + 1) := runEnd_step_le a q
        have hq1_le_se : runEnd a (q + 1) ≤ runEnd a e := runEnd_mono a hqle
        have hblock :
            sumRange (fun k => a.getD k 0 * altSign k * (a.getD (v - 2 - k) 0 - a.getD (v - k) 0))
              (runEnd a q) (runEnd a (q + 1) - runEnd a q) =
              altSign q * (teleH a v (runEnd a (q + 1)) - teleH a v (runEnd a q)) := by
          have heq_f :
              sumRange (fun k => a.getD k 0 * altSign k * (a.getD (v - 2 - k) 0 - a.getD (v - k) 0))
                (runEnd a q) (runEnd a (q + 1) - runEnd a q) =
                sumRange (fun k => altSign q * (altSign k * (a.getD (v - 2 - k) 0 - a.getD (v - k) 0)))
                  (runEnd a q) (runEnd a (q + 1) - runEnd a q) := by
            apply sumRange_congr
            intro i hi
            have hvq := runEnd_val_in_run ha.1 h0 q (k := runEnd a q + i) (by omega) (by omega)
            rw [hvq, Int.mul_assoc]
          rw [heq_f, sumRange_mul_left,
              sumRange_teleH a v (runEnd a q) (runEnd a (q + 1) - runEnd a q) (by omega)]
          have : runEnd a q + (runEnd a (q + 1) - runEnd a q) = runEnd a (q + 1) := by omega
          rw [this]
        cases q with
        | zero =>
          simp only [↓reduceIte]
          have hzero : runEnd a 0 = 0 := rfl
          have h01 : (0 : Nat) + 1 = 1 := rfl
          rw [hzero, Nat.sub_zero, h01] at hblock
          rw [h01, hblock, hH0, hH1]
          simp only [altSign_zero, Int.one_mul]
        | succ p =>
          have hp2 : p + 1 + 1 = p + 2 := by omega
          rw [hp2] at hq_le_q1 hq1_le_se hblock ⊢
          have hsplit_r : runEnd a (p + 2) =
              runEnd a (p + 1) + (runEnd a (p + 2) - runEnd a (p + 1)) := by omega
          have hL := sumRange_add_split
            (fun k => a.getD k 0 * altSign k * (a.getD (v - 2 - k) 0 - a.getD (v - k) 0))
            0 (runEnd a (p + 1)) (runEnd a (p + 2) - runEnd a (p + 1))
          rw [← hsplit_r] at hL
          rw [hL, Nat.zero_add, ih (by omega) (by omega), hblock]
          have hne1 : p + 2 ≠ 1 := by omega
          simp only [hne1, ↓reduceIte]
          by_cases hp0 : p = 0
          · subst hp0
            have h01 : (0 : Nat) + 1 = 1 := rfl
            have h02 : (0 : Nat) + 2 = 2 := rfl
            rw [h01, h02]
            simp only [↓reduceIte]
            by_cases he2_eq : 2 < e
            · simp only [he2_eq, ↓reduceIte]
              rw [hH1, hHmid 2 (by omega) he2_eq, altSign_one]
              rcases altSign_pm_one e with hs | hs <;> rw [hs] <;> omega
            · have heq2 : e = 2 := by omega
              simp only [he2_eq, ↓reduceIte]
              have hrun2 : runEnd a 2 = runEnd a e := by rw [heq2]
              have hs2 : altSign 2 = 1 := rfl
              rw [hrun2, hHe, hH1, altSign_one, heq2, hs2]
              omega
          · have hp1_ne1 : p + 1 ≠ 1 := by omega
            have hp1_lt : p + 1 < e := by omega
            simp only [hp1_ne1, hp1_lt, ↓reduceIte]
            rw [hHmid (p + 1) (by omega) hp1_lt]
            by_cases hlt_e : p + 2 < e
            · simp only [hlt_e, ↓reduceIte]
              rw [hHmid (p + 2) (by omega) hlt_e]
              omega
            · have heq_e : p + 2 = e := by omega
              simp only [hlt_e, ↓reduceIte]
              have hrune : runEnd a (p + 2) = runEnd a e := by rw [heq_e]
              rw [hrune, hHe]
              have hsgn_e : altSign e = - altSign (p + 1) := by
                have : e = (p + 1) + 1 := by omega
                rw [this]; exact altSign_succ (p + 1)
              have hsgn_p1 : altSign (p + 1) = - altSign e := by
                rw [hsgn_e]
                rcases altSign_pm_one (p + 1) with h | h <;> rw [h] <;> decide
              rw [hsgn_p1]
              rcases altSign_pm_one e with hs | hs <;> rw [hs] <;> omega
    have hpre := hprefix e (by omega) (Nat.le_refl _)
    have hne1 : e ≠ 1 := by omega
    have hnlt : ¬(e < e) := by omega
    simp only [hne1, hnlt, ↓reduceIte] at hpre
    rw [hpre, htail] at hdiff_zero
    rcases altSign_pm_one e with hse_s | hse_s <;>
      rcases getD_pm_one ha.1 (i := v - 1) (by omega) with hv1_s | hv1_s <;>
      rcases getD_pm_one ha.1 (i := v) (by omega) with hv2_s | hv2_s <;>
      rw [hse_s, hv1_s, hv2_s] at hdiff_zero <;>
      omega

/-- **Theorem T2f (`odd_barker_classification`, Turyn & Storer 1961 / Schmidt & Willms 2016):**
    Every odd-length Barker sequence has length in `{1, 3, 5, 7, 11, 13}` and hence `≤ 13`. -/
theorem odd_barker_classification {a : List Int} (ha : IsBarkerSequence a)
    (hodd : a.length % 2 = 1) :
    (a.length = 1 ∨ a.length = 3 ∨ a.length = 5 ∨ a.length = 7 ∨ a.length = 11 ∨ a.length = 13) ∧
      a.length ≤ 13 := by
  by_cases hn5 : a.length ≤ 5
  · exact ⟨by omega, by omega⟩
  · obtain ⟨b, hb, hlen, h0, h1⟩ := exists_normalized_barker ha (by omega)
    rw [← hlen] at hodd hn5 ⊢
    obtain ⟨hs1_ge3, hs1_odd, h2s1⟩ := first_run_odd_ge_three hb hodd (by omega) h0 h1
    obtain ⟨e, he2, he_le, he_nd, he_div, _⟩ := exists_first_nondiv_run hb hodd (by omega) h0 h1
    obtain ⟨h2se, hse_lt, hse_odd⟩ := odd_run_lower_bound hb hodd (by omega) h0 h1 he2 he_le he_nd he_div
    have hupper := odd_run_upper_bound hb hodd (by omega) h0 h1 he2 he_le he_nd he_div
    have hs1_lt_se : runEnd b 1 < runEnd b e := by
      have h12 : runEnd b 1 < runEnd b 2 := runEnd_strict_mono (a := b) (j := 1) (by omega)
      have h2e : runEnd b 2 ≤ runEnd b e := runEnd_mono b he2
      omega
    have hse_le : runEnd b e ≤ runEnd b 1 + 4 := by omega
    by_cases he_eq2 : e = 2
    · by_cases hse_2 : runEnd b e = runEnd b 1 + 2
      · have hn_cases : b.length = 2 * runEnd b 1 + 1 ∨ b.length = 2 * runEnd b 1 + 3 := by omega
        have hdbl := odd_doubling_law hb hodd (k := runEnd b 1 - 1) (by omega) (by omega)
        have hL1 : b.getD (runEnd b 1 - 1 - 1) 0 = 1 := first_run_val hb.1 h0 (by omega)
        have hL2 : b.getD (runEnd b 1 - 1) 0 = 1 := first_run_val hb.1 h0 (by omega)
        rw [hL1, hL2, Int.one_mul] at hdbl
        have hidx1 : 2 * (runEnd b 1 - 1) - 1 = 2 * runEnd b 1 - 3 := by omega
        have hidx2 : 2 * (runEnd b 1 - 1) = 2 * runEnd b 1 - 2 := by omega
        rw [hidx1, hidx2] at hdbl
        rcases hn_cases with hn1 | hn2
        · have hsk := odd_adj_skew hb hodd (i := 2) (by omega)
          have ha1 : b.length - 2 - 2 = 2 * runEnd b 1 - 3 := by omega
          have ha2 : b.length - 1 - 2 = 2 * runEnd b 1 - 2 := by omega
          rw [ha1, ha2, ← hdbl] at hsk
          have hs1_eq3 : runEnd b 1 = 3 := by
            by_cases h3 : runEnd b 1 = 3
            · exact h3
            · exfalso
              have hb2 : b.getD 2 0 = 1 := first_run_val hb.1 h0 (by omega)
              have hb3 : b.getD 3 0 = 1 := first_run_val hb.1 h0 (by omega)
              rw [hb2, hb3] at hsk; omega
          have hn7 : b.length = 7 := by omega
          exact ⟨by omega, by omega⟩
        · have hsk := odd_adj_skew hb hodd (i := 4) (by omega)
          have ha1 : b.length - 2 - 4 = 2 * runEnd b 1 - 3 := by omega
          have ha2 : b.length - 1 - 4 = 2 * runEnd b 1 - 2 := by omega
          rw [ha1, ha2, ← hdbl] at hsk
          have hs1_35 : runEnd b 1 = 3 ∨ runEnd b 1 = 5 := by
            by_cases h35 : runEnd b 1 = 3 ∨ runEnd b 1 = 5
            · exact h35
            · exfalso
              have hb4 : b.getD 4 0 = 1 := first_run_val hb.1 h0 (by omega)
              have hb5 : b.getD 5 0 = 1 := first_run_val hb.1 h0 (by omega)
              rw [hb4, hb5] at hsk; omega
          rcases hs1_35 with hs1_3 | hs1_5
          · -- Eliminate n = 9: s1 = 3, s2 = 5 => b[2]=1, b[3]=-1, b[5]=1, b[6]=1 contradicts doubling at k=3!
            have hn9 : b.length = 9 := by omega
            have hs2_5 : runEnd b 2 = 5 := by rw [← he_eq2]; omega
            have hb2 : b.getD 2 0 = 1 := first_run_val hb.1 h0 (by omega)
            have hb3 : b.getD 3 0 = -1 :=
              runEnd_val_in_run hb.1 h0 1 (k := 3) (by omega) (by change 3 < runEnd b 2; omega)
            have hb5 : b.getD 5 0 = 1 := by
              have hval := runEnd_start_val hb.1 h0 2 (by omega)
              rw [hs2_5] at hval; exact hval
            have hsk2 := odd_skew_symmetry hb hodd (k := 2) (by omega)
            have hidx6 : b.length - 1 - 2 = 6 := by omega
            rw [hidx6, hn9, hb2] at hsk2
            have hb6 : b.getD 6 0 = 1 := by
              have : altSign ((9 - 1) / 2 + 2) = 1 := by decide
              rw [this] at hsk2; omega
            have hdbl3 := odd_doubling_law hb hodd (k := 3) (by omega) (by omega)
            have h3m1 : 3 - 1 = 2 := rfl
            have h23m1 : 2 * 3 - 1 = 5 := rfl
            have h23 : 2 * 3 = 6 := rfl
            rw [h3m1, h23m1, h23, hb2, hb3, hb5, hb6] at hdbl3
            omega
          · have hn13 : b.length = 13 := by omega
            exact ⟨by omega, by omega⟩
      · -- Case 3: e = 2, s2 = s1 + 4 => n = 2*s1 + 5, contradiction at i = s1 + 2!
        have hse_4 : runEnd b e = runEnd b 1 + 4 := by omega
        have hs2_eq : runEnd b 2 = runEnd b 1 + 4 := by rw [← he_eq2]; exact hse_4
        have hn_eq : b.length = 2 * runEnd b 1 + 5 := by omega
        have hsk := odd_adj_skew hb hodd (i := runEnd b 1 + 2) (by omega)
        have h1e : b.length - 2 - (runEnd b 1 + 2) = runEnd b 1 + 1 := by omega
        have h2e : b.length - 1 - (runEnd b 1 + 2) = runEnd b 1 + 2 := by omega
        rw [h1e, h2e] at hsk
        have hr1 : b.getD (runEnd b 1 + 1) 0 = -1 :=
          runEnd_val_in_run hb.1 h0 1 (k := runEnd b 1 + 1) (by omega)
            (by change runEnd b 1 + 1 < runEnd b 2; omega)
        have hr2 : b.getD (runEnd b 1 + 2) 0 = -1 :=
          runEnd_val_in_run hb.1 h0 1 (k := runEnd b 1 + 2) (by omega)
            (by change runEnd b 1 + 2 < runEnd b 2; omega)
        have hr3 : b.getD (runEnd b 1 + 2 + 1) 0 = -1 :=
          runEnd_val_in_run hb.1 h0 1 (k := runEnd b 1 + 2 + 1) (by omega)
            (by change runEnd b 1 + 2 + 1 < runEnd b 2; omega)
        rw [hr1, hr2, hr3] at hsk
        omega
    · -- Case 1: e ≥ 3 => 2 * s1 ≤ s2 < se ≤ s1 + 4 => s1 = 3, s2 = 6, se = 7 => n = 11!
      have he3 : 3 ≤ e := by omega
      have hs2_div := he_div 2 (by omega)
      have hs1_lt_s2 : runEnd b 1 < runEnd b 2 := runEnd_strict_mono (a := b) (j := 1) (by omega)
      have hs2_ge : 2 * runEnd b 1 ≤ runEnd b 2 := by
        have hq : runEnd b 2 = runEnd b 1 * (runEnd b 2 / runEnd b 1) := by
          have hdm := Nat.div_add_mod (runEnd b 2) (runEnd b 1); omega
        have hq2 : 2 ≤ runEnd b 2 / runEnd b 1 := by
          by_cases h2 : 2 ≤ runEnd b 2 / runEnd b 1
          · exact h2
          · exfalso
            have hle1 : runEnd b 2 / runEnd b 1 ≤ 1 := by omega
            have := Nat.mul_le_mul_left (runEnd b 1) hle1
            omega
        have := Nat.mul_le_mul_left (runEnd b 1) hq2
        omega
      have hs2_lt_se : runEnd b 2 < runEnd b e := by
        have h2lt : runEnd b 2 < b.length := by
          have := runEnd_mono b (u := 2) (v := e) (by omega); omega
        have h23 : runEnd b 2 < runEnd b 3 := runEnd_strict_mono h2lt
        have := runEnd_mono b (u := 3) (v := e) he3
        omega
      have hn11 : b.length = 11 := by omega
      exact ⟨by omega, by omega⟩

end BarkerFrontier
