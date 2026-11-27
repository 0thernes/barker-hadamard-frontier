module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import BarkerFrontier.PeriodicEven

/-!
# Pillar 2 (Part 1): Odd-Length Barker Symmetries (Turyn & Storer 1961, Lemma 2)

Proves in pure zero-Mathlib Lean 4.35.0:
- Normalization symmetries (`flipSign`, `altFlip`) preserve `IsBarkerSequence` and `length`.
- `T2a` (`odd_autocorr_exact`): For odd-length Barker sequences, `C(u) = 0` for odd `u` and
  `C(u) = (-1)^((n-1)/2)` for even `u` (`0 < u < n`).
- `T2b` (`odd_skew_symmetry`, Turyn–Storer Lemma 2(i)):
  `a[k] * a[n - 1 - k] = (-1)^((n-1)/2 + k)` for all `0 ≤ k < n`.
- `T2c` (`odd_doubling_law`, Turyn–Storer Lemma 2(ii)):
  `a[k - 1] * a[k] = a[2k - 1] * a[2k]` for all `1 ≤ k ≤ (n - 3)/2`.
-/

@[expose] public section

namespace BarkerFrontier

/-- Global sign flip `a_i ↦ -a_i`. -/
def flipSign (a : List Int) : List Int :=
  a.map (fun x => -x)

/-- Alternating sign flip `a_i ↦ (-1)^i a_i`. -/
def altFlip (a : List Int) : List Int :=
  (List.range a.length).map (fun i => altSign i * a.getD i 0)

theorem flipSign_length (a : List Int) : (flipSign a).length = a.length := by
  simp [flipSign]

theorem flipSign_getD (a : List Int) (i : Nat) (hi : i < a.length) :
    (flipSign a).getD i 0 = - a.getD i 0 := by
  simp [flipSign, List.getD, List.getElem?_map, List.getElem?_eq_getElem hi]

theorem flipSign_isBarker {a : List Int} (ha : IsBarkerSequence a) :
    IsBarkerSequence (flipSign a) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [flipSign, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rcases ha.1 y hy with rfl | rfl <;> decide
  · intro k hk hlt
    rw [flipSign_length] at hlt
    have heq : aperiodicAutocorrelation (flipSign a) k = aperiodicAutocorrelation a k := by
      rw [aperiodicAutocorrelation_eq_sumRange, aperiodicAutocorrelation_eq_sumRange, flipSign_length]
      apply sumRange_congr
      intro i hi
      simp only [Nat.zero_add]
      rw [flipSign_getD a i (by omega), flipSign_getD a (i + k) (by omega), Int.neg_mul_neg]
    rw [heq]
    exact ha.2 k hk hlt

theorem altFlip_length (a : List Int) : (altFlip a).length = a.length := by
  simp [altFlip]

theorem altFlip_getD (a : List Int) (i : Nat) (hi : i < a.length) :
    (altFlip a).getD i 0 = altSign i * a.getD i 0 := by
  simp [altFlip, List.getD, List.getElem?_map, List.getElem?_range hi]

theorem altFlip_isBarker {a : List Int} (ha : IsBarkerSequence a) :
    IsBarkerSequence (altFlip a) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [altFlip, List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact pm_one_mul (altSign_pm_one i) (getD_pm_one ha.1 hi)
  · intro k hk hlt
    rw [altFlip_length] at hlt
    have heq : aperiodicAutocorrelation (altFlip a) k =
        altSign k * aperiodicAutocorrelation a k := by
      rw [aperiodicAutocorrelation_eq_sumRange, aperiodicAutocorrelation_eq_sumRange, altFlip_length,
          ← sumRange_mul_left]
      apply sumRange_congr
      intro i hi
      simp only [Nat.zero_add]
      rw [altFlip_getD a i (by omega), altFlip_getD a (i + k) (by omega), altSign_add]
      have hsq : altSign i * altSign i = 1 := altSign_sq i
      calc
        altSign i * a.getD i 0 * (altSign i * altSign k * a.getD (i + k) 0)
            = (altSign i * altSign i) * (altSign k * (a.getD i 0 * a.getD (i + k) 0)) := by
              have hA : altSign i * a.getD i 0 * (altSign i * altSign k * a.getD (i + k) 0) =
                  altSign i * (altSign i * altSign k) * (a.getD i 0 * a.getD (i + k) 0) := by
                rw [Int.mul_assoc, Int.mul_left_comm (a.getD i 0), ← Int.mul_assoc (altSign i)]
              rw [hA, ← Int.mul_assoc (altSign i) (altSign i), Int.mul_assoc (altSign i * altSign i)]
        _ = altSign k * (a.getD i 0 * a.getD (i + k) 0) := by rw [hsq, Int.one_mul]
    rw [heq]
    have hbound := ha.2 k hk hlt
    rcases altSign_pm_one k with h1 | hm1
    · rw [h1, Int.one_mul]; exact hbound
    · rw [hm1]; simpa using hbound

/-- Every Barker sequence of length `≥ 2` can be normalized to `a[0] = 1` and `a[1] = 1`
    without changing length or the Barker property. -/
theorem exists_normalized_barker {a : List Int} (ha : IsBarkerSequence a) (hge : 2 ≤ a.length) :
    ∃ b : List Int, IsBarkerSequence b ∧ b.length = a.length ∧ b.getD 0 0 = 1 ∧ b.getD 1 0 = 1 := by
  have h1 : ∃ a1 : List Int, IsBarkerSequence a1 ∧ a1.length = a.length ∧ a1.getD 0 0 = 1 := by
    rcases getD_pm_one ha.1 (i := 0) (by omega) with h0 | h0
    · exact ⟨a, ha, rfl, h0⟩
    · refine ⟨flipSign a, flipSign_isBarker ha, flipSign_length a, ?_⟩
      rw [flipSign_getD a 0 (by omega), h0]; decide
  obtain ⟨a1, ha1, hlen1, h01⟩ := h1
  rcases getD_pm_one ha1.1 (i := 1) (by omega) with h11 | h11
  · exact ⟨a1, ha1, hlen1, h01, h11⟩
  · refine ⟨altFlip a1, altFlip_isBarker ha1, by rw [altFlip_length, hlen1], ?_, ?_⟩
    · rw [altFlip_getD a1 0 (by omega), h01]; decide
    · rw [altFlip_getD a1 1 (by omega), h11]; decide

/-- **Theorem T2a (`odd_autocorr_exact`):**
    For an odd-length Barker sequence `a` of length `n` and `0 < u < n`:
    - `u` odd  ⇒ `C(a, u) = 0`
    - `u` even ⇒ `C(a, u) = (-1)^((n-1)/2)`. -/
theorem odd_autocorr_exact {a : List Int} (ha : IsBarkerSequence a) (hodd : a.length % 2 = 1)
    {u : Nat} (hu : 0 < u) (hult : u < a.length) :
    aperiodicAutocorrelation a u =
      if u % 2 = 1 then 0 else altSign ((a.length - 1) / 2) := by
  by_cases huo : u % 2 = 1
  · simp only [huo, ↓reduceIte]
    rw [aperiodicAutocorrelation_eq_sumRange]
    apply sumRange_eq_zero_of_even_abs_le_one
    · intro i hi
      simp only [Nat.zero_add]
      exact pm_one_mul (getD_pm_one ha.1 (by omega)) (getD_pm_one ha.1 (by omega))
    · omega
    · rw [← aperiodicAutocorrelation_eq_sumRange]
      exact ha.2 u hu hult
  · simp only [huo, ↓reduceIte]
    have hnu : aperiodicAutocorrelation a (a.length - u) = 0 := by
      rw [aperiodicAutocorrelation_eq_sumRange]
      apply sumRange_eq_zero_of_even_abs_le_one
      · intro i hi
        simp only [Nat.zero_add]
        exact pm_one_mul (getD_pm_one ha.1 (by omega)) (getD_pm_one ha.1 (by omega))
      · omega
      · rw [← aperiodicAutocorrelation_eq_sumRange]
        exact ha.2 (a.length - u) (by omega) (by omega)
    have hper := periodic_autocorr_mod_four ha.1 (u := u) (by omega)
    rw [periodic_eq_aperiodic_add a u (by omega), hnu, Int.add_zero] at hper
    have habs := ha.2 u hu hult
    unfold altSign
    by_cases hm : ((a.length - 1) / 2) % 2 = 0 <;> simp only [hm, ↓reduceIte] <;> omega

/-- Product of the `n - u` correlation terms `a[i] * a[i + u]` for `0 ≤ u < n`. -/
def corrProd (a : List Int) (u : Nat) : Int :=
  prodRange (fun i => a.getD i 0 * a.getD (i + u) 0) 0 (a.length - u)

theorem corrProd_eq_altSign {a : List Int} (ha : IsBarkerSequence a) (hodd : a.length % 2 = 1)
    {u : Nat} (hult : u < a.length) :
    ∃ t : Nat,
      aperiodicAutocorrelation a u + 2 * (t : Int) = ((a.length - u : Nat) : Int) ∧
      corrProd a u = altSign t := by
  unfold corrProd
  rw [aperiodicAutocorrelation_eq_sumRange]
  apply sumRange_prodRange_parity
  intro i hi
  simp only [Nat.zero_add]
  exact pm_one_mul (getD_pm_one ha.1 (by omega)) (getD_pm_one ha.1 (by omega))

theorem corrProd_mul_succ {a : List Int} (ha : IsPmOneList a) {u : Nat} (hu : u + 1 < a.length) :
    corrProd a u * corrProd a (u + 1) = a.getD (a.length - 1 - u) 0 * a.getD u 0 := by
  unfold corrProd
  rw [prodRange_mul_fn, prodRange_mul_fn]
  have h1 : a.length - u = (a.length - (u + 1)) + 1 := by omega
  let k := a.length - (u + 1)
  have hL : prodRange (fun i => a.getD i 0) 0 (a.length - u) =
      prodRange (fun i => a.getD i 0) 0 k * a.getD k 0 := by
    rw [h1, prodRange]; simp [k]
  have hR : prodRange (fun i => a.getD (i + u) 0) 0 (a.length - u) =
      a.getD u 0 * prodRange (fun i => a.getD (i + (u + 1)) 0) 0 k := by
    rw [h1, prodRange_succ_left]
    simp only [Nat.zero_add]
    congr 1
    have hps : ∀ (g : Nat → Int) (lo d len : Nat),
        prodRange (fun i => g (i + d)) lo len = prodRange g (lo + d) len := by
      intro g lo d len
      induction len with
      | zero => rfl
      | succ j ihj =>
        simp only [prodRange, ihj]
        have : lo + j + d = lo + d + j := by omega
        rw [this]
    have hs := hps (fun i => a.getD (i + u) 0) 0 1 k
    simp only [Nat.zero_add] at hs
    rw [← hs]
    apply prodRange_congr
    intro i _
    congr 1; omega
  rw [hL, hR]
  have hsq1 : prodRange (fun i => a.getD i 0) 0 k * prodRange (fun i => a.getD i 0) 0 k = 1 :=
    prodRange_sq_eq_one (fun i hi => getD_pm_one ha (by omega))
  have hsq2 :
      prodRange (fun i => a.getD (i + (u + 1)) 0) 0 k *
        prodRange (fun i => a.getD (i + (u + 1)) 0) 0 k = 1 :=
    prodRange_sq_eq_one (fun i hi => getD_pm_one ha (by omega))
  let P1 := prodRange (fun i => a.getD i 0) 0 k
  let P2 := prodRange (fun i => a.getD (i + (u + 1)) 0) 0 k
  have hk : k = a.length - 1 - u := by omega
  rw [← hk]
  change (P1 * a.getD k 0 * (a.getD u 0 * P2)) * (P1 * P2) = a.getD k 0 * a.getD u 0
  have hrearr : (P1 * a.getD k 0 * (a.getD u 0 * P2)) * (P1 * P2) =
      (P1 * P1) * (P2 * P2) * (a.getD k 0 * a.getD u 0) := by
    have hstep1 : P1 * a.getD k 0 * (a.getD u 0 * P2) = (P1 * P2) * (a.getD k 0 * a.getD u 0) := by
      calc
        P1 * a.getD k 0 * (a.getD u 0 * P2)
            = P1 * (a.getD k 0 * (a.getD u 0 * P2)) := Int.mul_assoc _ _ _
        _ = P1 * (P2 * (a.getD k 0 * a.getD u 0)) := by
              rw [Int.mul_comm (a.getD u 0) P2, Int.mul_left_comm (a.getD k 0) P2]
        _ = (P1 * P2) * (a.getD k 0 * a.getD u 0) := (Int.mul_assoc _ _ _).symm
    have hstep2 : (P1 * P2) * (P1 * P2) = (P1 * P1) * (P2 * P2) := by
      rw [Int.mul_assoc, Int.mul_left_comm P2 P1, ← Int.mul_assoc P1 P1]
    rw [hstep1, Int.mul_right_comm, hstep2]
  rw [hrearr, hsq1, hsq2, Int.one_mul, Int.one_mul]

/-- **Theorem T2b (`odd_skew_symmetry`, Turyn & Storer 1961, Lemma 2(i)):**
    For every odd-length Barker sequence `a` of length `n` and `0 ≤ k < n`,
    `a[k] * a[n - 1 - k] = (-1)^((n - 1) / 2 + k)`. -/
theorem odd_skew_symmetry {a : List Int} (ha : IsBarkerSequence a) (hodd : a.length % 2 = 1)
    {k : Nat} (hk : k < a.length) :
    a.getD k 0 * a.getD (a.length - 1 - k) 0 = altSign ((a.length - 1) / 2 + k) := by
  by_cases hlast : k + 1 = a.length
  · -- k = n - 1: a[n-1] * a[0] = C(n-1)
    have h0 : a.length - 1 - k = 0 := by omega
    rw [h0]
    by_cases hn1 : a.length = 1
    · have hk0 : k = 0 := by omega
      subst hk0
      rw [pm_one_sq (getD_pm_one ha.1 (by omega)), hn1]
      decide
    · have hkpos : 0 < k := by omega
      have hkeven : k % 2 = 0 := by omega
      have hC := odd_autocorr_exact ha hodd hkpos (by omega)
      have hC1 : aperiodicAutocorrelation a k = a.getD 0 0 * a.getD k 0 := by
        rw [aperiodicAutocorrelation_eq_sumRange]
        have hlen : a.length - k = 1 := by omega
        rw [hlen]
        simp [sumRange]
      rw [hC1] at hC
      rw [Int.mul_comm, hC]
      simp only [show ¬(k % 2 = 1) by omega, ↓reduceIte]
      rw [altSign_eq_iff_mod2]
      omega
  · -- k + 1 < n: use corrProd k * corrProd (k + 1)
    have hlt1 : k + 1 < a.length := by omega
    obtain ⟨t1, hs1, hp1⟩ := corrProd_eq_altSign ha hodd hk
    obtain ⟨t2, hs2, hp2⟩ := corrProd_eq_altSign ha hodd hlt1
    have hmul := corrProd_mul_succ ha.1 hlt1
    rw [Int.mul_comm (a.getD (a.length - 1 - k) 0)] at hmul
    rw [← hmul, hp1, hp2, ← altSign_add, altSign_eq_iff_mod2]
    have hC2 := odd_autocorr_exact ha hodd (u := k + 1) (by omega) hlt1
    by_cases hk0 : k = 0
    · subst hk0
      have hC0 : aperiodicAutocorrelation a 0 = (a.length : Int) := by
        rw [aperiodicAutocorrelation_eq_sumRange]
        have h1 :
            sumRange (fun i => a.getD i 0 * a.getD (i + 0) 0) 0 (a.length - 0) =
              sumRange (fun _ => (1 : Int)) 0 a.length := by
          simp only [Nat.sub_zero, Nat.add_zero]
          apply sumRange_congr
          intro i hi
          simp only [Nat.zero_add]
          exact pm_one_sq (getD_pm_one ha.1 hi)
        rw [h1, sumRange_const, Int.mul_one]
      rw [hC0] at hs1
      simp only [show (0 + 1) % 2 = 1 by decide, ↓reduceIte] at hC2
      rw [hC2] at hs2
      omega
    · have hC1 := odd_autocorr_exact ha hodd (u := k) (by omega) hk
      rw [hC1] at hs1
      rw [hC2] at hs2
      unfold altSign at hs1 hs2
      by_cases hko : k % 2 = 1 <;> by_cases hm : ((a.length - 1) / 2) % 2 = 0
      · have hk1 : ¬((k + 1) % 2 = 1) := by omega
        simp only [hko, hk1, hm, ↓reduceIte] at hs1 hs2; omega
      · have hk1 : ¬((k + 1) % 2 = 1) := by omega
        simp only [hko, hk1, hm, ↓reduceIte] at hs1 hs2; omega
      · have hk1 : (k + 1) % 2 = 1 := by omega
        simp only [hko, hk1, hm, ↓reduceIte] at hs1 hs2; omega
      · have hk1 : (k + 1) % 2 = 1 := by omega
        simp only [hko, hk1, hm, ↓reduceIte] at hs1 hs2; omega

/-- Folding identity for even shifts `u` (`2 ≤ u < n`, `u` even):
    `(-1)^((n-1)/2) * C(n - u + 1) = ∑_{k=0}^{u-2} a[k] * a[u - 2 - k] * (-1)^k`. -/
theorem odd_folded_autocorr {a : List Int} (ha : IsBarkerSequence a) (hodd : a.length % 2 = 1)
    {u : Nat} (hu2 : 2 ≤ u) (hult : u < a.length) (hueven : u % 2 = 0) :
    altSign ((a.length - 1) / 2) * aperiodicAutocorrelation a (a.length - u + 1) =
      sumRange (fun k => a.getD k 0 * a.getD (u - 2 - k) 0 * altSign k) 0 (u - 1) := by
  let m := (a.length - 1) / 2
  rw [aperiodicAutocorrelation_eq_sumRange, ← sumRange_mul_left]
  have hlen : a.length - (a.length - u + 1) = u - 1 := by omega
  rw [hlen]
  apply sumRange_congr
  intro k hk
  simp only [Nat.zero_add]
  have hidx : k + (a.length - u + 1) = a.length - 1 - (u - 2 - k) := by omega
  rw [hidx]
  have hsym := odd_skew_symmetry ha hodd (k := u - 2 - k) (by omega)
  have ha_sq : a.getD (u - 2 - k) 0 * a.getD (u - 2 - k) 0 = 1 :=
    pm_one_sq (getD_pm_one ha.1 (by omega))
  have ha_val : a.getD (a.length - 1 - (u - 2 - k)) 0 =
      a.getD (u - 2 - k) 0 * altSign (m + (u - 2 - k)) := by
    have hmul := congrArg (fun z => a.getD (u - 2 - k) 0 * z) hsym
    rw [← Int.mul_assoc, ha_sq, Int.one_mul] at hmul
    exact hmul
  rw [ha_val]
  have hsign : altSign m * altSign (m + (u - 2 - k)) = altSign k := by
    rw [altSign_add, ← Int.mul_assoc, altSign_sq, Int.one_mul, altSign_eq_iff_mod2]
    omega
  calc
    altSign m * (a.getD k 0 * (a.getD (u - 2 - k) 0 * altSign (m + (u - 2 - k))))
        = (a.getD k 0 * a.getD (u - 2 - k) 0) * (altSign m * altSign (m + (u - 2 - k))) := by
          simp only [Int.mul_assoc]
          rw [Int.mul_left_comm (altSign m), Int.mul_left_comm (altSign m)]
    _ = a.getD k 0 * a.getD (u - 2 - k) 0 * altSign k := by rw [hsign]

/-- Product of `altSign k` over `0 ≤ k < r` equals `altSign (r * (r - 1) / 2)`. -/
theorem prodRange_altSign (r : Nat) :
    prodRange altSign 0 r = altSign (r * (r - 1) / 2) := by
  induction r with
  | zero => rfl
  | succ k ih =>
    simp only [prodRange, Nat.zero_add, ih, ← altSign_add, altSign_eq_iff_mod2]
    have h1 : (k + 1) * k = k * (k - 1) + 2 * k := by
      cases k with
      | zero => rfl
      | succ j =>
        have : (j + 1 + 1) * (j + 1) = (j + 1) * j + 2 * (j + 1) := by
          rw [Nat.add_mul, Nat.mul_add]
          omega
        simpa using this
    have h2 : (k * (k - 1)) % 2 = 0 := by
      cases k with
      | zero => decide
      | succ j =>
        by_cases hj : j % 2 = 0
        · have : ((j + 1) * j) % 2 = 0 := by rw [Nat.mul_mod, hj]; simp
          simpa using this
        · have hjp : (j + 1) % 2 = 0 := by omega
          have : ((j + 1) * j) % 2 = 0 := by rw [Nat.mul_mod, hjp]; simp
          simpa using this
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub, h1]
    omega

/-- Key prefix-product identity: for `1 ≤ u ≤ (n - 1) / 2`,
    `∏_{k=0}^{2u - 2} a[k] = a[u - 1]`. -/
theorem odd_prefix_prod {a : List Int} (ha : IsBarkerSequence a) (hodd : a.length % 2 = 1)
    {u : Nat} (hu1 : 1 ≤ u) (hule : 2 * u < a.length) :
    prodRange (fun k => a.getD k 0) 0 (2 * u - 1) = a.getD (u - 1) 0 := by
  have hfold := odd_folded_autocorr ha hodd (u := 2 * u) (by omega) hule (by omega)
  have hC := odd_autocorr_exact ha hodd (u := a.length - 2 * u + 1) (by omega) (by omega)
  have hev : ¬((a.length - 2 * u + 1) % 2 = 1) := by omega
  simp only [hev, ↓reduceIte] at hC
  rw [hC, altSign_sq] at hfold
  -- Split sumRange over 0..(2u - 1) into [0, u-1), {u-1}, [u, 2u-1)
  have hsplit1 : 2 * u - 1 = (u - 1) + 1 + (u - 1) := by omega
  rw [hsplit1, sumRange_add_split, sumRange_add_split] at hfold
  simp only [Nat.zero_add, Nat.add_zero, sumRange, Int.zero_add] at hfold
  -- Middle term at k = u - 1
  have hmid : a.getD (u - 1) 0 * a.getD (2 * u - 2 - (u - 1)) 0 * altSign (u - 1) =
      altSign (u - 1) := by
    have : 2 * u - 2 - (u - 1) = u - 1 := by omega
    rw [this, pm_one_sq (getD_pm_one ha.1 (by omega)), Int.one_mul]
  rw [hmid] at hfold
  -- Second half equals first half by reversing
  have hhalf :
      sumRange (fun k => a.getD k 0 * a.getD (2 * u - 2 - k) 0 * altSign k) (u - 1 + 1) (u - 1) =
        sumRange (fun k => a.getD k 0 * a.getD (2 * u - 2 - k) 0 * altSign k) 0 (u - 1) := by
    have hs := sumRange_shift (fun k => a.getD k 0 * a.getD (2 * u - 2 - k) 0 * altSign k) 0 (u - 1 + 1) (u - 1)
    simp only [Nat.zero_add] at hs
    rw [← hs, ← sumRange_reverse (fun k => a.getD k 0 * a.getD (2 * u - 2 - k) 0 * altSign k) (u - 1)]
    apply sumRange_congr
    intro j hj
    simp only [Nat.zero_add]
    have hidx1 : j + (u - 1 + 1) = 2 * u - 2 - (u - 1 - 1 - j) := by omega
    have hidx2 : 2 * u - 2 - (j + (u - 1 + 1)) = u - 1 - 1 - j := by omega
    have hsgn : altSign (j + (u - 1 + 1)) = altSign (u - 1 - 1 - j) := by
      rw [altSign_eq_iff_mod2]; omega
    rw [hsgn, hidx2, hidx1, Int.mul_comm (a.getD (2 * u - 2 - (u - 1 - 1 - j)) 0)]
  rw [hhalf] at hfold
  let S := sumRange (fun k => a.getD k 0 * a.getD (2 * u - 2 - k) 0 * altSign k) 0 (u - 1)
  obtain ⟨t, hSt, hPt⟩ := sumRange_prodRange_parity
    (f := fun k => a.getD k 0 * a.getD (2 * u - 2 - k) 0 * altSign k)
    (lo := 0) (len := u - 1) (fun k hk =>
      pm_one_mul (pm_one_mul (getD_pm_one ha.1 (by omega)) (getD_pm_one ha.1 (by omega)))
        (altSign_pm_one (0 + k)))
  -- Determine t mod 2 from 1 = altSign (u-1) + 2*S and S + 2*t = u - 1
  have ht_mod : altSign t = altSign ((u - 1) * (u - 1 - 1) / 2) := by
    rw [altSign_eq_iff_mod2]
    have hS : 1 = altSign (u - 1) + 2 * S := by omega
    unfold altSign at hS
    by_cases hu_par : (u - 1) % 2 = 0
    · simp only [hu_par, ↓reduceIte] at hS
      have hS0 : S = 0 := by omega
      have hu2t : u - 1 = 2 * t := by omega
      rw [hu2t]
      cases t with
      | zero => decide
      | succ q =>
        have hmul : 2 * (q + 1) * (2 * (q + 1) - 1) / 2 = (q + 1) * (2 * q + 1) := by
          have : 2 * (q + 1) * (2 * (q + 1) - 1) = 2 * ((q + 1) * (2 * q + 1)) := by
            have hsub : 2 * (q + 1) - 1 = 2 * q + 1 := by omega
            rw [hsub, Nat.mul_assoc]
          rw [this, Nat.mul_div_right _ (by decide)]
        rw [hmul, Nat.mul_mod]
        have : (2 * q + 1) % 2 = 1 := by omega
        rw [this, Nat.mul_one, Nat.mod_mod]
    · simp only [hu_par, ↓reduceIte] at hS
      have hS1 : S = 1 := by omega
      have hu2t : u - 1 = 2 * t + 1 := by omega
      rw [hu2t]
      have hmul : (2 * t + 1) * (2 * t + 1 - 1) / 2 = (2 * t + 1) * t := by
        have : (2 * t + 1) * (2 * t + 1 - 1) = 2 * ((2 * t + 1) * t) := by
          have hsub : 2 * t + 1 - 1 = 2 * t := by omega
          rw [hsub, Nat.mul_left_comm]
        rw [this, Nat.mul_div_right _ (by decide)]
      rw [hmul, Nat.mul_mod]
      have : (2 * t + 1) % 2 = 1 := by omega
      rw [this, Nat.one_mul, Nat.mod_mod]
  -- Cancel prodRange altSign from hPt
  rw [prodRange_mul_fn, prodRange_altSign, ht_mod] at hPt
  have hpair_prod : prodRange (fun k => a.getD k 0 * a.getD (2 * u - 2 - k) 0) 0 (u - 1) = 1 := by
    have hmul := congrArg (fun z => z * altSign ((u - 1) * (u - 1 - 1) / 2)) hPt
    rw [Int.mul_assoc, altSign_sq, Int.mul_one] at hmul
    exact hmul
  -- Rewrite prodRange a 0 (2u-1) using the same split
  rw [hsplit1, prodRange_add_split, prodRange_add_split]
  simp only [Nat.zero_add, prodRange, Int.one_mul]
  have htail :
      prodRange (fun k => a.getD k 0) (u - 1 + 1) (u - 1) =
        prodRange (fun k => a.getD (2 * u - 2 - k) 0) 0 (u - 1) := by
    rw [← prodRange_reverse (fun k => a.getD (2 * u - 2 - k) 0) (u - 1)]
    have hps : ∀ (g : Nat → Int) (lo d len : Nat),
        prodRange (fun i => g (i + d)) lo len = prodRange g (lo + d) len := by
      intro g lo d len
      induction len with
      | zero => rfl
      | succ j ihj =>
        simp only [prodRange, ihj]
        have : lo + j + d = lo + d + j := by omega
        rw [this]
    have hs := hps (fun k => a.getD k 0) 0 (u - 1 + 1) (u - 1)
    simp only [Nat.zero_add] at hs
    rw [← hs]
    apply prodRange_congr
    intro j hj
    simp only [Nat.zero_add]
    congr 1; omega
  rw [htail]
  rw [prodRange_mul_fn] at hpair_prod
  calc
    prodRange (fun k => a.getD k 0) 0 (u - 1) * a.getD (u - 1) 0 *
        prodRange (fun k => a.getD (2 * u - 2 - k) 0) 0 (u - 1)
        = (prodRange (fun k => a.getD k 0) 0 (u - 1) *
            prodRange (fun k => a.getD (2 * u - 2 - k) 0) 0 (u - 1)) * a.getD (u - 1) 0 := by
          rw [Int.mul_right_comm]
    _ = a.getD (u - 1) 0 := by rw [hpair_prod, Int.one_mul]

/-- **Theorem T2c (`odd_doubling_law`, Turyn & Storer 1961, Lemma 2(ii)):**
    For every odd-length Barker sequence `a` of length `n` and `1 ≤ k ≤ (n - 3) / 2`,
    `a[k - 1] * a[k] = a[2k - 1] * a[2k]`. -/
theorem odd_doubling_law {a : List Int} (ha : IsBarkerSequence a) (hodd : a.length % 2 = 1)
    {k : Nat} (hk1 : 1 ≤ k) (hk2 : 2 * k + 2 < a.length) :
    a.getD (k - 1) 0 * a.getD k 0 = a.getD (2 * k - 1) 0 * a.getD (2 * k) 0 := by
  have hp1 := odd_prefix_prod ha hodd (u := k) hk1 (by omega)
  have hp2 := odd_prefix_prod ha hodd (u := k + 1) (by omega) (by omega)
  have hstep : 2 * (k + 1) - 1 = (2 * k - 1) + 2 := by omega
  rw [hstep, prodRange, prodRange] at hp2
  simp only [Nat.zero_add] at hp2
  have hi1 : 2 * k - 1 + 1 = 2 * k := by omega
  have hi2 : k + 1 - 1 = k := by omega
  rw [hi1, hi2, hp1] at hp2
  have hmul := congrArg (fun z => a.getD (k - 1) 0 * z) hp2
  rw [Int.mul_assoc (a.getD (k - 1) 0), ← Int.mul_assoc (a.getD (k - 1) 0),
      pm_one_sq (getD_pm_one ha.1 (by omega)), Int.one_mul] at hmul
  exact hmul.symm

end BarkerFrontier
