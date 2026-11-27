module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import BarkerFrontier.FormalConjecturesBridge

/-!
# Non-Vacuity Witnesses & Adversarial Sharpness Tests

## Non-Vacuity (`NonVacuity`)
Kernel-checked constructive witnesses showing every premise in our theorems is
simultaneously satisfiable:
- All 8 known Barker sequence lengths `n ∈ {1, 2, 3, 4, 5, 7, 11, 13}` satisfy
  both `IsBarkerSequence` and `UpstreamBridge.UpstreamIsBarkerSequence`.
- Both known integer Circulant Hadamard orders `n ∈ {1, 4}` satisfy
  `IsIntCirculantHadamard`.

## Adversarial & Sharpness Tests (`AdversarialTests`)
- Direct refutation `¬ IsBarkerSequence [1, 1, 1, 1]` matching the upstream test
  `Arxiv.«2104.00502».not_isBarkerSequence_constant_four`.
- Explicit non-existence of Barker sequences of lengths `6`, `9`, `10`, `14`, and `15`
  derived from our general theorems (`T1b`, `T2f`).
- **Sharpness witness (`relaxing_bound_to_two_admits_length_15`)**: Relaxing the
  autocorrelation bound `|C_k| ≤ 1` to `|C_k| ≤ 2` strictly breaks the Barker
  length-13 barrier — witnessed concretely by a length-15 `±1` sequence with
  `max_{0 < k < 15} |C_k| = 2`.
-/

@[expose] public section

namespace BarkerFrontier

/-- Computable boolean checker for `IsPmOneList` and `IsBarkerSequence`. -/
def checkPmOne (a : List Int) : Bool :=
  a.all (fun x => decide (x = 1 ∨ x = -1))

def checkAutocorrLe (a : List Int) (bound : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    if k = 0 then true
    else decide (Int.natAbs (aperiodicAutocorrelation a k) ≤ bound) && checkAutocorrLe a bound k

def checkBarker (a : List Int) : Bool :=
  checkPmOne a && checkAutocorrLe a 1 a.length

theorem checkPmOne_sound {a : List Int} (h : checkPmOne a = true) : IsPmOneList a := by
  intro x hx
  unfold checkPmOne at h
  have hall := List.all_eq_true.mp h x hx
  exact of_decide_eq_true hall

theorem checkAutocorrLe_sound {a : List Int} {bound : Nat} :
    ∀ m : Nat, checkAutocorrLe a bound m = true →
      ∀ k : Nat, 0 < k → k < m → Int.natAbs (aperiodicAutocorrelation a k) ≤ bound := by
  intro m
  induction m with
  | zero => intro _ k _ hk; omega
  | succ r ih =>
    intro h k hk0 hkr
    unfold checkAutocorrLe at h
    cases r with
    | zero => omega
    | succ r' =>
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Bool.and_eq_true] at h
      by_cases hkeq : k = r' + 1
      · subst hkeq
        exact of_decide_eq_true h.1
      · exact ih h.2 k hk0 (by omega)

theorem checkBarker_sound {a : List Int} (h : checkBarker a = true) : IsBarkerSequence a := by
  unfold checkBarker at h
  rw [Bool.and_eq_true] at h
  exact ⟨checkPmOne_sound h.1, checkAutocorrLe_sound a.length h.2⟩

/-- Computable boolean checker for `IsIntCirculantHadamard`. -/
def checkGramRow (a : List Int) (i : Nat) : Nat → Bool
  | 0 => true
  | j + 1 =>
    decide (sumRange (fun r => circulantEntry a r i * circulantEntry a r j) 0 a.length =
      if i = j then (a.length : Int) else 0) && checkGramRow a i j

def checkGramAll (a : List Int) : Nat → Bool
  | 0 => true
  | i + 1 => checkGramRow a i a.length && checkGramAll a i

def checkCirculantHadamard (a : List Int) : Bool :=
  checkPmOne a && checkGramAll a a.length

theorem checkGramRow_sound {a : List Int} {i : Nat} :
    ∀ m : Nat, checkGramRow a i m = true →
      ∀ j : Nat, j < m →
        sumRange (fun r => circulantEntry a r i * circulantEntry a r j) 0 a.length =
          if i = j then (a.length : Int) else 0 := by
  intro m
  induction m with
  | zero => intro _ j hj; omega
  | succ r ih =>
    intro h j hj
    unfold checkGramRow at h
    rw [Bool.and_eq_true] at h
    by_cases hjeq : j = r
    · subst hjeq; exact of_decide_eq_true h.1
    · exact ih h.2 j (by omega)

theorem checkGramAll_sound {a : List Int} :
    ∀ m : Nat, checkGramAll a m = true →
      ∀ i j : Nat, i < m → j < a.length →
        sumRange (fun r => circulantEntry a r i * circulantEntry a r j) 0 a.length =
          if i = j then (a.length : Int) else 0 := by
  intro m
  induction m with
  | zero => intro _ i _ hi; omega
  | succ r ih =>
    intro h i j hi hj
    unfold checkGramAll at h
    rw [Bool.and_eq_true] at h
    by_cases hieq : i = r
    · subst hieq; exact checkGramRow_sound a.length h.1 j hj
    · exact ih h.2 i j (by omega) hj

theorem checkCirculantHadamard_sound {a : List Int} (h : checkCirculantHadamard a = true) :
    IsIntCirculantHadamard a := by
  unfold checkCirculantHadamard at h
  rw [Bool.and_eq_true] at h
  exact ⟨checkPmOne_sound h.1, checkGramAll_sound a.length h.2⟩

namespace NonVacuity

def barker1  : List Int := [1]
def barker2  : List Int := [1, 1]
def barker3  : List Int := [1, 1, -1]
def barker4  : List Int := [1, 1, 1, -1]
def barker5  : List Int := [1, 1, 1, -1, 1]
def barker7  : List Int := [1, 1, 1, -1, -1, 1, -1]
def barker11 : List Int := [1, 1, 1, -1, -1, -1, 1, -1, -1, 1, -1]
def barker13 : List Int := [1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, -1, 1]

theorem barker1_valid  : IsBarkerSequence barker1  := checkBarker_sound (by decide)
theorem barker2_valid  : IsBarkerSequence barker2  := checkBarker_sound (by decide)
theorem barker3_valid  : IsBarkerSequence barker3  := checkBarker_sound (by decide)
theorem barker4_valid  : IsBarkerSequence barker4  := checkBarker_sound (by decide)
theorem barker5_valid  : IsBarkerSequence barker5  := checkBarker_sound (by decide)
theorem barker7_valid  : IsBarkerSequence barker7  := checkBarker_sound (by decide)
theorem barker11_valid : IsBarkerSequence barker11 := checkBarker_sound (by decide)
theorem barker13_valid : IsBarkerSequence barker13 := checkBarker_sound (by decide)

theorem upstream_barker13_valid : UpstreamBridge.UpstreamIsBarkerSequence barker13 :=
  (UpstreamBridge.isBarkerSequence_iff_upstream barker13).mp barker13_valid

theorem upstream_barker4_valid : UpstreamBridge.UpstreamIsBarkerSequence barker4 :=
  (UpstreamBridge.isBarkerSequence_iff_upstream barker4).mp barker4_valid

theorem circulant_hadamard_order1_valid : IsIntCirculantHadamard barker1 :=
  checkCirculantHadamard_sound (by decide)

theorem circulant_hadamard_order4_valid : IsIntCirculantHadamard barker4 :=
  checkCirculantHadamard_sound (by decide)

/-- Combined non-vacuity witness certifying all 8 known Barker lengths and both
    known Circulant Hadamard orders simultaneously. -/
theorem all_known_witnesses_valid :
    IsBarkerSequence barker1 ∧
    IsBarkerSequence barker2 ∧
    IsBarkerSequence barker3 ∧
    IsBarkerSequence barker4 ∧
    IsBarkerSequence barker5 ∧
    IsBarkerSequence barker7 ∧
    IsBarkerSequence barker11 ∧
    IsBarkerSequence barker13 ∧
    IsIntCirculantHadamard barker1 ∧
    IsIntCirculantHadamard barker4 :=
  ⟨barker1_valid, barker2_valid, barker3_valid, barker4_valid,
   barker5_valid, barker7_valid, barker11_valid, barker13_valid,
   circulant_hadamard_order1_valid, circulant_hadamard_order4_valid⟩

end NonVacuity

namespace AdversarialTests

/-- Matches upstream `Arxiv.«2104.00502».not_isBarkerSequence_constant_four`. -/
theorem not_barker_constant_four : ¬ IsBarkerSequence [1, 1, 1, 1] := by
  intro ha
  have h1 := ha.2 1 (by omega) (by decide)
  have hval : Int.natAbs (aperiodicAutocorrelation [1, 1, 1, 1] 1) = 3 := by decide
  omega

/-- No Barker sequence of length 6, 9, 10, 14, or 15 exists (derived directly from T1b and T2f). -/
theorem no_barker_of_length_6 (a : List Int) (ha : IsBarkerSequence a) : a.length ≠ 6 := by
  intro h6; exact barker_impossible_mod4_eq2 ha (by omega) (by omega)

theorem no_barker_of_length_9 (a : List Int) (ha : IsBarkerSequence a) : a.length ≠ 9 :=
  barker_impossible_length_9 ha

theorem no_barker_of_length_10 (a : List Int) (ha : IsBarkerSequence a) : a.length ≠ 10 := by
  intro h10; exact barker_impossible_mod4_eq2 ha (by omega) (by omega)

theorem no_barker_of_length_14 (a : List Int) (ha : IsBarkerSequence a) : a.length ≠ 14 := by
  intro h14; exact barker_impossible_mod4_eq2 ha (by omega) (by omega)

theorem no_barker_of_length_15 (a : List Int) (ha : IsBarkerSequence a) : a.length ≠ 15 := by
  intro h15
  have hle := (odd_barker_classification ha (by omega)).2
  omega

/-- Sharpness sequence of length 15 with `±1` entries and `|C_k| ≤ 2` for every `0 < k < 15`. -/
def relaxedBound2Seq15 : List Int :=
  [1, -1, -1, 1, -1, 1, -1, -1, 1, 1, -1, -1, -1, -1, -1]

/-- **Adversarial Sharpness Theorem:**
    Relaxing the Barker autocorrelation bound `|C_k| ≤ 1` to `|C_k| ≤ 2` admits an
    odd-length sequence of length `15 > 13` (proving the `|C_k| ≤ 1` hypothesis in
    `T2f` and `T3a` is strictly sharp). -/
theorem relaxing_bound_to_two_admits_length_15 :
    relaxedBound2Seq15.length = 15 ∧
    IsPmOneList relaxedBound2Seq15 ∧
    (∀ k : Nat, 0 < k → k < relaxedBound2Seq15.length →
      Int.natAbs (aperiodicAutocorrelation relaxedBound2Seq15 k) ≤ 2) ∧
    ¬ IsBarkerSequence relaxedBound2Seq15 := by
  refine ⟨rfl, checkPmOne_sound (by decide),
    checkAutocorrLe_sound relaxedBound2Seq15.length (by decide), ?_⟩
  intro hb
  exact no_barker_of_length_15 relaxedBound2Seq15 hb rfl

end AdversarialTests

end BarkerFrontier
