module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import BarkerFrontier.Reduction

/-!
# Sovereign Upstream Statement Bridge (`google-deepmind/formal-conjectures`)

Pinned upstream commit:
- Repository: `https://github.com/google-deepmind/formal-conjectures`
- Commit SHA: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
- Primary target: `FormalConjectures/Arxiv/2104.00502/BarkerSequence.lean`
  - Declaration: `Arxiv.«2104.00502».barker_conjecture`
  - Upstream status: `@[category research open, AMS 5 11 94]`
- Linked reduction hypothesis target: `FormalConjectures/Arxiv/2402.13202/CirculantHadamard.lean`
  - Declaration: `CirculantHadamard.circulant_hadamard_conjecture`
  - Upstream note: Marked `@[category research solved]` in `formal-conjectures`
    pointing to external preprint `[OAI26a]` (Sept. 2026); NOT imported into this
    zero-Mathlib kernel.

This module proves definitional and logical equivalence between the zero-Mathlib
integer absolute-value formulation `Int.natAbs x ≤ 1` and the signed-inequality
formulation `-1 ≤ x ∧ x ≤ 1` matching Mathlib's `|x| ≤ 1` over `ℤ`, and exposes
the verbatim statement-matched Barker target `UpstreamBarkerConjecture`.
-/

@[expose] public section

namespace BarkerFrontier.UpstreamBridge

/-- Exact zero-Mathlib replica of `Arxiv.«2104.00502».aperiodicAutocorrelation`
    (character-for-character identical body: `(List.zipWith (· * ·) a (a.drop k)).sum`). -/
abbrev upstreamAperiodicAutocorrelation (a : List Int) (k : Nat) : Int :=
  (List.zipWith (· * ·) a (a.drop k)).sum

/-- Signed-inequality predicate `-1 ≤ x ∧ x ≤ 1` matching Mathlib `|x| ≤ 1` on `ℤ`. -/
def IntAbsLeOne (x : Int) : Prop :=
  -1 ≤ x ∧ x ≤ 1

/-- Exact biconditional equivalence between `Int.natAbs x ≤ 1` and `-1 ≤ x ∧ x ≤ 1`
    (strictly constructive: zero `Classical.choice`). -/
theorem natAbs_le_one_iff_intAbsLeOne (x : Int) :
    Int.natAbs x ≤ 1 ↔ IntAbsLeOne x := by
  unfold IntAbsLeOne
  cases x with
  | ofNat n =>
    cases n with
    | zero => exact ⟨fun _ => by decide, fun _ => by decide⟩
    | succ k =>
      cases k with
      | zero => exact ⟨fun _ => by decide, fun _ => by decide⟩
      | succ m =>
        constructor
        · intro h; simp only [Int.natAbs] at h; omega
        · intro ⟨_, h⟩; omega
  | negSucc n =>
    cases n with
    | zero => exact ⟨fun _ => by decide, fun _ => by decide⟩
    | succ m =>
      constructor
      · intro h; simp only [Int.natAbs] at h; omega
      · intro ⟨h, _⟩; omega

/-- Exact upstream Barker predicate (`Arxiv.«2104.00502».IsBarkerSequence`) using `-1 ≤ C_k ≤ 1`. -/
def UpstreamIsBarkerSequence (a : List Int) : Prop :=
  (∀ x ∈ a, x = 1 ∨ x = -1) ∧
    ∀ k : Nat, 0 < k → k < a.length → IntAbsLeOne (upstreamAperiodicAutocorrelation a k)

/-- Exact upstream Barker conjecture statement (`Arxiv.«2104.00502».barker_conjecture`). -/
def UpstreamBarkerConjecture : Prop :=
  ∀ a : List Int, UpstreamIsBarkerSequence a → a.length ≤ 13

/-- Kernel-checked predicate equivalence between sovereign `IsBarkerSequence` and
    `UpstreamIsBarkerSequence`. -/
theorem isBarkerSequence_iff_upstream (a : List Int) :
    IsBarkerSequence a ↔ UpstreamIsBarkerSequence a := by
  unfold IsBarkerSequence IsPmOneList UpstreamIsBarkerSequence
  constructor
  · intro ⟨hpm, hcor⟩
    refine ⟨hpm, fun k hk0 hkl => (natAbs_le_one_iff_intAbsLeOne _).mp (hcor k hk0 hkl)⟩
  · intro ⟨hpm, hcor⟩
    refine ⟨hpm, fun k hk0 hkl => (natAbs_le_one_iff_intAbsLeOne _).mpr (hcor k hk0 hkl)⟩

/-- Kernel-checked theorem equivalence between `BarkerConjectureStmt` and
    `UpstreamBarkerConjecture`. -/
theorem barkerConjecture_iff_upstream :
    BarkerConjectureStmt ↔ UpstreamBarkerConjecture := by
  unfold BarkerConjectureStmt UpstreamBarkerConjecture
  constructor
  · intro h a ha
    exact h a ((isBarkerSequence_iff_upstream a).mpr ha)
  · intro h a ha
    exact h a ((isBarkerSequence_iff_upstream a).mp ha)

/-- Bridged reduction directly targeting `UpstreamBarkerConjecture`. -/
theorem upstream_barker_reduced_to_circulant_hadamard :
    H_CirculantHadamard → UpstreamBarkerConjecture :=
  fun hCH => barkerConjecture_iff_upstream.mp (barker_reduced_to_circulant_hadamard hCH)

/-- Bridged unconditional odd-length classification directly on `UpstreamIsBarkerSequence`. -/
theorem upstream_odd_barker_classification {a : List Int} (ha : UpstreamIsBarkerSequence a)
    (hodd : a.length % 2 = 1) :
    (a.length = 1 ∨ a.length = 3 ∨ a.length = 5 ∨ a.length = 7 ∨ a.length = 11 ∨ a.length = 13) ∧
      a.length ≤ 13 :=
  odd_barker_classification ((isBarkerSequence_iff_upstream a).mpr ha) hodd

end BarkerFrontier.UpstreamBridge
