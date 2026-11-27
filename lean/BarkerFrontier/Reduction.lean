module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import BarkerFrontier.PeriodicEven
public import BarkerFrontier.OddClassification

/-!
# Pillar 3: Sovereign Kernel-Checked Reduction & Unconditional Structural Filter

Combines Pillar 1 (`T1a`–`T1f`: periodic mod-4 congruence, even-length Circulant
Hadamard reduction, perfect-square law `n = 4 u^2`, even-shift vanishing, and
2-coset balance `S_even * S_odd = 0`) and Pillar 2 (`T2a`–`T2f`: complete odd-length
Barker classification `n ∈ {1, 3, 5, 7, 11, 13}`) to prove:

- `T3a` (`barker_reduced_to_circulant_hadamard`): Exact kernel-checked problem reduction
  `H_CirculantHadamard → BarkerConjectureStmt`.
- `T3b` (`barker_unconditional_length_filter`): Unconditionally (without assuming
  `H_CirculantHadamard`), every Barker sequence of length `n > 13` must satisfy
  `∃ u : Nat, 2 ≤ u ∧ n = 4 * u * u`, `16 ≤ n`, `IsIntCirculantHadamard a`,
  `evenCosetSum a * oddCosetSum a = 0`, and `C_k(a) = 0` for all even `0 < k < n`.
-/

@[expose] public section

namespace BarkerFrontier

/-- **Theorem T3a (`barker_reduced_to_circulant_hadamard`):**
    Kernel-checked reduction of the Barker Conjecture (`Arxiv.2104.00502.barker_conjecture`)
    to Ryser's integer Circulant Hadamard Conjecture (`H_CirculantHadamard`). -/
theorem barker_reduced_to_circulant_hadamard :
    H_CirculantHadamard → BarkerConjectureStmt := by
  intro hCH a ha
  by_cases hodd : a.length % 2 = 1
  · exact (odd_barker_classification ha hodd).2
  · have heven : a.length % 2 = 0 := by omega
    by_cases hle2 : a.length ≤ 2
    · omega
    · have hgt2 : 2 < a.length := by omega
      have hcirc := (even_barker_is_circulant_hadamard ha heven hgt2).2
      have hle4 := hCH a hcirc
      omega

/-- **Theorem T3b (`barker_unconditional_length_filter`):**
    Unconditionally (zero external conjectures), any Barker sequence of length `n > 13`
    must be an integer Circulant Hadamard generator of length `n = 4 * u^2` (`u ≥ 2`,
    so `n ≥ 16`), with balanced 2-cosets (`evenCosetSum a * oddCosetSum a = 0`) and
    vanishing even-shift aperiodic autocorrelations. -/
theorem barker_unconditional_length_filter {a : List Int} (ha : IsBarkerSequence a)
    (hgt13 : 13 < a.length) :
    (∃ u : Nat, 2 ≤ u ∧ a.length = 4 * u * u) ∧
      16 ≤ a.length ∧
      IsIntCirculantHadamard a ∧
      evenCosetSum a * oddCosetSum a = 0 ∧
      (∀ k : Nat, 0 < k → k < a.length → k % 2 = 0 → aperiodicAutocorrelation a k = 0) := by
  have heven : a.length % 2 = 0 := by
    by_cases hodd : a.length % 2 = 1
    · have hle13 := (odd_barker_classification ha hodd).2
      omega
    · omega
  obtain ⟨_, hcirc⟩ := even_barker_is_circulant_hadamard ha heven (by omega)
  obtain ⟨⟨u, hu1, hlen⟩, hevzero, _⟩ := even_barker_four_times_square ha heven (by omega)
  obtain ⟨_, hcoset, _⟩ := circulant_hadamard_coset_balance hcirc heven
  have hu2 : 2 ≤ u := by
    rcases Nat.lt_or_ge u 2 with hlt | hge
    · have hu_eq1 : u = 1 := by omega
      rw [hu_eq1] at hlen; omega
    · exact hge
  exact ⟨⟨u, hu2, hlen⟩, by omega, hcirc, hcoset, hevzero⟩

/-- Immediate unconditional corollaries of `T1b`, `T1e`, and `T2f`. -/
theorem barker_impossible_length_9 {a : List Int} (ha : IsBarkerSequence a) :
    a.length ≠ 9 := by
  intro h9
  have hcls := (odd_barker_classification ha (by omega)).1
  omega

theorem barker_impossible_mod4_eq2 {a : List Int} (ha : IsBarkerSequence a)
    (hmod : a.length % 4 = 2) (hgt2 : 2 < a.length) : False := by
  have h2 := even_mod_four_eq_two_impossible ha hmod
  omega

theorem barker_impossible_non_four_sq {a : List Int} (ha : IsBarkerSequence a)
    (heven : a.length % 2 = 0) (hgt2 : 2 < a.length)
    (hnotsq : ∀ u : Nat, a.length ≠ 4 * u * u) : False := by
  obtain ⟨⟨u, _, hlen⟩, _, _⟩ := even_barker_four_times_square ha heven hgt2
  exact hnotsq u hlen

end BarkerFrontier
