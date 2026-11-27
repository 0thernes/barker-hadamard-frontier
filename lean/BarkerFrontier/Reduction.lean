module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import BarkerFrontier.PeriodicEven
public import BarkerFrontier.OddClassification

/-!
# Pillar 3: Sovereign Kernel-Checked Reduction & Unconditional Structural Filter

Combines Pillar 1 (even-length Circulant Hadamard reduction & square law) and
Pillar 2 (complete odd-length Barker classification `n ∈ {1, 3, 5, 7, 11, 13}`) to prove:

- `T3a` (`barker_reduced_to_circulant_hadamard`): Exact kernel-checked problem reduction
  `H_CirculantHadamard → BarkerConjectureStmt`.
- `T3b` (`barker_unconditional_length_filter`): Unconditionally (without assuming
  `H_CirculantHadamard`), every Barker sequence of length `n > 13` must satisfy
  `4 ∣ n`, `16 ≤ n`, `∃ s : Int, s * s = n`, and `IsIntCirculantHadamard a`.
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
    must be an integer Circulant Hadamard generator of order `n ≥ 16` with `4 ∣ n`
    and `n = (∑ a_i)^2` (hence `n = 4 * u^2` for some integer `u ≥ 2`). -/
theorem barker_unconditional_length_filter {a : List Int} (ha : IsBarkerSequence a)
    (hgt13 : 13 < a.length) :
    a.length % 4 = 0 ∧
      16 ≤ a.length ∧
      IsIntCirculantHadamard a ∧
      ∃ s : Int, s * s = (a.length : Int) := by
  have heven : a.length % 2 = 0 := by
    by_cases hodd : a.length % 2 = 1
    · have hle13 := (odd_barker_classification ha hodd).2
      omega
    · omega
  obtain ⟨h4, hcirc⟩ := even_barker_is_circulant_hadamard ha heven (by omega)
  have hsq := circulant_hadamard_length_is_square hcirc
  exact ⟨h4, by omega, hcirc, sumRange (fun i => a.getD i 0) 0 a.length, hsq⟩

/-- Immediate corollary of `T2f` and `T1b`: all odd lengths `> 13` and length `9`
    have no Barker sequences, and all lengths `≡ 2 (mod 4)` with `n ≥ 6` have none. -/
theorem barker_impossible_length_9 {a : List Int} (ha : IsBarkerSequence a) :
    a.length ≠ 9 := by
  intro h9
  have hcls := (odd_barker_classification ha (by omega)).1
  omega

theorem barker_impossible_mod4_eq2 {a : List Int} (ha : IsBarkerSequence a)
    (hmod : a.length % 4 = 2) (hgt2 : 2 < a.length) : False := by
  have h2 := even_mod_four_eq_two_impossible ha hmod
  omega

end BarkerFrontier
