module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import Challenge

/-!
# Sovereign Proof Implementation (`Solution.lean`)

Zero-`sorry`, zero-Mathlib, zero-`Classical.choice` Lean 4.35.0 proofs discharging all
18 headline theorems and their grand conjunction (`19` Palomar targets) in `Challenge.lean`,
strictly within `[propext, Quot.sound]`.
-/

namespace Solution

open BarkerFrontier Challenge

public theorem prove_t1a : T1aStmt :=
  fun _ ha _ hu => periodic_autocorr_mod_four ha hu

public theorem prove_t1b : T1bStmt :=
  fun _ ha hmod => even_mod_four_eq_two_impossible ha hmod

public theorem prove_t1c : T1cStmt :=
  fun _ ha heven hgt => even_barker_is_circulant_hadamard ha heven hgt

public theorem prove_t1d : T1dStmt :=
  fun _ h => circulant_hadamard_length_is_square h

public theorem prove_t1e : T1eStmt :=
  fun _ ha heven hgt => even_barker_four_times_square ha heven hgt

public theorem prove_t1f : T1fStmt :=
  fun _ h heven => circulant_hadamard_coset_balance h heven

public theorem prove_t1g : T1gStmt :=
  fun _ h _ hd hdiv => circulant_hadamard_quotient_folding h hd hdiv

public theorem prove_t1h : T1hStmt :=
  fun _ h => no_circulant_hadamard_of_order_16 h

public theorem prove_t2a : T2aStmt :=
  fun _ ha hodd _ hu hult => odd_autocorr_exact ha hodd hu hult

public theorem prove_t2b : T2bStmt :=
  fun _ ha hodd _ hk => odd_skew_symmetry ha hodd hk

public theorem prove_t2c : T2cStmt :=
  fun _ ha hodd _ hk1 hk2 => odd_doubling_law ha hodd hk1 hk2

public theorem prove_t2d : T2dStmt :=
  fun _ ha hodd hn5 h0 h1 _ he2 he_le he_nd he_div =>
    odd_run_lower_bound ha hodd hn5 h0 h1 he2 he_le he_nd he_div

public theorem prove_t2e : T2eStmt :=
  fun _ ha hodd hn5 h0 h1 _ he2 he_le he_nd he_div =>
    odd_run_upper_bound ha hodd hn5 h0 h1 he2 he_le he_nd he_div

public theorem prove_t2f : T2fStmt :=
  fun _ ha hodd => odd_barker_classification ha hodd

public theorem prove_t3a : T3aStmt :=
  barker_reduced_to_circulant_hadamard

public theorem prove_t3b : T3bStmt :=
  fun _ ha hgt13 => barker_unconditional_length_filter ha hgt13

public theorem prove_t3c : T3cStmt :=
  UpstreamBridge.barkerConjecture_iff_upstream

public theorem prove_t3d : T3dStmt :=
  UpstreamBridge.upstream_barker_reduced_to_circulant_hadamard

public theorem prove_all_barker_theorems : AllBarkerTheoremsStmt :=
  ⟨prove_t1a, prove_t1b, prove_t1c, prove_t1d, prove_t1e, prove_t1f, prove_t1g, prove_t1h,
   prove_t2a, prove_t2b, prove_t2c, prove_t2d, prove_t2e, prove_t2f,
   prove_t3a, prove_t3b, prove_t3c, prove_t3d⟩

end Solution
