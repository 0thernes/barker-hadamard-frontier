module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import BarkerFrontier

/-!
# Sovereign Challenge Contract (`Challenge.lean`)

Zero-`sorry` statement definitions for all 18 headline theorems (`T1a`–`T1h`, `T2a`–`T2f`,
`T3a`–`T3d`) plus the grand conjunction (`AllBarkerTheoremsStmt`) in `barker-hadamard-frontier`.
-/

@[expose] public section

namespace Challenge

open BarkerFrontier

def T1aStmt : Prop :=
  ∀ a : List Int, IsPmOneList a → ∀ u : Nat, u ≤ a.length →
    (periodicAutocorrelation a u - (a.length : Int)) % 4 = 0

def T1bStmt : Prop :=
  ∀ a : List Int, IsBarkerSequence a → a.length % 4 = 2 → a.length = 2

def T1cStmt : Prop :=
  ∀ a : List Int, IsBarkerSequence a → a.length % 2 = 0 → 2 < a.length →
    a.length % 4 = 0 ∧ IsIntCirculantHadamard a

def T1dStmt : Prop :=
  ∀ a : List Int, IsIntCirculantHadamard a →
    sumRange (fun i => a.getD i 0) 0 a.length * sumRange (fun i => a.getD i 0) 0 a.length =
      (a.length : Int)

def T1eStmt : Prop :=
  ∀ a : List Int, IsBarkerSequence a → a.length % 2 = 0 → 2 < a.length →
    (∃ u : Nat, 1 ≤ u ∧ a.length = 4 * u * u) ∧
    (∀ k : Nat, 0 < k → k < a.length → k % 2 = 0 → aperiodicAutocorrelation a k = 0) ∧
    (∀ k : Nat, 0 < k → k < a.length →
      aperiodicAutocorrelation a k + aperiodicAutocorrelation a (a.length - k) = 0)

def T1fStmt : Prop :=
  ∀ a : List Int, IsIntCirculantHadamard a → a.length % 2 = 0 →
    altSum a * altSum a = (a.length : Int) ∧
    evenCosetSum a * oddCosetSum a = 0 ∧
    evenCosetSum a * evenCosetSum a + oddCosetSum a * oddCosetSum a = (a.length : Int)

def T1gStmt : Prop :=
  ∀ a : List Int, IsIntCirculantHadamard a → ∀ d : Nat, 0 < d → a.length % d = 0 →
    sumRange (fun r => cosetSum a d r * cosetSum a d r) 0 d = (a.length : Int) ∧
    ∀ s : Nat, 0 < s → s < d →
      sumRange (fun r => cosetSum a d r * cosetSum a d ((r + s) % d)) 0 d = 0

def T1hStmt : Prop :=
  ∀ a : List Int, IsIntCirculantHadamard a → a.length ≠ 16

def T2aStmt : Prop :=
  ∀ a : List Int, IsBarkerSequence a → a.length % 2 = 1 →
    ∀ u : Nat, 0 < u → u < a.length →
      aperiodicAutocorrelation a u = if u % 2 = 1 then 0 else altSign ((a.length - 1) / 2)

def T2bStmt : Prop :=
  ∀ a : List Int, IsBarkerSequence a → a.length % 2 = 1 →
    ∀ k : Nat, k < a.length →
      a.getD k 0 * a.getD (a.length - 1 - k) 0 = altSign ((a.length - 1) / 2 + k)

def T2cStmt : Prop :=
  ∀ a : List Int, IsBarkerSequence a → a.length % 2 = 1 →
    ∀ k : Nat, 1 ≤ k → 2 * k + 2 < a.length →
      a.getD (k - 1) 0 * a.getD k 0 = a.getD (2 * k - 1) 0 * a.getD (2 * k) 0

def T2dStmt : Prop :=
  ∀ a : List Int, IsBarkerSequence a → a.length % 2 = 1 →
    5 < a.length → a.getD 0 0 = 1 → a.getD 1 0 = 1 →
    ∀ e : Nat, 2 ≤ e → runEnd a e ≤ a.length →
      runEnd a e % runEnd a 1 ≠ 0 →
      (∀ t : Nat, t < e → runEnd a t % runEnd a 1 = 0) →
      2 * runEnd a e - 3 ≤ a.length ∧ runEnd a e < a.length ∧ runEnd a e % 2 = 1

def T2eStmt : Prop :=
  ∀ a : List Int, IsBarkerSequence a → a.length % 2 = 1 →
    5 < a.length → a.getD 0 0 = 1 → a.getD 1 0 = 1 →
    ∀ e : Nat, 2 ≤ e → runEnd a e ≤ a.length →
      runEnd a e % runEnd a 1 ≠ 0 →
      (∀ t : Nat, t < e → runEnd a t % runEnd a 1 = 0) →
      a.length ≤ runEnd a 1 + runEnd a e + 1

def T2fStmt : Prop :=
  ∀ a : List Int, IsBarkerSequence a → a.length % 2 = 1 →
    (a.length = 1 ∨ a.length = 3 ∨ a.length = 5 ∨ a.length = 7 ∨ a.length = 11 ∨ a.length = 13) ∧
      a.length ≤ 13

def T3aStmt : Prop :=
  H_CirculantHadamard → BarkerConjectureStmt

def T3bStmt : Prop :=
  ∀ a : List Int, IsBarkerSequence a → 13 < a.length →
    (∃ u : Nat, 3 ≤ u ∧ a.length = 4 * u * u) ∧
      36 ≤ a.length ∧
      IsIntCirculantHadamard a ∧
      evenCosetSum a * oddCosetSum a = 0 ∧
      (∀ k : Nat, 0 < k → k < a.length → k % 2 = 0 → aperiodicAutocorrelation a k = 0)

def T3cStmt : Prop :=
  BarkerConjectureStmt ↔ UpstreamBridge.UpstreamBarkerConjecture

def T3dStmt : Prop :=
  H_CirculantHadamard → UpstreamBridge.UpstreamBarkerConjecture

def AllBarkerTheoremsStmt : Prop :=
  T1aStmt ∧ T1bStmt ∧ T1cStmt ∧ T1dStmt ∧ T1eStmt ∧ T1fStmt ∧ T1gStmt ∧ T1hStmt ∧
  T2aStmt ∧ T2bStmt ∧ T2cStmt ∧ T2dStmt ∧ T2eStmt ∧ T2fStmt ∧
  T3aStmt ∧ T3bStmt ∧ T3cStmt ∧ T3dStmt

end Challenge
