<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# ADR-0001: Zero-Mathlib Lean 4.35.0 Core, Six-Kernel Replay, and Explicit Reduction Boundary

- **Status:** Accepted
- **Date:** 2026-11-26
- **Author:** Alexander Stephen Donahue

## Context
The Barker Conjecture (`Arxiv.«2104.00502».barker_conjecture` in `google-deepmind/formal-conjectures` commit `9097e2f90e66`) is stated natively over `List Int`. Meanwhile, Ryser's Circulant Hadamard Conjecture (`CirculantHadamard.circulant_hadamard_conjecture`) is stated over Mathlib real matrices `Fin n → ℝ`, with an external Sept. 2026 Lean proof noted upstream. We needed to decide:
1. Whether to depend on Mathlib (~10 GB dependency graph, heavy compilation footprint, slower multi-kernel export) or build a self-contained zero-Mathlib Lean 4.35.0 development.
2. Whether to import external third-party Circulant Hadamard proofs or isolate Ryser's integer Circulant Hadamard Conjecture (`H_CirculantHadamard`) as an explicit reduction hypothesis.

## Decision
1. **Zero-Mathlib Lean 4.35.0 core:** Implement all definitions, Pillar 1 (`T1a`–`T1f`), Pillar 2 (`T2a`–`T2f`), Pillar 3 (`T3a`–`T3d`), upstream `List.zipWith` statement equivalence (`T3c`), and non-vacuity/adversarial witnesses with zero external Lean packages.
2. **Six independent proof checkers:** Replay `PalomarSolution` across `lean`, `leanchecker --fresh`, `leanchecker-paranoid --fresh`, `con-leche --verified`, `con-ron --verified`, and `nanoda_bin`, backed by the Palomar Comparator (`comparator.json`, 17 targets).
3. **Explicit reduction boundary:** Keep `H_CirculantHadamard` explicit in `T3a`/`T3d` rather than importing unverified external proofs or claiming an unconditional resolution of Ryser's conjecture.

## Consequences
- **Positive:** Sub-minute clean builds from scratch; rapid replay across all 6 independent proof checkers; 22 of 32 audited declarations use strictly `[propext, Quot.sound]` (zero `Classical.choice`); crystal-clear epistemic honesty.
- **Trade-off:** Matching Mathlib's `Matrix.circulant v` over `ℝ` relies on the canonical ring embedding `ℤ ↪ ℝ` documented in `lean/STATEMENT_FIDELITY.md` and `LIMITATIONS.md` rather than compiling Mathlib's `Real` library.
