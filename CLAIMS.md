<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Epistemic Claims & Verification Ledger (`barker-hadamard-frontier`)

**Review Status:** Not peer reviewed.  
**Mega-Atlas Grand Problems Retired Unconditionally:** `0 / 1,900`.

## 1. Unconditionally Proved in Lean 4.35.0 (Zero Mathlib, Zero `Classical.choice`, Six Independent Kernels)

Every single declaration below depends **strictly on `[propext, Quot.sound]`** — **100% zero `Classical.choice`**, zero `sorryAx`, zero `_native` / `native_decide`, zero custom axioms:

| Claim ID | Statement Summary | Lean Theorem (`PalomarSolution`) | Axioms |
|---|---|---|---|
| `T1a` | Periodic autocorrelation mod-4 law: $R_u(a) \equiv n \pmod 4$ for all $a \in \{\pm 1\}^n$ | `prove_t1a` | `propext, Quot.sound` |
| `T1b` | No Barker sequence has length $n \equiv 2 \pmod 4$ with $n \ge 6$ | `prove_t1b` | `propext, Quot.sound` |
| `T1c` | Every even Barker sequence of length $n > 2$ has $4 \mid n$ and generates an integer Circulant Hadamard matrix | `prove_t1c` | `propext, Quot.sound` |
| `T1d` | Every integer Circulant Hadamard generator satisfies $(\sum a_i)^2 = n$ | `prove_t1d` | `propext, Quot.sound` |
| `T1e` | Every even Barker sequence ($n > 2$) satisfies $\exists u \ge 1, n = 4u^2$, $C_{2j}(a) = 0$, and $C_k(a) + C_{n-k}(a) = 0$ | `prove_t1e` | `propext, Quot.sound` |
| `T1f` | Turyn's 2-coset balance law for even Circulant Hadamard generators: $A(a)^2 = n$, $S_{\mathrm{even}}(a) S_{\mathrm{odd}}(a) = 0$, $S_{\mathrm{even}}^2 + S_{\mathrm{odd}}^2 = n$ | `prove_t1f` | `propext, Quot.sound` |
| `T1g` | General $d$-quotient folding law: for every divisor $d \mid n$ ($d > 0$), $\sum_{r=0}^{d-1} c_r^2 = n$ and $\sum_{r=0}^{d-1} c_r c_{(r+s)\bmod d} = 0$ ($0 < s < d$) | `prove_t1g` | `propext, Quot.sound` |
| `T1h` | Elementary algebraic impossibility of order-16 integer Circulant Hadamard matrices ($|a| \ne 16$, zero brute force) | `prove_t1h` | `propext, Quot.sound` |
| `T2a` | Exact odd Barker autocorrelations: $C_u(a) = 0$ ($u$ odd), $(-1)^{(n-1)/2}$ ($u$ even) | `prove_t2a` | `propext, Quot.sound` |
| `T2b` | Turyn–Storer skew-symmetry: $a_k a_{n-1-k} = (-1)^{(n-1)/2 + k}$ | `prove_t2b` | `propext, Quot.sound` |
| `T2c` | Turyn–Storer doubling law: $a_{k-1} a_k = a_{2k-1} a_{2k}$ for $1 \le k$, $2k+2 < n$ | `prove_t2c` | `propext, Quot.sound` |
| `T2d` | Run lower bound (Schmidt–Willms Lemma 3): $2 s_e - 3 \le n$, $s_e < n$, $s_e$ odd | `prove_t2d` | `propext, Quot.sound` |
| `T2e` | Run upper bound (Schmidt–Willms Lemma 4): $n \le s_1 + s_e + 1$ | `prove_t2e` | `propext, Quot.sound` |
| `T2f` | Complete odd-length Barker classification: $n \in \{1, 3, 5, 7, 11, 13\}$ and $n \le 13$ | `prove_t2f` | `propext, Quot.sound` |
| `T3b` | Unconditional $n > 13$ structural filter: $4 \mid n$, $n \ge 36$, $n = 4u^2$ ($u \ge 3$), CH, $S_{\mathrm{even}} S_{\mathrm{odd}} = 0$, $C_{2j} = 0$ (unconditionally eliminating every $14 \le n \le 35$) | `prove_t3b` | `propext, Quot.sound` |
| `T3c` | Constructive biconditional equivalence `BarkerConjectureStmt ↔ UpstreamBarkerConjecture` (targets the local zero-Mathlib replica; external correspondence to commit `9097e2f90e66` inspected side by side in `lean/STATEMENT_FIDELITY.md`) | `prove_t3c` | `propext, Quot.sound` |
| `NonVacuity` | All known Barker lengths $\{0,1,2,3,4,5,7,11,13\}$, CH orders $\{1,4\}$, $n=4$ coset balance $(2,0)$ & $d=2$ quotient folding, and $n=13$ run endpoints $(5,7,2)$ | `NonVacuity.*` (7 decls) | `propext, Quot.sound` |
| `Adversarial` | Refutations of $n \le 12$, $\mathrm{CH} \le 3$, $[1,1,1,1]$, order-16 CH, every Barker length $14 \le n \le 35$ plus $\{6,8,9,10,12\}$, and length-15 sharpness witness ($\max |C_k| = 2$) | `AdversarialTests.*` (14 decls) | `propext, Quot.sound` |

## 2. Conditionally Proved (Kernel-Checked Problem Reduction)

| Claim ID | Statement Summary | Lean Theorem (`PalomarSolution`) | Explicit Hypothesis |
|---|---|---|---|
| `T3a` | `H_CirculantHadamard → BarkerConjectureStmt` | `prove_t3a` (`propext, Quot.sound`) | `H_CirculantHadamard` (Ryser's integer Circulant Hadamard Conjecture) |
| `T3d` | `H_CirculantHadamard → UpstreamBarkerConjecture` (targets the local zero-Mathlib replica; external correspondence documented in `lean/STATEMENT_FIDELITY.md`) | `prove_t3d` (`propext, Quot.sound`) | `H_CirculantHadamard` |

## 3. Exhaustive Four-Language Computational Verification (`[EXACT-COMP]`)

- Exact enumeration of all $2^{24}$ binary sequences ($n = 1..24$) for Barker validity and all $2^{20}$ binary sequences ($n = 1..20$) for integer Circulant Hadamard validity across safe stdlib Rust (`#![forbid(unsafe_code)]`), strict ISO C11 (`-Werror -Wpedantic -Wconversion -Wshadow` + 100k fuzz), exact Python, and `reference/naive_oracle.py`, frozen in `data/*.json` and timestamped via DigiCert RFC 3161 + 3-calendar Bitcoin OTS.

## 4. Explicitly NOT Claimed

- **NOT claimed:** An unconditional zero-Mathlib proof of Ryser's Circulant Hadamard Conjecture (`H_CirculantHadamard`).
- **NOT claimed:** An unconditional zero-Mathlib elimination of even-length Barker sequences of length $n = 4u^2 \ge 36$ ($u \ge 3$) without `H_CirculantHadamard`.
- **NOT claimed:** Independent re-verification of external Circulant Hadamard preprints (such as the Sept. 2026 proof cited in `google-deepmind/formal-conjectures` commit `9097e2f90e66`).
- **NOT claimed:** Peer review or acceptance in a refereed journal.

## 5. What Would Prove Us Wrong (Falsification Criteria)

Any single one of the following concrete artifacts would immediately falsify a headline claim and trigger a formal erratum/retraction in [`ERRATA.md`](ERRATA.md):
1. **Lean Soundness / Axiom Failure:** Any of the 6 independent Lean 4.35.0 proof checkers rejecting `PalomarSolution`, or `VerifyAxioms.lean` printing `Classical.choice`, `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `_native`, or any custom axiom on any of the 40 audited declarations.
2. **Statement-Fidelity Drift:** A concrete `a : List Int` that satisfies `google-deepmind/formal-conjectures`'s `Arxiv.«2104.00502».isBarkerSequence a` (commit `9097e2f90e66`) while failing `BarkerFrontier.UpstreamBridge.UpstreamIsBarkerSequence a` (or vice versa).
3. **Mathematical Counterexample:** Any odd-length Barker sequence of length $n \notin \{1,3,5,7,11,13\}$; any Barker sequence of length $14 \le n \le 35$; any integer Circulant Hadamard matrix of order $16$; any even Barker sequence ($n > 2$) with $n \ne 4u^2$ or $S_{\mathrm{even}}(a) S_{\mathrm{odd}}(a) \ne 0$; or any discrepancy between Lean, Rust, ISO C11, and Python counts for $n \le 24$.
4. **Provenance / Citation Tamper:** Any SHA-256 mismatch in `MANIFEST.sha256` / `data/MANIFEST.sha256`, any failure of `scripts/stamp_timestamps.py --verify --negative-test`, or any broken/retracted citation in `scripts/check_citations.py --live`.
