# Epistemic Claims & Verification Ledger (`barker-hadamard-frontier`)

**Review Status:** Not peer reviewed.  
**Mega-Atlas Grand Problems Retired Unconditionally:** `0 / 1,900`.

## 1. Unconditionally Proved in Lean 4.35.0 (Zero Mathlib, Six Independent Kernels)

| Claim ID | Statement Summary | Lean Theorem (`PalomarSolution`) | Axioms |
|---|---|---|---|
| `T1a` | Periodic autocorrelation mod-4 law: $R_u(a) \equiv n \pmod 4$ for all $a \in \{\pm 1\}^n$ | `prove_t1a` | `propext, Quot.sound` |
| `T1b` | No Barker sequence has length $n \equiv 2 \pmod 4$ with $n \ge 6$ | `prove_t1b` | `propext, Quot.sound` |
| `T1c` | Every even Barker sequence of length $n > 2$ has $4 \mid n$ and generates an integer Circulant Hadamard matrix | `prove_t1c` | `propext, Quot.sound` |
| `T1d` | Every integer Circulant Hadamard generator satisfies $(\sum a_i)^2 = n$ (forcing $n = 4u^2$) | `prove_t1d` | `propext, Quot.sound` |
| `T2a` | Exact odd Barker autocorrelations: $C_u(a) = 0$ ($u$ odd), $(-1)^{(n-1)/2}$ ($u$ even) | `prove_t2a` | `propext, Quot.sound` |
| `T2b` | Turyn–Storer skew-symmetry: $a_k a_{n-1-k} = (-1)^{(n-1)/2 + k}$ | `prove_t2b` | `propext, Quot.sound` |
| `T2c` | Turyn–Storer doubling law: $a_{k-1} a_k = a_{2k-1} a_{2k}$ for $1 \le k$, $2k+2 < n$ | `prove_t2c` | `propext, Quot.sound` |
| `T2d` | Run lower bound (Schmidt–Willms Lemma 3): $2 s_e - 3 \le n$, $s_e < n$, $s_e$ odd | `prove_t2d` | `propext, Classical.choice, Quot.sound` |
| `T2e` | Run upper bound (Schmidt–Willms Lemma 4): $n \le s_1 + s_e + 1$ | `prove_t2e` | `propext, Classical.choice, Quot.sound` |
| `T2f` | Complete odd-length Barker classification: $n \in \{1, 3, 5, 7, 11, 13\}$ and $n \le 13$ | `prove_t2f` | `propext, Classical.choice, Quot.sound` |
| `T3b` | Unconditional $n > 13$ structural filter: $4 \mid n$, $n \ge 16$, $n = s^2$, Circulant Hadamard | `prove_t3b` | `propext, Classical.choice, Quot.sound` |
| `T3c` | Exact biconditional equivalence `BarkerConjectureStmt ↔ UpstreamBarkerConjecture` | `prove_t3c` | `propext, Classical.choice, Quot.sound` |
| `NonVacuity` | All 8 known Barker lengths $\{1,2,3,4,5,7,11,13\}$ and Circulant Hadamard orders $\{1,4\}$ certified | `NonVacuity.all_known_witnesses_valid` | `propext, Quot.sound` |
| `Adversarial` | Refutation of `[1,1,1,1]`, impossibility of $n \in \{6,9,10,14,15\}$, and length-15 sharpness witness for $|C_k| \le 2$ | `AdversarialTests.*` | `propext, Classical.choice, Quot.sound` |

## 2. Conditionally Proved (Kernel-Checked Problem Reduction)

| Claim ID | Statement Summary | Lean Theorem (`PalomarSolution`) | Explicit Hypothesis |
|---|---|---|---|
| `T3a` | `H_CirculantHadamard → BarkerConjectureStmt` | `prove_t3a` | `H_CirculantHadamard` (Ryser's integer Circulant Hadamard Conjecture) |
| `T3d` | `H_CirculantHadamard → UpstreamBarkerConjecture` | `prove_t3d` | `H_CirculantHadamard` |

## 3. Explicitly NOT Claimed

- **NOT claimed:** An unconditional zero-Mathlib proof of Ryser's Circulant Hadamard Conjecture (`H_CirculantHadamard`).
- **NOT claimed:** An unconditional zero-Mathlib elimination of even-length Barker sequences of length $n = 4u^2 \ge 16$ without `H_CirculantHadamard`.
- **NOT claimed:** Independent re-verification of external Circulant Hadamard preprints (such as `[OAI26a]` cited in `google-deepmind/formal-conjectures` commit `9097e2f90e66`).
- **NOT claimed:** Peer review or acceptance in a refereed journal.
