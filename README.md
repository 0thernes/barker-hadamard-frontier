# `barker-hadamard-frontier`

**A Zero-Mathlib Lean 4.35.0 Formalization of the Odd-Length Barker Classification and Kernel-Checked Reduction to Ryser's Circulant Hadamard Conjecture**

- **Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`)
- **ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)
- **Contact:** `0_0@0thernes.art` · [0thernes.art](https://0thernes.art) · [github.com/0thernes](https://github.com/0thernes)
- **Version:** `1.0.0` (2026-11-26)
- **Peer Review Status:** **Not peer reviewed.**
- **Upstream `formal-conjectures` Bridge:** Pinned to `google-deepmind/formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
  - Primary target: `FormalConjectures/Arxiv/2104.00502/BarkerSequence.lean` (`Arxiv.«2104.00502».barker_conjecture`)
  - Reduction hypothesis target: `FormalConjectures/Arxiv/2402.13202/CirculantHadamard.lean` (`CirculantHadamard.circulant_hadamard_conjecture`)

> **Epistemic Boundary (Read First):** This repository is **not peer reviewed** and does **not** claim an unconditional zero-Mathlib proof of Ryser's Circulant Hadamard Conjecture (`H_CirculantHadamard`) or the even-length Barker Conjecture (`n = 4u^2 >= 16`). Instead, it unconditionally proves all odd-length Barker sequences have length `n ∈ {1, 3, 5, 7, 11, 13}` (`T2f`), unconditionally proves the even-length Circulant Hadamard and perfect-square laws (`T1a`–`T1d`, `T3b`), and proves the exact kernel-checked reduction `H_CirculantHadamard → UpstreamBarkerConjecture` (`T3a`, `T3d`) with zero Mathlib and zero external imports. Mega-Atlas grand problems retired unconditionally: `0 / 1,900`.

---

## What Is Kernel-Verified Here (15 Palomar Comparator Targets)

All Lean proofs compile in **Lean 4.35.0 (`leanprover/lean4:v4.35.0`)** with **zero Mathlib**, zero `sorry`, zero `admit`, zero `native_decide` / `_native`, and zero custom axioms, audited across **six independent proof checkers** (`lean`, `leanchecker --fresh`, `leanchecker-paranoid`, `con-leche --verified`, `con-ron --verified`, `nanoda_bin`) plus live negative kernel rejection testing.

| Pillar | IDs | Theorems | Axioms |
|---|---|---|---|
| **Pillar 1** (`PeriodicEven.lean`) | `T1a`–`T1d` | Periodic mod-4 law $R_u(a) \equiv n \pmod 4$; impossibility of $n \equiv 2 \pmod 4$ ($n \ge 6$); even $n>2 \Rightarrow$ integer Circulant Hadamard matrix $M^\top M = n I$; perfect-square sum law $(\sum a_i)^2 = n$ | `[propext, Quot.sound]` |
| **Pillar 2** (`OddSymmetry.lean`, `OddClassification.lean`) | `T2a`–`T2f` | Exact odd autocorrelations; Turyn–Storer skew-symmetry & doubling law; Schmidt–Willms run lower bound $2 s_e - 3 \le n$ (involution half-count + 3-spacing bound); run upper bound $n \le s_1 + s_e + 1$ (one-step telescoping potential); complete odd classification $n \in \{1,3,5,7,11,13\}$ | `T2a`–`T2c`: `[propext, Quot.sound]`<br>`T2d`–`T2f`: `[propext, Classical.choice, Quot.sound]` |
| **Pillar 3** (`Reduction.lean`, `FormalConjecturesBridge.lean`) | `T3a`–`T3d`, `ALL` | Kernel-checked reduction `H_CirculantHadamard → BarkerConjectureStmt`; unconditional $n>13$ filter ($4 \mid n$, $n \ge 16$, $n = s^2$, Circulant Hadamard); verbatim upstream statement equivalence; bridged upstream reduction; combined 14-theorem package | `[propext, Classical.choice, Quot.sound]` |
| **Non-Vacuity & Adversarial Sharpness** (`WitnessesAndAdversarial.lean`) | — | Constructive witnesses for all 8 known Barker lengths $\{1,2,3,4,5,7,11,13\}$ and Circulant Hadamard orders $\{1,4\}$; refutation of `[1,1,1,1]`; direct non-existence of $n \in \{6,9,10,14,15\}$; sharpness witness of length $15$ with $\max |C_k| = 2$ | Standard Lean axioms only |

---

## Verbatim Lean 4.35.0 Axiom Audit (`results/lean_axioms.txt`)

Parity between `results/lean_axioms.txt` and the block below is machine-enforced by `scripts/check_readme_axioms.py`:

```text
'BarkerFrontier.Palomar.prove_t1a' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.Palomar.prove_t1b' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.Palomar.prove_t1c' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.Palomar.prove_t1d' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.Palomar.prove_t2a' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.Palomar.prove_t2b' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.Palomar.prove_t2c' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.Palomar.prove_t2d' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarkerFrontier.Palomar.prove_t2e' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarkerFrontier.Palomar.prove_t2f' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarkerFrontier.Palomar.prove_t3a' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarkerFrontier.Palomar.prove_t3b' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarkerFrontier.Palomar.prove_t3c' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarkerFrontier.Palomar.prove_t3d' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarkerFrontier.Palomar.prove_all_barker_theorems' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarkerFrontier.NonVacuity.all_known_witnesses_valid' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.NonVacuity.upstream_barker13_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarkerFrontier.NonVacuity.upstream_barker4_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarkerFrontier.AdversarialTests.not_barker_constant_four' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.AdversarialTests.no_barker_of_length_9' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarkerFrontier.AdversarialTests.no_barker_of_length_15' depends on axioms: [propext, Classical.choice, Quot.sound]
'BarkerFrontier.AdversarialTests.relaxing_bound_to_two_admits_length_15' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

---

## Independent Verification & Replication

See [`REPLICATION.md`](REPLICATION.md) for complete instructions, [`CLAIMS.md`](CLAIMS.md) for the full epistemic ledger, [`LIMITATIONS.md`](LIMITATIONS.md) for scope boundaries, and [`lean/STATEMENT_FIDELITY.md`](lean/STATEMENT_FIDELITY.md) for the line-by-line upstream `formal-conjectures` correspondence.

```bash
# 1. Six-kernel Lean 4.35.0 verification + Palomar Comparator + live negative test
bash scripts/verify_lean_six_kernels.sh

# 2. Independent exact-integer Python oracle (exhaustive to n = 16) + Hypothesis tests + axiom parity
python scripts/barker_oracle.py --max-n 16 --out results/barker_oracle_report.json
python scripts/check_readme_axioms.py
pytest tests/test_barker_oracle.py -v

# 3. Verify frozen PDF & arXiv tarball integrity
sha256sum -c CHECKSUMS.sha256
```

## License

- **Code & Lean formalizations:** Apache License 2.0 ([`LICENSE`](LICENSE))
- **Manuscript & documentation:** Creative Commons Attribution 4.0 International ([`LICENSE-DOCS`](LICENSE-DOCS))
