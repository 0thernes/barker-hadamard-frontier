# `barker-hadamard-frontier`

[![Lean 4.35.0 Six-Kernel](https://img.shields.io/badge/Lean%204.35.0-6%20Kernels%20%C2%B7%200%20sorry%20%C2%B7%200%20Choice-0072B2)](results/lean_axioms.txt)
[![Palomar Targets](https://img.shields.io/badge/Palomar%20Comparator-19%20Targets-009E73)](lean/comparator.json)
[![4-Language Oracles](https://img.shields.io/badge/Oracles-Lean%20%7C%20Rust%20%7C%20C11%20%7C%20Python-7E22CE)](REPLICATION.md)
[![Timestamps](https://img.shields.io/badge/Provenance-RFC%203161%20%2B%20Bitcoin%20OTS-D55E00)](data/MANIFEST.sha256)
[![Build Standard](https://img.shields.io/badge/Build%20Standard-v1.2.0-1F2937)](repo.yaml)
[![License: Apache-2.0 / CC-BY-4.0](https://img.shields.io/badge/License-Apache--2.0%20%2F%20CC--BY--4.0-4B5563)](LICENSE)

**A Zero-Mathlib, Zero-`Classical.choice` Lean 4.35.0 Six-Kernel Formalization of the Odd-Length Barker Classification, Order-16 Circulant Hadamard Exclusion, and Reduction to Ryser's Conjecture**

- **Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`)
- **ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)
- **Contact:** `0_0@0thernes.art` · [0thernes.art](https://0thernes.art) · [github.com/0thernes](https://github.com/0thernes)
- **Version:** `1.0.0` (2026-11-27) · **Status:** active
- **Peer Review Status:** **Not peer reviewed.**
- **Local Upstream-Replica Bridge (`T3c`, `T3d`):** Replicates the statement of `google-deepmind/formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` locally without Mathlib (`UpstreamBridge.UpstreamBarkerConjecture`); Comparator checks `T3c`/`T3d` against the **local replica** only, and [`lean/STATEMENT_FIDELITY.md`](lean/STATEMENT_FIDELITY.md) provides a verbatim side-by-side comparison with the pinned upstream files:
  - Primary upstream reference: `FormalConjectures/Arxiv/2104.00502/BarkerSequence.lean` (`Arxiv.«2104.00502».barker_conjecture`, SHA-256 `b461185d220969981b3d9c4f1c7aca2f999976ba2590d28e24ddaff7e1728cbc`)
  - Reduction hypothesis reference: `FormalConjectures/Arxiv/2402.13202/CirculantHadamard.lean` (`CirculantHadamard.circulant_hadamard_conjecture`, SHA-256 `860fec3103fafd24d8174282eb5615c73ed92a4a8935481ffed6e8c294f39dec`)

> **Epistemic Boundary (Read First):** This repository is **not peer reviewed** and does **not** claim an unconditional zero-Mathlib proof of Ryser's Circulant Hadamard Conjecture (`H_CirculantHadamard`) or unconditional elimination of even Barker lengths `n = 4u^2 >= 36` (`u >= 3`). Instead, it unconditionally proves all odd-length Barker sequences have length `n ∈ {1, 3, 5, 7, 11, 13}` (`T2f`), unconditionally proves the even-length Circulant Hadamard, square-law `n = 4u^2`, even-shift vanishing, Turyn 2-coset balance, general `d`-quotient folding (`T1g`), and elementary algebraic order-16 Circulant Hadamard exclusion (`T1h`) — pushing the unconditional Barker length filter to **`n = 4u^2 >= 36`** (`T3b`, unconditionally refuting every length `14 <= n <= 35`) — and proves the kernel-checked equivalence (`T3c`) and reduction `H_CirculantHadamard → UpstreamBarkerConjecture` (`T3a`, `T3d`) targeting the **local zero-Mathlib replica** of the upstream conjecture (with external side-by-side comparison to commit `9097e2f90e66` in [`lean/STATEMENT_FIDELITY.md`](lean/STATEMENT_FIDELITY.md), outside Comparator's check), with **zero Mathlib and 100% zero `Classical.choice`** (`40/40` audited declarations strictly `[propext, Quot.sound]`). Mega-Atlas grand problems retired unconditionally: `0 / 1,900`.

![Exhaustive Barker counts n=1..24 and threshold sharpness n=13 vs n=15](docs/media/fig2_exhaustive_and_sharpness.png)

---

## What Is Kernel-Verified Here (19 Palomar Comparator Targets)

All Lean proofs compile in **Lean 4.35.0 (`leanprover/lean4:v4.35.0`)** with **zero Mathlib**, **100% zero `Classical.choice`** (`40/40` audited declarations strictly `[propext, Quot.sound]`), zero `sorry`, zero `admit`, zero `native_decide` / `_native`, and zero custom axioms, audited across **six independent proof checkers** (`lean`, `leanchecker --fresh`, `leanchecker-paranoid --fresh`, `con-leche --verified`, `con-ron --verified`, `nanoda_bin`) plus live negative kernel rejection testing.

| Pillar | IDs | Theorems | Axioms |
|---|---|---|---|
| **Pillar 1** (`PeriodicEven.lean`) | `T1a`–`T1h` | Periodic mod-4 law $R_u(a) \equiv n \pmod 4$; impossibility of $n \equiv 2 \pmod 4$ ($n \ge 6$); even $n>2 \Rightarrow$ integer Circulant Hadamard $M^\top M = n I_n$; square sum law $(\sum a_i)^2 = n$; $n = 4u^2$, $C_{2j}(a) = 0$, $C_k + C_{n-k} = 0$; Turyn 2-coset balance $A(a)^2 = n$, $S_{\mathrm{even}} S_{\mathrm{odd}} = 0$; **general $d$-quotient folding (`T1g`)**; **algebraic impossibility of order-16 CH (`T1h`)** | `[propext, Quot.sound]` (zero `Classical.choice`) |
| **Pillar 2** (`OddSymmetry.lean`, `OddClassification.lean`) | `T2a`–`T2f` | Exact odd autocorrelations; Turyn–Storer skew-symmetry & doubling law; Schmidt–Willms run lower bound $2 s_e - 3 \le n$ (involution half-count + 3-spacing); run upper bound $n \le s_1 + s_e + 1$ (one-step telescoping potential); complete odd classification $n \in \{1,3,5,7,11,13\}$ | `[propext, Quot.sound]` (zero `Classical.choice`) |
| **Pillar 3** (`Reduction.lean`, `FormalConjecturesBridge.lean`) | `T3a`–`T3d`, `ALL` | Kernel-checked reduction `H_CirculantHadamard → BarkerConjectureStmt`; unconditional $n>13 \Rightarrow n = 4u^2 \ge 36$ filter ($u \ge 3$, CH, $S_{\mathrm{even}} S_{\mathrm{odd}} = 0$, $C_{2j}=0$); local upstream-replica equivalence (`T3c`) and local-replica reduction (`T3d`, external comparison to commit `9097e2f90e66` in `lean/STATEMENT_FIDELITY.md`); combined 18-theorem package (`ALL`) | `[propext, Quot.sound]` (zero `Classical.choice`) |
| **Non-Vacuity & Sharpness** (`WitnessesAndAdversarial.lean`) | — | All Barker lengths $\{0,1,2,3,4,5,7,11,13\}$, CH orders $\{1,4\}$, $n=4$ coset balance $(2,0)$ & $d=2$ quotient folding, $n=13$ run endpoints $(5,7,2)$; sharp refutations of $n \le 12$, $\mathrm{CH} \le 3$, $[1,1,1,1]$, order-16 CH, every Barker length $14 \le n \le 35$ plus $\{6,8,9,10,12\}$; length-15 sharpness witness ($\max |C_k| = 2$) | **40/40 audited decls strictly `[propext, Quot.sound]`** |

---

## Quickstart

```bash
# 1. Run the zero-dependency Python quickstart demo
PYTHONPATH=src:. python examples/quickstart_demo.py

# 2. Verify all 19 Palomar targets across all 6 Lean 4.35.0 proof checkers (0 Classical.choice)
bash scripts/verify_lean_six_kernels.sh

# 3. Run the safe stdlib Rust verifier (exhaustive n<=24 Barker, n<=20 Circulant Hadamard)
cd rust && cargo test --release && cargo run --release -- --verify-all --json
```

## Usage

Full end-to-end reproduction (Lean 6-kernel, Rust, ISO C11 + 100k fuzzing, Python + Hypothesis + 6 surgical mutation killers + strict `repo.yaml` schema test, citation/retraction check, RFC 3161 + Bitcoin OTS timestamp check, 0-warning Tectonic PDF, clean-room arXiv tarball, and Build Standard v1.2.0 audit):

```bash
# Complete reproduction entry point
just reproduce

# Individual verification stages
just lean          # Zero-Mathlib, zero-Choice Lean 4.35.0 build, VerifyAxioms & leanchecker-paranoid
just rust          # Rust clippy -D warnings, release tests & exhaustive n<=24 scan
just c11           # Strict ISO C11 (-Werror -Wconversion -Wshadow) + 100k fuzzing
just python        # Quickstart, pytest, Hypothesis, mutation, ruff, mypy, citations, blueprint
just timestamps    # DigiCert RFC 3161 (.tsr) + 3-calendar Bitcoin OTS (.ots) + 1-byte tamper test
just paper         # Regenerate 4 Okabe-Ito vector figures + 0-warning Tectonic PDF
just audit         # Build Standard for LLMs v1.2.0 audit
```

See [`REPLICATION.md`](REPLICATION.md), [`CLAIMS.md`](CLAIMS.md), [`LIMITATIONS.md`](LIMITATIONS.md), [`lean/STATEMENT_FIDELITY.md`](lean/STATEMENT_FIDELITY.md), [`docs/index.md`](docs/index.md), and the interactive WCAG 2.2 AA Proof Blueprint in [`docs/site/index.html`](docs/site/index.html).

---

## Verbatim Lean 4.35.0 Axiom Audit (`results/lean_axioms.txt`)

Parity between `results/lean_axioms.txt` and the block below is machine-enforced by `scripts/check_readme_axioms.py` (**40/40 audited declarations strictly `[propext, Quot.sound]` — 100% zero `Classical.choice`**, zero `sorryAx`, zero `_native`, zero custom axioms):

```text
'BarkerFrontier.Palomar.prove_t1a' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.Palomar.prove_t1b' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.Palomar.prove_t1c' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.Palomar.prove_t1d' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.Palomar.prove_t1e' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.Palomar.prove_t1f' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.Palomar.prove_t1g' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.Palomar.prove_t1h' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.Palomar.prove_t2a' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.Palomar.prove_t2b' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.Palomar.prove_t2c' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.Palomar.prove_t2d' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.Palomar.prove_t2e' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.Palomar.prove_t2f' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.Palomar.prove_t3a' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.Palomar.prove_t3b' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.Palomar.prove_t3c' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.Palomar.prove_t3d' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.Palomar.prove_all_barker_theorems' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.NonVacuity.barker0_valid' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.NonVacuity.all_known_witnesses_valid' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.NonVacuity.upstream_barker13_valid' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.NonVacuity.upstream_barker4_valid' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.NonVacuity.barker4_coset_balance_witness' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.NonVacuity.barker4_quotient_folding_witness' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.NonVacuity.barker13_run_endpoints_witness' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.AdversarialTests.not_barker_constant_four' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.AdversarialTests.not_all_barker_le_12' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.AdversarialTests.not_all_circulant_hadamard_le_3' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.AdversarialTests.no_barker_of_length_6' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.AdversarialTests.no_barker_of_length_8' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.AdversarialTests.no_barker_of_length_9' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.AdversarialTests.no_barker_of_length_12' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.AdversarialTests.no_barker_of_length_15' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.AdversarialTests.no_barker_of_length_16' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.AdversarialTests.no_barker_of_length_20' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.AdversarialTests.no_barker_of_length_28' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.AdversarialTests.no_barker_between_14_and_35' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.AdversarialTests.no_circulant_hadamard_of_order_16_witness' depends on axioms: [propext, Quot.sound]
'BarkerFrontier.AdversarialTests.relaxing_bound_to_two_admits_length_15' depends on axioms: [propext, Quot.sound]
```

---

## Cryptographic Provenance & Manuscript

- **AMS-LaTeX White Paper:** [`dist/Donahue_2026_barker_hadamard_frontier.pdf`](dist/Donahue_2026_barker_hadamard_frontier.pdf) (`0` Overfull/Underfull/Undefined/Error diagnostics in Tectonic; 4 Okabe-Ito vector figures; 9 live-verified references with clickable DOIs/arXiv IDs and `0` retractions; visually verified page by page).
- **Clean-Room arXiv Source Tarball:** [`dist/arxiv_submission.tar.gz`](dist/arxiv_submission.tar.gz) (standalone deterministic archive verified in an isolated temp directory).
- **Cryptographic Timestamps on `data/MANIFEST.sha256`:**
  - DigiCert RFC 3161 TSA: [`data/MANIFEST.sha256.tsr`](data/MANIFEST.sha256.tsr) (`Granted`, Serial `0x0CE968F5848F1371DB65532F8683C8E0`, `Nov 27 06:20:42 2026 GMT`).
  - 3-Calendar Bitcoin OpenTimestamps: [`data/MANIFEST.sha256.ots`](data/MANIFEST.sha256.ots) (pending calendar attestations across `alice.btc.calendar.opentimestamps.org`, `bob.btc.calendar.opentimestamps.org`, and `finney.calendar.eternitywall.com`, upgradeable via `ots upgrade` once block-anchored).

## Maintenance & License

- **Maintenance:** Status: active (maintained by Alexander Stephen Donahue, `0_0@0thernes.art`).
- **Code & Lean formalizations:** Apache License 2.0 ([`LICENSE`](LICENSE)).
- **Manuscript & documentation:** Creative Commons Attribution 4.0 International ([`LICENSE-DOCS`](LICENSE-DOCS)).
