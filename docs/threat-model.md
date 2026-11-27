<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Threat Model (`barker-hadamard-frontier`)

## Assets & Invariants Protected
1. **Logical soundness of the 17 Palomar targets (`T1a`–`T3d`, `ALL`):** No false proposition, hidden `sorryAx`, `native_decide`, `_native`, or custom axiom may enter `PalomarSolution`.
2. **Statement fidelity to upstream `google-deepmind/formal-conjectures` (`9097e2f90e66`):** Formal statements must not silently weaken quantifiers, domain types, or bounds.
3. **Computational & memory safety of differential verifiers:** Rust (`#![forbid(unsafe_code)]`) and ISO C11 (`-Werror -Wconversion -Wshadow` + ASan/UBSan + 100k fuzzing) must exhibit zero undefined behavior and exact bit-for-bit agreement with Python.
4. **Static web security (`docs/site/`):** Zero XSS vectors, zero external third-party CDNs, zero inline scripts/styles (`Content-Security-Policy: default-src 'self'; script-src 'self'; style-src 'self'; object-src 'none'`).
5. **Bibliographic & provenance integrity:** Zero fabricated DOIs/arXiv IDs, zero retracted citations, zero unanchored data mutations.

## Threat Mitigations
| Threat | Mitigation | Verification Control |
|---|---|---|
| Single Lean kernel bug | 6 independent proof checkers (`lean`, `leanchecker`, `leanchecker-paranoid`, `con-leche`, `con-ron`, `nanoda_bin`) | `scripts/verify_lean_six_kernels.sh`, CI `lean-6kernel` |
| Silent `sorry` or custom axiom smuggling | `VerifyAxioms.lean` + `check_readme_axioms.py` + live tamper comparator test | CI `lean-6kernel` tamper test |
| Vacuous hypotheses / over-tight or over-loose constants | `NonVacuity.*` + `AdversarialTests.*` + 6 surgical mutation killers | `lean/BarkerFrontier/WitnessesAndAdversarial.lean`, `tests/test_all.py` |
| C11 integer overflow or OOB access | Strict `-Werror -Wconversion -Wshadow`, bounds checks, ASan+UBSan, 100k fuzzing | `c/Makefile`, CI `c11-strict-asan-fuzz` |
| Post-hoc dataset tampering | SHA-256 manifests + DigiCert RFC 3161 `.tsr` + 3-calendar Bitcoin `.ots` + 1-byte tamper test | `scripts/stamp_timestamps.py --verify --negative-test` |
| Hallucinated or retracted citation | Live Crossref + arXiv API title/author/retraction verifier | `scripts/check_citations.py --live` |
