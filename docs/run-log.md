<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Verification Run Log (`barker-hadamard-frontier`)

## 2026-11-26 — Round 1 Hardening Cycles 1–3 (`v1.0.0` Baseline)
- **Lean 4.35.0 (`lean/`):** Added `T1e` (`even_barker_four_times_square`) and `T1f` (`circulant_hadamard_coset_balance`), constructively eliminated `Classical.choice` from `T3c`, `upstream_barker13_valid`, and `upstream_barker4_valid`, expanded Palomar targets (`15 → 17`) and audited declarations (`22 → 32`, with `22/32` using strictly `[propext, Quot.sound]`).
- **Multi-Language & Provenance:** Added safe Rust (`n <= 24`), strict ISO C11 (`100k` fuzz), exact Python + Hypothesis + 6 mutation killers, live DigiCert RFC 3161 `.tsr` + 3-calendar Bitcoin `.ots`, live 9/9 Crossref/arXiv citation verification (`Jedwab2008` DOI fixed), 4 Okabe-Ito vector figures, Tectonic PDF, clean-room arXiv tarball, and dual Build Standard v1.2.0 audits.

## 2026-11-27 — Round 2 Deep 3-Cycle Hardening (`G01`–`G13`, 0 `Classical.choice`, `T1g`/`T1h`)

### Cycle 1 — 100% Zero-`Classical.choice` Lean 4.35.0 + `T1g` / `T1h` (`n >= 36`)
- **Zero-Choice Breakthrough (`G06`):** Traced the remaining `Classical.choice` imports in `OddClassification.lean` via Lean meta `Lean.collectAxioms` to `omega` inspecting `Iff` hypotheses (`adj_ne_iff_mul_neg_one`) and non-decidable `∃` goals. Refactored all 5 sites so **100% of all 40 audited declarations depend strictly on `[propext, Quot.sound]`** — tightened `lean/comparator.json`, `scripts/check_readme_axioms.py`, and `scripts/verify_lean_six_kernels.sh` (`VerifyAxioms.lean` grep) to reject `Classical.choice` (while `nanoda_bin` permits the 3 standard Lean axioms globally to typecheck Lean's `Init.Classical` prelude).
- **Two Brand-New Unconditional Pillar 1 Theorems (`T1g`, `T1h`):** Proved general `d`-quotient folding (`circulant_hadamard_quotient_folding`) and a pure elementary algebraic proof (zero brute-force search) of order-16 Circulant Hadamard impossibility (`no_circulant_hadamard_of_order_16`) via `d = 8` folding, a mod-2 parity identity (`ternary8_pair_nonzero`), cyclic rotation, and Case A/B sign-product contradictions. Strengthened `T3b` unconditionally from `n >= 16` (`u >= 2`) to **`n = 4u^2 >= 36` (`u >= 3`, unconditionally eliminating every length `14 <= n <= 35`)**. Expanded Palomar targets `17 → 19` and audited declarations `32 → 40`.

### Cycle 2 — Security/CLI Hardening, Schema Validation, Visual PDF Inspection & Docs Sync
- **Security & Differential Bugs (`G01`–`G05`):**
  - Rewrote `repo.yaml` to strictly satisfy `repo-standard.schema.json` (`additionalProperties: false`) and added automated schema validation to `tests/test_all.py`.
  - Fixed stack-buffer overflow and missing/malformed arg parsing in `c/barker_cli.c` (`exit 2`), added NULL-pointer guards and safe `i32_abs_safe` in `c/barker_verify.c`, fixed out-of-range/trailing-arg panics in `rust/src/main.rs` (`exit 2`), added `T1g` quotient-folding helpers across Python/Rust/C11, fixed `bool` guard in `reference/naive_oracle.py`, aligned `n = 0` count (`1`) across all 4 languages, added `examples/README.md`, and added `continue-on-error: true` + `(public repositories)` to `actions/attest-build-provenance@v2` in `ci.yml`/`release.yml`.
- **Visual Page-by-Page PDF Audit (`G08`–`G13`):**
  - Fixed `\nolinkurl` stripping internal spaces inside `\code{...}` via `\usepackage[obeyspaces,spaces]{url}` loaded before `hyperref`.
  - Added clickable DOI and arXiv links (`note`/`howpublished`) in `paper/references.bib` so `amsplain.bst` prints every DOI and arXiv ID.
  - Added `\usepackage{placeins}` + `\FloatBarrier` to prevent figures/tables from splitting proofs or enumerated lists.
  - Updated Table 2 `_native` wording and explicit pending-calendar wording for `data/MANIFEST.sha256.ots`.

### Cycle 3 — Final Six-Kernel, Four-Language, Visual PDF & Dual-Audit Gate
- Re-verified all 6 independent Lean 4.35.0 proof checkers (`permitted_axioms: ["propext", "Quot.sound"]`), live negative kernel rejection, Rust (`clippy -D warnings`, release tests, `--verify-all`, exit-2 CLI bounds), ISO C11 (`-Werror -Wconversion -Wshadow`, unit tests, 100k fuzz, exit-2 CLI bounds), Python (`pytest`, Hypothesis, 6 mutation killers, `repo.yaml` schema, `ruff`, `mypy`, 9/9 live citations), RFC 3161/OTS verify + tamper test, 0-warning Tectonic PDF + clean-room arXiv tarball + visual page-by-page PDF verification, SHA-256 manifests, and dual `Audit-Repo.ps1` + `audit-repo.sh` audits.
