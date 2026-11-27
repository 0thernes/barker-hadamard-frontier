<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Upgrading Guide (`barker-hadamard-frontier`)

This repository follows Semantic Versioning (`VERSION`, `CHANGELOG.md`, `CITATION.cff`, `pyproject.toml`, `rust/Cargo.toml`).

## Upgrading from Initial `v1.0.0` Draft to Hardened `v1.0.0` Release
- **Palomar targets expanded (`15 → 17`):** Added `T1e` (`even_barker_four_times_square`) and `T1f` (`circulant_hadamard_coset_balance`) to `lean/Challenge.lean`, `lean/Solution.lean`, `lean/PalomarChallenge.lean`, `lean/PalomarSolution.lean`, and `lean/comparator.json`.
- **Axiom audit expanded (`22 → 32` declarations):** Regenerated `results/lean_axioms.txt` and eliminated `Classical.choice` from `T3c`, `upstream_barker13_valid`, and `upstream_barker4_valid`.
- **Bibliography file renamed:** `paper/refs.bib` was replaced by `paper/references.bib` with 9 live-verified entries (fixing the `Jedwab2008` DOI to `10.1090/conm/461/08991` and adding `Ryser1963` and `LeungSchmidt2012`).
- **Python package layout:** Core functions moved to `src/barker_frontier/core.py`; `scripts/barker_oracle.py` remains 100% API-compatible as a thin CLI wrapper.
- **Native verifiers added:** `rust/` (`#![forbid(unsafe_code)]`) and `c/` (strict ISO C11) added alongside `just reproduce`.
