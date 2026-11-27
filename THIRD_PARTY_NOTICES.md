# Third-Party Notices (`barker-hadamard-frontier`)

This repository contains 100% original Lean 4.35.0 formalization code, Python
verification scripts, and manuscript sources authored by Alexander Stephen Donahue
(Apache-2.0 for code, CC-BY-4.0 for documentation).

## External Specifications & Upstream References (Not Bundled)

- **`google-deepmind/formal-conjectures`** (Apache-2.0):
  Pinned upstream commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
  Statement definitions (`Arxiv.«2104.00502».barker_conjecture` and
  `CirculantHadamard.circulant_hadamard_conjecture`) are cited and bridged in
  `lean/BarkerFrontier/FormalConjecturesBridge.lean` and `lean/STATEMENT_FIDELITY.md`.
  No upstream source files are redistributed.
- **Mathematical Literature (Not Bundled):**
  - R. H. Barker (1953), *Group Synchronizing of Binary Digital Systems*.
  - R. Turyn & J. Storer (1961), *On binary sequences*, Proc. AMS 12(3):394–399.
  - B. Schmidt & J. Willms (2016), *Barker sequences of odd length*, Des. Codes Cryptogr. 80(2):409–414 (`arXiv:1501.06035`).
  - J. Willms (2021), *A note on Barker sequences of even length* (`arXiv:2104.00502`).
  No third-party copyrighted manuscripts or PDFs are bundled in this repository.
- **Toolchains Used (Installed Externally):**
  - Lean 4.35.0 (`leanprover/lean4`, Apache-2.0) and bundled verifiers (`leanchecker`, `leanchecker-paranoid`, `leanexport`, `con-leche`, `con-ron`, `nanoda_bin`).
  - Python 3.13+, `pytest`, `hypothesis`, `ruff`, `mypy`.
  - Tectonic TeX engine (MIT).
