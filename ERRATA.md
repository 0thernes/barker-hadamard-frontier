<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Errata & Corrections Log (`barker-hadamard-frontier`)

All confirmed mathematical, formalization, bibliographic, computational, or provenance corrections are recorded publicly below.

## Pre-Release Hardening Corrections (Resolved Prior to `v1.0.0` Freeze, 2026-11-26 – 2026-11-27)
1. **Citation DOI correction (`Jedwab2008`):** Live Crossref verification (`scripts/check_citations.py --live`) identified that the draft BibTeX file `paper/refs.bib` listed DOI `10.1090/conm/461/08989` (a different article in Contemporary Mathematics vol. 461). Corrected to the verified DOI `10.1090/conm/461/08991` in `paper/references.bib`.
2. **OEIS A091704 quotient clarification:** Verified live against `oeis.org` that OEIS `A091704` counts Barker sequences up to reversal and negation (`2, 1, 2, 1, 0, 1, 0, 0, 0, 1, 0, 1, ...` for `n >= 2`), whereas our exhaustive tables report exact total unquotiented counts (`2, 4, 4, 8, 4, 0, 4, 0, 0, 0, 4, 0, 4` for `n = 1..13`). Updated documentation and manuscript wording accordingly.
3. **Interactive Blueprint relative path (`docs/site/blueprint/index.html`):** Fixed `app.js` to load `profiles.json` via `data-profiles` so both `/` and `/blueprint/` resolve identically under strict CSP.
4. **C11 CLI stack-buffer bounds, NULL safety, Rust CLI bounds, and `naive_oracle.py` bool/empty-sequence alignment (`G02`/`G03`):** Added explicit upper-bound (`0..28`) and `endptr` parsing checks in `c/barker_cli.c` and `rust/src/main.rs` (returning exit code `2` on invalid/missing arguments), added NULL-pointer guards and safe `i32_abs_safe` in `c/barker_verify.c`, added strict `isinstance(x, bool)` checks in `reference/naive_oracle.py`, and aligned empty-sequence `n = 0` count (`1`) across Lean, Python, Rust, and C11.
5. **Strict `repo.yaml` schema compliance (`G01`):** Removed five non-schema top-level keys (`author`, `licenses`, `pages_url`, `repository`, `version`) and normalized `stack` enum values to `[python, rust, c-cpp, other]` matching `repo-standard.schema.json` (`additionalProperties: false`), enforced in `tests/test_all.py`.
6. **PDF typography & bibliography rendering (`G08`–`G13`):** Visual inspection of every rendered page caught `\nolinkurl` stripping internal spaces inside `\code{...}`, `amsplain.bst` suppressing DOI/arXiv fields, and float placement inside Corollary 2.2 / Section 6. Fixed via `\usepackage[obeyspaces,spaces]{url}` before `hyperref`, `\usepackage{placeins}` + `\FloatBarrier`, clickable DOI/arXiv `note`/`howpublished` entries in `paper/references.bib`, `_native` primary axiom wording in Table 2, and explicit pending-calendar wording for `data/MANIFEST.sha256.ots`.

## Post-Release Errata (`v1.0.0`)
- *None reported as of 2026-11-27.*

## Withdrawal & Retraction Policy
If any confirmed soundness defect invalidates a headline theorem or core claim, a prominent notice will be added to `README.md`, `CLAIMS.md`, `ERRATA.md`, and the manuscript frontmatter, and a corrected semantic release will be published without silently rewriting history.
