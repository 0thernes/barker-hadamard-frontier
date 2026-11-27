# Repository Agent Contract (`barker-hadamard-frontier`)

This repository follows **Build Standard v1.2.0** (informational CI, straight to `main`, zero push/commit gates, zero GPG signing requirements, zero git hooks).

## Canonical Author & Identity
- **Author:** Alexander Stephen Donahue (`Alexander S. Donahue`)
- **Affiliation:** Independent Researcher, Spokane, WA, USA
- **ORCID:** `0009-0006-8168-9648`
- **Contact:** `0_0@0thernes.art` · `https://0thernes.art` · `https://github.com/0thernes`
- Always use `Independent Researcher, Spokane, WA, USA` as affiliation and `Alexander Stephen Donahue` as copyright holder (never claim an unformed corporate entity).

## Verification Entry Points
- `just check-lean` / `cd lean && lake build && lake env lean VerifyAxioms.lean`
- `bash scripts/verify_lean_six_kernels.sh` (all 6 independent Lean 4.35.0 kernels + live negative tamper test + Palomar Comparator)
- `just check-python` (`barker_oracle.py`, `pytest`, `ruff`, `mypy`, `check_readme_axioms.py`)
- `just build-paper` (Tectonic compile of `paper/main.tex` → `dist/Donahue_2026_barker_hadamard_frontier.pdf`)

## Non-Negotiable Rules
1. Zero `sorry`, zero `admit`, zero `native_decide` / `_native`, zero custom `axiom` declarations anywhere in `defaultTargets` (`PalomarChallenge.lean` is statement-only and excluded from `defaultTargets`).
2. `results/lean_axioms.txt` and the `#print axioms` block in `README.md` must remain byte-for-byte identical (enforced by `scripts/check_readme_axioms.py`).
3. Maintain strict epistemic honesty: never claim Ryser's Circulant Hadamard Conjecture (`H_CirculantHadamard`) or the full even-length Barker Conjecture is unconditionally proved inside this zero-Mathlib kernel.
4. Keep `lean/` 100% zero-Mathlib (`leanprover/lean4:v4.35.0`).
