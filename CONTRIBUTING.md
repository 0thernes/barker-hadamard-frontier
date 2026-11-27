<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Contributing to `barker-hadamard-frontier`

Contributions that strengthen formal proofs, eliminate `Classical.choice` from additional theorems, tighten computational bounds, improve statement-fidelity checks, or clarify documentation are welcome.

## Standards & Requirements
1. **Zero-Mathlib Lean 4.35.0 purity:** Every Lean module under `lean/` must compile on `leanprover/lean4:v4.35.0` with zero `sorry`, zero `admit`, zero `native_decide`/`_native`, and zero custom axioms (outside the intentionally excluded statement-only stub `lean/PalomarChallenge.lean`).
2. **Six-kernel & axiom parity:** After any Lean edit, run `bash scripts/verify_lean_six_kernels.sh`, regenerate `results/lean_axioms.txt`, mirror it verbatim into `README.md`, and confirm `python scripts/check_readme_axioms.py` exits `0`.
3. **Differential & property tests:** Changes to the Rust, ISO C11, or Python verifiers must pass `just verify` (Clippy `-D warnings`, GCC `-Werror -Wpedantic -Wconversion -Wshadow` + 100k fuzzing, `pytest`, Hypothesis, and surgical mutation killers).
4. **Epistemic discipline:** Never overstate conditional results (`T3a`, `T3d`) as unconditional proofs of Ryser's Circulant Hadamard Conjecture, and never cite unverified references (`python scripts/check_citations.py --live`).
5. **Licensing:** Code contributions are licensed under Apache-2.0; prose and documentation under CC-BY-4.0.

## Reporting Bugs or Mathematical Counterexamples
Open an issue using `.github/ISSUE_TEMPLATE/bug.yml` or email `0_0@0thernes.art`. Confirmed mathematical or verification defects are documented publicly in [`ERRATA.md`](ERRATA.md).
