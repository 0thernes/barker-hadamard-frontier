<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# AGENTS.md — Canonical Project Instructions (`barker-hadamard-frontier`)

## 1. Mission & Epistemic Boundary
`barker-hadamard-frontier` is a zero-Mathlib, **zero-`Classical.choice`** **Lean 4.35.0** formalization and 4-language differential verification suite (`40/40` audited declarations strictly on `[propext, Quot.sound]`) proving:
- **Pillar 1 (`T1a`–`T1h`):** Periodic mod-4 law $R_u(a) \equiv n \pmod 4$, impossibility of $n \equiv 2 \pmod 4$ ($n \ge 6$), even $n>2 \Rightarrow$ integer Circulant Hadamard matrix $M^\top M = n I_n$, perfect-square sum law $(\sum a_i)^2 = n$, $n = 4u^2$ & even-shift vanishing $C_{2j}(a) = 0$, Turyn's 2-coset balance law $S_{\mathrm{even}}(a) S_{\mathrm{odd}}(a) = 0$, general $d$-quotient folding (`T1g`), and elementary algebraic impossibility of order-16 integer Circulant Hadamard matrices (`T1h`).
- **Pillar 2 (`T2a`–`T2f`):** Complete odd-length Barker classification $n \in \{1, 3, 5, 7, 11, 13\}$ (Turyn–Storer 1961 + mechanized Schmidt–Willms 2016).
- **Pillar 3 (`T3a`–`T3d`, `ALL`):** Kernel-checked reduction `H_CirculantHadamard → UpstreamBarkerConjecture`, unconditional $n > 13 \Rightarrow n = 4u^2 \ge 36$ structural filter (eliminating every $14 \le n \le 35$), and verbatim statement equivalence to `google-deepmind/formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

**Strict epistemic rules (NEVER violate):**
1. This work is **not peer reviewed**.
2. We do **not** claim an unconditional zero-Mathlib proof of Ryser's Circulant Hadamard Conjecture (`H_CirculantHadamard`) or unconditional elimination of even Barker lengths $n = 4u^2 \ge 36$ ($u \ge 3$).
3. Never introduce `Classical.choice`, `sorry`, `admit`, `native_decide`, `_native`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or custom `axiom` declarations anywhere outside the intentionally excluded statement-stub file `lean/PalomarChallenge.lean`.
4. Always credit **Alexander Stephen Donahue**, **Independent Researcher, Spokane, WA, USA** (`ORCID 0009-0006-8168-9648`, `0_0@0thernes.art`). Never attribute this repository to any unformed legal entity.

## 2. Repository Map
- `lean/` — Zero-Mathlib, zero-`Classical.choice` Lean 4.35.0 formalization (`BarkerFrontier/*.lean`, `Challenge.lean`, `Solution.lean`, `PalomarChallenge.lean`, `PalomarSolution.lean`, `VerifyAxioms.lean`, `comparator.json`, `STATEMENT_FIDELITY.md`).
- `rust/` — Safe stdlib Rust (`#![forbid(unsafe_code)]`, zero external crates) exhaustive verifier (`n <= 24` Barker, `n <= 20` Circulant Hadamard, `T1g` quotient folding, strict CLI bounds).
- `c/` — Strict ISO C11 verifier (`-std=c11 -Wall -Wextra -Werror -Wpedantic -Wconversion -Wshadow`, NULL & bounds safety, `T1g` folding, unit tests, 100k fuzz harness + optional `libFuzzer`, ASan+UBSan target).
- `src/barker_frontier/` & `reference/naive_oracle.py` — Exact-integer Python package and independent naive oracle.
- `data/` — Frozen exact JSON datasets, `data/MANIFEST.sha256`, DigiCert RFC 3161 `.tsr`, and 3-calendar Bitcoin `.ots` timestamp proofs.
- `paper/` & `dist/` — Elite AMS-LaTeX white paper (`main.tex`, `references.bib`, 4 Okabe-Ito vector PDFs) and frozen PDF + clean-room `arxiv_submission.tar.gz`.
- `docs/site/` — WCAG 2.2 AA, strict-CSP interactive Proof Blueprint & Sidelobe Explorer.
- `scripts/` & `tests/` — Verification, figure/data/manifest/blueprint generators, citation checker, timestamp verifier, Build Standard v1.2.0 audit scripts (`Audit-Repo.ps1`, `audit-repo.sh`), and `pytest` + Hypothesis + mutation + schema + differential tests.

## 3. Core Verification Commands
- Full reproduction: `just reproduce`
- Lean 4.35.0 six-kernel replay: `bash scripts/verify_lean_six_kernels.sh`
- Rust verifier: `cd rust && cargo clippy --all-targets -- -D warnings && cargo test --release && cargo run --release -- --verify-all --json`
- ISO C11 verifier: `make -C c clean test fuzz && ./c/build/fuzz_barker 100000`
- Python + differential + mutation + schema + governance tests: `PYTHONPATH=src:. pytest tests/ -v`
- Citation & retraction audit: `python scripts/check_citations.py --live`
- Cryptographic timestamp check: `python scripts/stamp_timestamps.py --verify --negative-test`
- Build Standard v1.2.0 audit: `pwsh scripts/Audit-Repo.ps1 .` or `bash scripts/audit-repo.sh .`

## 4. Workflow Rules (Build Standard v1.2.0)
- Commit directly to `main`; never add git hooks, commit-blocking gates, GPG signing requirements, PR templates, or `.github/copilot-instructions.md`.
- Every edit to Lean theorems or axioms requires regenerating `results/lean_axioms.txt` (LF endings), verifying zero `Classical.choice`, updating the verbatim block in `README.md`, and re-verifying `scripts/check_readme_axioms.py`.
- Every edit to `paper/main.tex` or `paper/references.bib` requires `0` Overfull/Underfull/Undefined/Error diagnostics in `paper/build/main.log`, visual page inspection, a clean-room compile test of `dist/arxiv_submission.tar.gz`, and `scripts/generate_manifests.py`.
- Keep `AGENTS.md` under 32 KiB; `CLAUDE.md` and `GEMINI.md` are thin pointers only.
