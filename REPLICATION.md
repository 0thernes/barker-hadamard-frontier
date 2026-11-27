<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Replication Guide (`barker-hadamard-frontier`)

Every proof, axiom audit, computational dataset, figure, timestamp proof, and manuscript PDF in this repository can be reproduced from scratch with zero external Lean dependencies.

## Prerequisites
- **Lean 4.35.0** via `elan` (`lean/lean-toolchain` pins `leanprover/lean4:v4.35.0`, bundling `lean`, `lake`, `leanchecker`, `leanchecker-paranoid`, `leanexport`, `con-leche`, `con-ron`, and `nanoda_bin`).
- **Rust stable** (`cargo`, `clippy`) — zero external crates required.
- **ISO C11 compiler** (`gcc` or `clang`) and `make`.
- **Python 3.11+** with pinned dependencies in `requirements.lock.txt` (`pytest`, `hypothesis`, `matplotlib`, `numpy`, `ruff`, `mypy`, `PyYAML`).
- **Tectonic** (for rebuilding `paper/main.tex` → `dist/Donahue_2026_barker_hadamard_frontier.pdf` and verifying `dist/arxiv_submission.tar.gz`).
- *(Linux/CI only)* **bubblewrap (`bwrap`)** for `lake comparator --paranoid`.

## One-Command Reproduction (`Build Standard B01`)
```bash
just reproduce
```

## Step-by-Step Verification

### Step 1 — Zero-Mathlib, Zero-Choice Lean 4.35.0 Six-Kernel Verification
```bash
bash scripts/verify_lean_six_kernels.sh
```
This builds all default targets (`0` warnings, `0` `sorry`), diffs `VerifyAxioms.lean` against `results/lean_axioms.txt` (enforcing strictly `[propext, Quot.sound]` with **zero `Classical.choice`** across all 40 audited declarations), checks verbatim README parity (`scripts/check_readme_axioms.py`), runs `leanchecker --fresh`, `leanchecker-paranoid --fresh`, a live negative tamper test (`1 = 2` must fail), exports `PalomarSolution` via `leanexport`, replays `con-leche --verified`, `con-ron --verified`, and `nanoda_bin` (validating the full exported environment including Lean's `Init` prelude), builds `PalomarChallenge`, and (when `bwrap` is available) runs `lake check --paranoid` and `lake comparator --config comparator.json --paranoid` (enforcing strictly `["propext", "Quot.sound"]` on all 19 targets).

### Step 2 — Safe Rust & Strict ISO C11 Differential Verifiers
```bash
# Safe stdlib Rust (#![forbid(unsafe_code)], exhaustive n<=24 Barker, n<=20 CH)
cd rust && cargo clippy --all-targets -- -D warnings && cargo test --release && cargo run --release -- --verify-all --json

# Strict ISO C11 (-Wall -Wextra -Werror -Wpedantic -Wconversion -Wshadow) + 100k fuzzing
make -C c clean test fuzz
./c/build/fuzz_barker 100000
./c/build/barker_cli --max-barker-n 20 --max-ch-n 18 --json
```

### Step 3 — Python Exact Oracle, Hypothesis, Mutation, Citations & Blueprint
```bash
PYTHONPATH=src:. python examples/quickstart_demo.py
PYTHONPATH=src:. pytest tests/test_all.py tests/test_barker_oracle.py -v
ruff check src reference scripts tests examples
mypy --ignore-missing-imports --explicit-package-bases src reference scripts tests examples
python scripts/check_readme_axioms.py
python scripts/check_citations.py --live
python scripts/build_blueprint.py
```

### Step 4 — Cryptographic Timestamps, AMS-LaTeX PDF & Clean-Room arXiv Check
```bash
python scripts/stamp_timestamps.py --verify --negative-test
PYTHONPATH=src:. python scripts/generate_figures.py
mkdir -p paper/build
tectonic -X compile paper/main.tex --outdir paper/build --keep-intermediates --keep-logs
! grep -E "Overfull|Underfull|Undefined|Error" paper/build/main.log
python scripts/generate_manifests.py --verify
```

## Verified Replication Log (`Build Standard B44`)

| Date | Environment | Lean 6-Kernel | Rust (`n<=24`) & C11 (100k fuzz) | Python / Citations / Timestamps | LaTeX & arXiv Clean-Room | Notes |
|---|---|---|---|---|---|---|
| 2026-11-26 | Windows 11 x64, Lean 4.35.0, Rust 1.94.1, GCC MinGW-UCRT, Python 3.13.12, Tectonic | PASS (17 targets, 32 decls, 6/6 kernels + negative test) | PASS (0 clippy warnings; 0 GCC warnings; 100k fuzz 0 errors) | PASS (`pytest`, Hypothesis, 6 mutants killed, 9/9 live citations 0 retractions, DigiCert TSR + 3-cal OTS + tamper test) | PASS (`0` Overfull/Underfull/Error; clean-room tarball PASS) | Round 1 `v1.0.0` baseline verification |
| 2026-11-27 | Windows 11 x64, Lean 4.35.0, Rust 1.94.1, GCC MinGW-UCRT, Python 3.13.12, Tectonic | PASS (19 targets `T1a`–`T1h`, `T2a`–`T2f`, `T3a`–`T3d`, `ALL`; **40/40 decls strictly `[propext, Quot.sound]`, ZERO `Classical.choice`**; 6/6 kernels + negative test) | PASS (`G02`/`G03` CLI bounds, NULL guards, `n=0` alignment, `T1g` folding; 0 warnings; 100k fuzz 0 errors) | PASS (`G01` strict `repo.yaml` schema test, CLI exit-2 tests, `T1g` tests, 9/9 live citations 0 retractions, TSR/OTS tamper test) | PASS (`G08`–`G13` fixed: `obeyspaces`, clickable DOIs/arXiv IDs, `\FloatBarrier`, visual inspection of every rendered page; `0` diagnostics; clean-room tarball PASS) | Round 2 3-cycle deep hardening (`bwrap` comparator runs in Ubuntu CI) |
