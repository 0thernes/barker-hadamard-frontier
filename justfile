# SPDX-License-Identifier: Apache-2.0
set shell := ["bash", "-cu"]

default: verify

# Build and strictly audit all Lean 4.35.0 proofs (17 Palomar targets, 32 audited decls)
lean:
    cd lean && lake build && lake build PalomarChallenge && lake env lean VerifyAxioms.lean > ../results/lean_axioms_local.txt
    ! grep -E "sorryAx|_native|Lean\.ofReduceBool|Lean\.trustCompiler" results/lean_axioms_local.txt
    diff -u --strip-trailing-cr results/lean_axioms.txt results/lean_axioms_local.txt
    cd lean && lake env leanchecker --fresh PalomarSolution && lake env leanchecker-paranoid --fresh PalomarSolution

# Run full six-kernel verification script (lean, leanchecker, paranoid, con-leche, con-ron, nanoda_bin)
six-kernels:
    bash scripts/verify_lean_six_kernels.sh

# Build and test safe stdlib-only Rust engine (exhaustive n<=24 Barker, n<=20 Circulant Hadamard)
rust:
    cd rust && cargo clippy --all-targets -- -D warnings && cargo test --release && cargo run --release -- --verify-all --json

# Build and test zero-warning ISO C11 independent verifier (+ ASan/UBSan & 100k fuzz)
c11:
    make -C c clean test fuzz
    ./c/build/fuzz_barker 100000
    ./c/build/barker_cli --max-barker-n 20 --max-ch-n 18 --json

# Run Python exact oracle, pytest, Hypothesis, mutation, differential, lint, typecheck, citation & blueprint checks
python:
    PYTHONPATH=src:. python examples/quickstart_demo.py
    PYTHONPATH=src:. pytest tests/test_all.py tests/test_barker_oracle.py -v
    ruff check src reference scripts tests examples
    mypy --ignore-missing-imports --explicit-package-bases src reference scripts tests examples
    python scripts/check_readme_axioms.py
    python scripts/check_citations.py
    python scripts/build_blueprint.py

# Verify DigiCert RFC 3161 (.tsr) and 3-calendar Bitcoin OpenTimestamps (.ots) cryptographic proofs
timestamps:
    python scripts/stamp_timestamps.py --verify --negative-test

# Regenerate vector PDF/PNG figures and compile AMS-LaTeX white paper with Tectonic (0 warnings)
paper:
    PYTHONPATH=src:. python scripts/generate_figures.py
    mkdir -p paper/build
    tectonic -X compile paper/main.tex --outdir paper/build --keep-intermediates --keep-logs
    ! grep -E "Overfull|Underfull|Undefined|Error" paper/build/main.log

# Score repository against Build Standard for LLMs v1.2.0
audit:
    bash scripts/audit-repo.sh .

# Deploy interactive WCAG 2.2 AA Proof Blueprint & Sidelobe Explorer to GitHub Pages
deploy:
    python scripts/build_blueprint.py
    gh workflow run pages.yml

# Roll back GitHub Pages deployment to a known-good git tag or commit SHA
rollback tag="v1.0.0":
    git rev-parse --verify "{{tag}}"
    git checkout "{{tag}}" -- docs/site/
    git status -s docs/site/
    @echo "Staged docs/site/ from {{tag}}; commit and push to main to trigger pages.yml rollback."

# End-to-end clean-clone reproduction entry point (Build Standard B01)
reproduce: lean rust python timestamps paper
    python scripts/generate_manifests.py --verify

# Full verification ladder
verify: lean rust c11 python timestamps paper audit
