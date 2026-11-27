# Build Standard v1.2.0 Justfile (`barker-hadamard-frontier`)

default:
    @just --list

check-lean:
    cd lean && lake build && lake env lean VerifyAxioms.lean

check-six-kernels:
    bash scripts/verify_lean_six_kernels.sh

check-python:
    python scripts/barker_oracle.py --max-n 16 --out results/barker_oracle_report.json
    python scripts/check_readme_axioms.py
    pytest tests/test_barker_oracle.py -v
    ruff check scripts tests
    mypy scripts --ignore-missing-imports

build-paper:
    cd paper && tectonic -X compile main.tex --outdir build --keep-intermediates --keep-logs

check-all: check-lean check-python
