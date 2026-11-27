# Claude Instructions (`barker-hadamard-frontier`)

Follow `AGENTS.md` in full. Key commands:
- Lean build & axiom audit: `cd lean && lake build && lake env lean VerifyAxioms.lean`
- 6-kernel audit: `bash scripts/verify_lean_six_kernels.sh`
- Python oracle & tests: `pytest tests/test_barker_oracle.py -v && ruff check scripts tests && mypy scripts --ignore-missing-imports && python scripts/check_readme_axioms.py`
- Paper build: `cd paper && tectonic -X compile main.tex --outdir build --keep-intermediates`
