# Replication Guide (`barker-hadamard-frontier`)

Every proof, axiom audit, computational table, and manuscript PDF in this repository can be reproduced from scratch with zero external Lean dependencies.

## Prerequisites
- **Lean 4.35.0** via `elan` (`lean/lean-toolchain` pins `leanprover/lean4:v4.35.0`, which bundles `lean`, `lake`, `leanchecker`, `leanchecker-paranoid`, `leanexport`, `con-leche`, `con-ron`, and `nanoda_bin`).
- **Python 3.11+** with `pytest`, `hypothesis`, `ruff`, and `mypy`.
- **Tectonic** (for rebuilding `paper/main.tex` → `dist/Donahue_2026_barker_hadamard_frontier.pdf`).
- *(Linux/CI only)* **bubblewrap (`bwrap`)** for `lake comparator --paranoid`.

## Step 1 — Zero-Mathlib Lean 4.35.0 Build & Six-Kernel Verification

On Linux / macOS / Git Bash:
```bash
bash scripts/verify_lean_six_kernels.sh
```

Or step-by-step from `lean/`:
```bash
cd lean
lake build
lake env lean VerifyAxioms.lean
lake env leanchecker --fresh PalomarSolution
lake env leanchecker-paranoid PalomarSolution
lake env leanexport PalomarSolution > /tmp/PalomarSolution.export
lake env con-leche --verified /tmp/PalomarSolution.export
lake env con-ron --verified /tmp/PalomarSolution.export
cat > /tmp/nanoda.json <<'EOF'
{
  "export_file_path": "/tmp/PalomarSolution.export",
  "use_stdin": false,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": false,
  "nat_extension": true,
  "string_extension": true,
  "print_success_message": true
}
EOF
lake env nanoda_bin /tmp/nanoda.json
lake check --paranoid
lake build PalomarChallenge
lake comparator --config comparator.json --paranoid
```

## Step 2 — Independent Exact-Integer Python Oracle & Tests
```bash
python scripts/barker_oracle.py --max-n 16 --out results/barker_oracle_report.json
python scripts/check_readme_axioms.py
pytest tests/test_barker_oracle.py -v
ruff check scripts tests
mypy scripts --ignore-missing-imports
```

## Step 3 — Rebuild AMS-LaTeX White Paper & Checksums
```bash
cd paper
tectonic -X compile main.tex --outdir build --keep-intermediates --keep-logs
cp build/main.pdf ../dist/Donahue_2026_barker_hadamard_frontier.pdf
```

## Step 4 — Verify Frozen Artifact Integrity
```bash
sha256sum -c CHECKSUMS.sha256
```
