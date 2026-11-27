<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Verification Run Log (`barker-hadamard-frontier`)

## 2026-11-26 — Hardening Cycles 1–3 (`v1.0.0` Pre-Freeze)

### Cycle 1 — Lean 4.35.0 Formalization & Multi-Language Differential Oracles
- **Lean 4.35.0 (`lean/`):** Added `T1e` (`even_barker_four_times_square`) and `T1f` (`circulant_hadamard_coset_balance`), constructively eliminated `Classical.choice` from `T3c`, `upstream_barker13_valid`, and `upstream_barker4_valid`, expanded Palomar targets (`15 → 17`) and audited declarations (`22 → 32`, with `22/32` using strictly `[propext, Quot.sound]`). `lake build`: `16/16` PASS (`0` warnings, `0` `sorry`).
- **Rust (`rust/`):** `cargo clippy --all-targets -- -D warnings` (`0` warnings), `cargo test --release` (`5/5` PASS), `cargo run --release -- --verify-all --json` (exhaustive `n <= 24` Barker & `n <= 20` Circulant Hadamard: PASS).
- **ISO C11 (`c/`):** Compiled with `gcc -std=c11 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion -Wshadow` (`0` warnings); `test_barker` PASS; `fuzz_barker 100000` (`100,000` iterations, `0` violations); `barker_cli --max-barker-n 20 --max-ch-n 18` exact match with Rust & Python.
- **Data & Timestamps (`data/`):** Generated 4 frozen JSON datasets + `data/MANIFEST.sha256` (`SHA-256: 6a8c910962efcb45c559f63e39647666a5fca7c19f14ce8ab3326dd47d42b87b`). Stamped live via DigiCert RFC 3161 (`5,995` bytes, Serial `0x0CE968F5848F1371DB65532F8683C8E0`, `Nov 27 06:20:42 2026 GMT`) and 3 Bitcoin OTS calendars (`915` bytes); 1-byte tamper test PASS.

### Cycle 2 — Elite AMS-LaTeX White Paper, Citations, Visual Inspection & Build Standard v1.2.0
- **Live Citation Audit (`scripts/check_citations.py --live`):** Caught and corrected 2-digit DOI typo in `Jedwab2008` (`10.1090/conm/461/08989 → 10.1090/conm/461/08991`), added verified `Ryser1963` (`10.5948/UPO9781614440147`) and `LeungSchmidt2012` (`10.1007/s10623-011-9493-1`), verified OEIS `A091704` quotient convention live. Final live check: `9/9` entries, `100%` bijective, `0` retractions.
- **Visual Figure Inspection:** Audited all 4 rendered PNGs (`fig1`–`fig4`), fixed label overlap in `fig2(a)`, vertical-line overlap on `s_1`/`s_e` badges in `fig3`, and arrowhead z-order + WCAG purple contrast in `fig4`.
- **Blueprint Fix:** Fixed relative `profiles.json` fetch path in `docs/site/blueprint/index.html` via `data-profiles` attribute.
- **Build Standard v1.2.0:** Completed full root governance, `.github/` workflows & issue forms, `docs/` suite, `repo.yaml`, and local `Audit-Repo.ps1` `Join-Path $Root` relative-path fix.

### Cycle 3 — Final Six-Kernel & Zero-Defect Gate
- Executed fresh 6-kernel replay (`lean`, `leanchecker --fresh`, `leanchecker-paranoid --fresh`, `con-leche --verified`, `con-ron --verified`, `nanoda_bin`) on 17-target `PalomarSolution`, live negative kernel test, Rust, ISO C11, Python (`pytest`, Hypothesis, 6 mutation killers, `ruff`, `mypy`), live citations, RFC 3161/OTS verify + tamper test, 0-warning Tectonic PDF + clean-room arXiv compile, SHA-256 manifests, and dual `Audit-Repo.ps1` + `audit-repo.sh` audits.
