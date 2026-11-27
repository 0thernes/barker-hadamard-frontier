<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Configuration Reference (`barker-hadamard-frontier`)

## 1. Pinned Toolchains & Lockfiles
- **Lean 4:** `lean/lean-toolchain` pins `leanprover/lean4:v4.35.0`. Compiler flags in `lean/lakefile.toml` enforce `autoImplicit = false`, `relaxedAutoImplicit = false`, `linter.unusedVariables = true`, `linter.deprecated = true`.
- **Rust:** `rust/Cargo.toml` (`edition = "2021"`, zero external crates) + committed `rust/Cargo.lock`.
- **ISO C11:** `c/Makefile` enforces `-std=c11 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion -Wshadow` plus `sanitize` (`-fsanitize=address,undefined`) and `libfuzzer` targets.
- **Python:** `pyproject.toml` + `requirements.lock.txt` (pinned exact versions of `pytest`, `hypothesis`, `matplotlib`, `numpy`, `ruff`, `mypy`, `PyYAML`).

## 2. Environment Variables (`.env.example`)
No secrets or API keys are required to build, test, or verify any theorem or artifact. Optional environment overrides:
- `PYTHONPATH=src:.` — ensures scripts import `barker_frontier` and `reference.naive_oracle` without editable install.
- `CROSSREF_MAILTO` — polite-pool email header for live Crossref verification (`scripts/check_citations.py --live`).
- `RFC3161_TSA_URL` — optional RFC 3161 TSA override (defaults to `http://timestamp.digicert.com`).

## 3. Governance Manifest (`repo.yaml`)
`repo.yaml` declares Build Standard for LLMs v1.2.0 metadata and applicability flags (`public`, `package`, `visual`, `ui`, `native`, `deployed`, `numeric`, `formal` = `true`; `ai`, `personal_data`, `service`, `api`, `perf`, `concurrent`, `experimental`, `ml` = `false`) read by `scripts/Audit-Repo.ps1` and `scripts/audit-repo.sh`.
