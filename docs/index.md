<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Documentation Index (`barker-hadamard-frontier`)

Welcome to the complete technical documentation for `barker-hadamard-frontier` (`v1.0.0`).

## Core Guides
- [`architecture.md`](architecture.md) — Three-pillar Lean 4.35.0 module DAG, Palomar Comparator contract (17 targets), six-kernel TCB, and four-language differential verifier layout.
- [`verification.md`](verification.md) — Six-kernel replay protocol, live tamper testing, mutation killers, Hypothesis property testing, and RFC 3161 + Bitcoin OTS provenance.
- [`configuration.md`](configuration.md) — Toolchain pinning (`lean/lean-toolchain`, `requirements.lock.txt`, `rust/Cargo.lock`), environment variables (`.env.example`), and `repo.yaml` flags.
- [`operations.md`](operations.md) — Running local verification (`just reproduce`), GitHub Pages deployment (`just deploy`), rollback (`just rollback`), and release checklists.
- [`threat-model.md`](threat-model.md) — Proof-soundness, specification-drift, C11 memory-safety, CSP/XSS, and supply-chain threat model.
- [`glossary.md`](glossary.md) — Precise mathematical and formal-verification definitions (`C_k`, `R_u`, Circulant Hadamard, 2-coset balance, Palomar Comparator, RFC 3161/OTS).
- [`faq.md`](faq.md) — Common questions on epistemic scope, zero-Mathlib design, `Classical.choice`, and `bwrap` platform requirements.
- [`run-log.md`](run-log.md) — Recorded local verification runs across Lean, Rust, ISO C11, Python, Tectonic, and Build Standard v1.2.0 audits.

## Architectural Decisions & Independent Review
- [`adr/README.md`](adr/README.md) & [`adr/0001-zero-mathlib-six-kernel-lean.md`](adr/0001-zero-mathlib-six-kernel-lean.md) — Architecture Decision Record for zero-Mathlib Lean 4.35.0 + six-kernel replay + explicit reduction hypothesis.
- [`reviews/adversarial-red-team-review.md`](reviews/adversarial-red-team-review.md) — Ten-pass Playbook v1.3 adversarial red-team review log.

## Interactive Observatory
- [`site/index.html`](site/index.html) & [`site/blueprint/index.html`](site/blueprint/index.html) — WCAG 2.2 AA, strict-CSP Proof Blueprint & Barker Sidelobe Explorer.
