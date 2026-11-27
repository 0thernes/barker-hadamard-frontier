<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Security Policy

## Scope
`barker-hadamard-frontier` is an offline formal-verification repository, CLI verifier suite (Lean 4, Rust, ISO C11, Python), and static web Proof Blueprint (`docs/site/`). It handles no user accounts, no credentials, and no personal data.

Security-relevant issues include:
- Soundness bugs or specification drift allowing a false theorem or forbidden axiom (`sorryAx`, `_native`, custom axiom) to bypass `VerifyAxioms.lean` or Palomar Comparator checks.
- Memory-safety or integer-overflow defects in the ISO C11 verifier (`c/`).
- Content Security Policy (CSP) or XSS regressions in the static site (`docs/site/`).
- Supply-chain, SHA-256 manifest, or RFC 3161 / OpenTimestamps integrity defects.

## Reporting a Vulnerability
Please report security or soundness defects privately to `0_0@0thernes.art` (or via GitHub Security Advisories if enabled) with a minimal reproduction. Expect an acknowledgement within 5 business days and a documented resolution in `ERRATA.md` and `CHANGELOG.md`.
