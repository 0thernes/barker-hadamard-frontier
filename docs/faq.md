<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Frequently Asked Questions (`barker-hadamard-frontier`)

### Does this repository unconditionally prove the full Barker Conjecture?
**No.** It unconditionally proves the complete odd-length Barker classification (`n ∈ {1, 3, 5, 7, 11, 13}`, `T2f`), the even-length structural laws (`4 | n`, `n = 4u^2`, `C_{2j}(a) = 0`, integer Circulant Hadamard matrix, Turyn 2-coset balance `S_even * S_odd = 0`, general `d`-quotient folding `T1g`), and an elementary algebraic proof that no integer Circulant Hadamard matrix of order `16` exists (`T1h`) — unconditionally refuting every Barker length `14 <= n <= 35` (`T3b`: `n = 4u^2 >= 36`, `u >= 3`) — and proves the exact kernel-checked reduction `H_CirculantHadamard → UpstreamBarkerConjecture` (`T3a`, `T3d`). It deliberately does **not** prove `H_CirculantHadamard` for all `u >= 3` or import external proofs.

### Why zero Mathlib and zero `Classical.choice`?
Importing Mathlib pulls ~10 GB of external cache and thousands of transitive files into the proof-audit footprint. Because Barker sequences and integer Circulant Hadamard matrices are elementary finite combinatorics over `List Int`, a zero-Mathlib Lean 4.35.0 development builds in seconds from scratch, replays rapidly across all 6 independent proof checkers (`lean`, `leanchecker`, `leanchecker-paranoid`, `con-leche`, `con-ron`, `nanoda_bin`), and achieves **100% zero `Classical.choice`** (`40/40` audited declarations strictly on `[propext, Quot.sound]`).

### Why does `lake comparator --paranoid` skip locally on Windows?
`lake comparator` invokes Linux `bubblewrap` (`bwrap`) for process sandboxing. On Windows, all 6 independent Lean kernels (`lean`, `leanchecker --fresh`, `leanchecker-paranoid --fresh`, `con-leche --verified`, `con-ron --verified`, `nanoda_bin`), `VerifyAxioms.lean`, and `lake build PalomarChallenge` run natively, while full `bwrap`-sandboxed `lake comparator --paranoid` (including live tamper injection) runs on Ubuntu CI (`.github/workflows/ci.yml`).

### Why are Barker counts in our tables `4` for `n = 13` while OEIS `A091704` lists `1`?
OEIS `A091704` counts Barker sequences **up to reversal and negation** (and starts at `n = 2`). Our tables report **exact total unquotiented counts** over all `2^n` binary sequences in `{+1, -1}^n`: `n=1: 2`, `n=2: 4`, `n=3: 4`, `n=4: 8`, `n=5: 4`, `n=7: 4`, `n=11: 4`, `n=13: 4`, and `0` for all other `n <= 24`.

### Is this work peer reviewed?
**No.** It is an openly verified independent research preprint with machine-checked Lean 4 proofs, multi-language differential oracles, and cryptographic timestamps.
