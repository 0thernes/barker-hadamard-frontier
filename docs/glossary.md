<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Glossary (`barker-hadamard-frontier`)

- **Aperiodic autocorrelation ($C_k(a)$):** For $a \in \{+1,-1\}^n$ and $k \ge 0$, $C_k(a) = \sum_{i=0}^{n-1-k} a_i a_{i+k}$ (0 when $k \ge n$).
- **Periodic autocorrelation ($R_u(a)$):** For $0 \le u \le n$, $R_u(a) = \sum_{i=0}^{n-1} a_i a_{(i+u)\bmod n} = C_u(a) + C_{n-u}(a)$.
- **Barker sequence:** A sequence $a \in \{+1,-1\}^n$ satisfying $|C_k(a)| \le 1$ for all $1 \le k < n$.
- **Integer Circulant Hadamard generator:** A sequence $a \in \{+1,-1\}^n$ whose circulant matrix $M_{i,j} = a_{(j-i)\bmod n}$ satisfies $M^\top M = n I_n$.
- **Ryser's Circulant Hadamard Conjecture ($H_{\mathrm{CH}}$):** Conjecture (Ryser 1963) that every circulant Hadamard matrix has order $n \le 4$.
- **Turyn's 2-coset sums ($S_{\mathrm{even}}, S_{\mathrm{odd}}$):** Sums of entries at even and odd indices; `T1f` proves $S_{\mathrm{even}}(a) S_{\mathrm{odd}}(a) = 0$ and $S_{\mathrm{even}}(a)^2 + S_{\mathrm{odd}}(a)^2 = n$ for every even-order integer Circulant Hadamard generator.
- **Run endpoints ($s_j$):** Strictly increasing indices $0 = s_0 < s_1 < \dots < s_r = n$ where a normalized odd Barker sequence ($a_0 = a_1 = 1$) changes sign; $e \ge 2$ is the smallest index with $s_1 \nmid s_e$.
- **Palomar Comparator:** Contract separating statement-only `PalomarChallenge.lean` (excluded from default build) from proved `PalomarSolution.lean`, verified by `lake comparator --config comparator.json --paranoid` against permitted axioms `[propext, Classical.choice, Quot.sound]`.
- **RFC 3161 (`.tsr`) & OpenTimestamps (`.ots`):** External cryptographic timestamp proofs anchoring the SHA-256 digest of `data/MANIFEST.sha256` against DigiCert's Trusted Timestamping Authority and three independent Bitcoin OpenTimestamps calendars.
