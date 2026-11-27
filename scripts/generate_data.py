#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Generate deterministic frozen JSON datasets in data/ by cross-checking
the stdlib Rust engine (n <= 24 Barker, n <= 20 Circulant Hadamard) against
the exact Python core and independent naive oracle.
"""

from __future__ import annotations

import hashlib
import json
import subprocess
import sys
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))
sys.path.insert(0, str(ROOT))

from barker_frontier import (  # noqa: E402
    CANONICAL_BARKER_WITNESSES,
    SHARPNESS_BOUND2_SEQ15,
    alt_sum,
    aperiodic_autocorrelation,
    enumerate_barker_sequences,
    even_odd_coset_sums,
    is_barker,
    is_int_circulant_hadamard,
    max_nontrivial_autocorrelation,
    periodic_autocorrelation,
    run_endpoints,
    verify_even_coset_balance,
    verify_odd_laws,
)
from reference.naive_oracle import naive_is_barker, naive_is_circulant_hadamard  # noqa: E402

DATA_DIR = ROOT / "data"


def _rust_binary() -> Path:
    exe = "barker-hadamard-verifier.exe" if sys.platform == "win32" else "barker-hadamard-verifier"
    p = ROOT / "rust" / "target" / "release" / exe
    if not p.exists():
        subprocess.run(["cargo", "build", "--release"], cwd=ROOT / "rust", check=True)
    return p


def _write_json(path: Path, obj: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(obj, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n")


def main() -> int:
    rust_bin = _rust_binary()
    proc = subprocess.run([str(rust_bin), "--verify-all", "--json"], capture_output=True, text=True, check=True)
    rust_data = json.loads(proc.stdout)

    # Cross-check Python exhaustive enumeration up to n=16 against Rust counts bit-for-bit
    py_counts: dict[str, int] = {}
    canonical_profiles: list[dict[str, Any]] = []
    odd_audit_records: list[dict[str, Any]] = []

    for n in range(1, 17):
        seqs = enumerate_barker_sequences(n)
        py_counts[str(n)] = len(seqs)
        assert rust_data["barker_counts"][str(n)] == len(seqs), f"Rust vs Python mismatch at n={n}"
        for s in seqs:
            assert naive_is_barker(s)
            if n % 2 == 1:
                verify_odd_laws(s)
                if s[0] == 1 and (n == 1 or s[1] == 1):
                    ends = run_endpoints(s)
                    s1 = ends[1] if len(ends) > 1 else n
                    first_nd = next((idx for idx, val in enumerate(ends) if idx >= 1 and val % s1 != 0), None)
                    odd_audit_records.append(
                        {
                            "n": n,
                            "sequence": list(s),
                            "run_endpoints": ends,
                            "s1": s1,
                            "first_nondiv_index_e": first_nd,
                            "s_e": ends[first_nd] if first_nd is not None else None,
                            "autocorrelations": [aperiodic_autocorrelation(s, k) for k in range(1, n)],
                        }
                    )
            elif n > 2:
                assert naive_is_circulant_hadamard(s)
                verify_even_coset_balance(s)

    for n, seq in sorted(CANONICAL_BARKER_WITNESSES.items()):
        assert is_barker(seq) and naive_is_barker(seq)
        rec: dict[str, Any] = {
            "n": n,
            "sequence": list(seq),
            "aperiodic_autocorrelations": [aperiodic_autocorrelation(seq, k) for k in range(1, n)],
            "periodic_autocorrelations": [periodic_autocorrelation(seq, u) for u in range(n)],
            "max_nontrivial_abs_autocorrelation": max_nontrivial_autocorrelation(seq),
            "is_int_circulant_hadamard": is_int_circulant_hadamard(seq),
            "sum_entries": sum(seq),
            "alt_sum": alt_sum(seq),
            "run_endpoints": run_endpoints(seq),
        }
        if n % 2 == 0:
            se, so = even_odd_coset_sums(seq)
            rec["even_coset_sum"] = se
            rec["odd_coset_sum"] = so
        canonical_profiles.append(rec)

    exhaustive_doc = {
        "schema_version": "1.0.0",
        "max_barker_n": rust_data["max_barker_n"],
        "total_barker_search_space_normalized": (1 << rust_data["max_barker_n"]) - 1,
        "total_barker_sequences_tested": 2 * ((1 << rust_data["max_barker_n"]) - 1),
        "valid_barker_lengths": rust_data["valid_barker_lengths"],
        "barker_counts_by_length": rust_data["barker_counts"],
        "python_cross_checked_up_to_n": 16,
        "oeis_reference": "A091704",
        "canonical_witness_profiles": canonical_profiles,
    }

    ch_doc = {
        "schema_version": "1.0.0",
        "max_ch_n": rust_data["max_ch_n"],
        "valid_ch_orders": rust_data["valid_ch_orders"],
        "ch_counts_by_order": rust_data["ch_counts"],
        "order_4_witness": {
            "sequence": list(CANONICAL_BARKER_WITNESSES[4]),
            "sum_entries": sum(CANONICAL_BARKER_WITNESSES[4]),
            "alt_sum": alt_sum(CANONICAL_BARKER_WITNESSES[4]),
            "even_coset_sum": even_odd_coset_sums(CANONICAL_BARKER_WITNESSES[4])[0],
            "odd_coset_sum": even_odd_coset_sums(CANONICAL_BARKER_WITNESSES[4])[1],
        },
    }

    sharp_doc = {
        "schema_version": "1.0.0",
        "relaxed_bound_2_length_15": {
            "n": len(SHARPNESS_BOUND2_SEQ15),
            "sequence": list(SHARPNESS_BOUND2_SEQ15),
            "aperiodic_autocorrelations": [
                aperiodic_autocorrelation(SHARPNESS_BOUND2_SEQ15, k)
                for k in range(1, len(SHARPNESS_BOUND2_SEQ15))
            ],
            "max_nontrivial_abs_autocorrelation": max_nontrivial_autocorrelation(SHARPNESS_BOUND2_SEQ15),
            "is_barker": is_barker(SHARPNESS_BOUND2_SEQ15),
        },
        "constant_four_counterexample": {
            "sequence": [1, 1, 1, 1],
            "c1": aperiodic_autocorrelation((1, 1, 1, 1), 1),
            "is_barker": is_barker((1, 1, 1, 1)),
        },
    }

    odd_doc = {
        "schema_version": "1.0.0",
        "odd_laws_verified_count_all_symmetries": rust_data["odd_laws_verified_count"],
        "normalized_odd_representatives": odd_audit_records,
    }

    _write_json(DATA_DIR / "barker_exhaustive_n1_to_24.json", exhaustive_doc)
    _write_json(DATA_DIR / "circulant_hadamard_n1_to_20.json", ch_doc)
    _write_json(DATA_DIR / "odd_symmetry_audit.json", odd_doc)
    _write_json(DATA_DIR / "sharpness_witnesses.json", sharp_doc)

    # Write data/MANIFEST.sha256 covering all frozen JSON data files
    data_files = sorted(p.name for p in DATA_DIR.iterdir() if p.suffix == ".json")
    manifest_lines = []
    for name in data_files:
        h = hashlib.sha256((DATA_DIR / name).read_bytes()).hexdigest()
        manifest_lines.append(f"{h}  data/{name}")
    (DATA_DIR / "MANIFEST.sha256").write_text("\n".join(manifest_lines) + "\n", encoding="utf-8", newline="\n")
    print(f"Generated {len(data_files)} frozen JSON datasets + data/MANIFEST.sha256 cleanly.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
