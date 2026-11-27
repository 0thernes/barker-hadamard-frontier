#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Generate 4 publication-grade Okabe-Ito vector figures (PDF + PNG) and social preview SVG."""

from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Any

import matplotlib

matplotlib.use("Agg")
import matplotlib.patches as mpatches
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

DATA_DIR = ROOT / "data"
FIG_DIR = ROOT / "paper" / "figures"
MEDIA_DIR = ROOT / "docs" / "media"

# Okabe-Ito colorblind-safe palette (WCAG AA contrast on white)
OI_BLUE = "#0072B2"
OI_VERM = "#D55E00"
OI_GREEN = "#009E73"
OI_ORANGE = "#E69F00"
OI_PURPLE = "#CC79A7"
OI_SKY = "#56B4E9"
OI_DARK = "#1F2937"
OI_GRAY = "#6B7280"
OI_LIGHT = "#E5E7EB"


def setup_style() -> None:
    plt.rcParams.update(
        {
            "font.family": "serif",
            "font.serif": ["DejaVu Serif", "Computer Modern Roman", "Times New Roman"],
            "mathtext.fontset": "cm",
            "font.size": 10,
            "axes.titlesize": 11,
            "axes.labelsize": 10,
            "xtick.labelsize": 8.8,
            "ytick.labelsize": 8.8,
            "legend.fontsize": 8.6,
            "axes.edgecolor": OI_DARK,
            "axes.linewidth": 0.9,
            "axes.spines.top": False,
            "axes.spines.right": False,
            "figure.facecolor": "white",
            "axes.facecolor": "white",
            "savefig.dpi": 300,
            "savefig.bbox": "tight",
            "savefig.pad_inches": 0.08,
        }
    )


def save_fig(fig: plt.Figure, stem: str) -> None:
    FIG_DIR.mkdir(parents=True, exist_ok=True)
    MEDIA_DIR.mkdir(parents=True, exist_ok=True)
    fig.savefig(FIG_DIR / f"{stem}.pdf")
    fig.savefig(FIG_DIR / f"{stem}.png", dpi=300)
    fig.savefig(MEDIA_DIR / f"{stem}.png", dpi=220)
    plt.close(fig)


def load_json(name: str) -> Any:
    return json.loads((DATA_DIR / name).read_text(encoding="utf-8"))


def make_fig1_sidelobe_atlas(exhaustive: dict[str, Any]) -> None:
    """Fig 1: Aperiodic autocorrelation C_k(a) profiles for all 6 nontrivial Barker lengths n=3..13."""
    profiles = {p["n"]: p for p in exhaustive["canonical_witness_profiles"]}
    ns = [3, 4, 5, 7, 11, 13]
    fig, axes = plt.subplots(2, 3, figsize=(11.2, 5.8), gridspec_kw={"hspace": 0.42, "wspace": 0.25})

    for ax, n in zip(axes.flat, ns, strict=True):
        p = profiles[n]
        ac = [n] + p["aperiodic_autocorrelations"]
        ks = np.arange(0, n)
        colors = [OI_DARK if k == 0 else (OI_BLUE if n % 2 == 1 else OI_GREEN) for k in ks]
        ax.axhspan(-1, 1, color=OI_SKY, alpha=0.16, zorder=0)
        ax.axhline(1, color=OI_BLUE, linestyle="--", linewidth=0.8, alpha=0.7)
        ax.axhline(-1, color=OI_BLUE, linestyle="--", linewidth=0.8, alpha=0.7)
        ax.axhline(0, color=OI_GRAY, linewidth=0.6)
        ax.bar(ks, ac, width=0.62, color=colors, edgecolor="white", linewidth=0.5, zorder=3)
        ax.set_title(
            rf"$n = {n}$ ({'even, CH' if n % 2 == 0 else 'odd'}, $m={(n-1)//2}$)"
            if n % 2 == 1
            else rf"$n = {n}$ (even, Circulant Hadamard)",
            color=OI_DARK,
        )
        ax.set_xlabel(r"Shift $k$")
        ax.set_ylabel(r"$C_k(a)$")
        ax.set_xticks(ks if n <= 7 else np.arange(0, n, 2))
        ax.set_ylim(-2.2, max(n + 1.5, 4.5))
        ax.grid(axis="y", color=OI_LIGHT, linewidth=0.6, zorder=0)

    fig.suptitle(
        r"Aperiodic Autocorrelation Profiles $C_k(a)$ Across Nontrivial Barker Lengths ($n \in \{3,4,5,7,11,13\}$)",
        fontsize=12,
        y=1.01,
        color=OI_DARK,
    )
    save_fig(fig, "fig1_barker_sidelobe_atlas")


def make_fig2_exhaustive_and_sharpness(exhaustive: dict[str, Any], sharp: dict[str, Any]) -> None:
    """Fig 2: (a) Exact total Barker counts n=1..24 (4x/2x OEIS A091704 quotient); (b) Sharpness n=13 vs n=15."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.3), gridspec_kw={"wspace": 0.28})

    counts_map = exhaustive["barker_counts_by_length"]
    ns = np.arange(1, 25)
    vals = [int(counts_map[str(n)]) for n in ns]
    bar_colors = [
        OI_GREEN if (n in (1, 4)) else (OI_BLUE if v > 0 else OI_LIGHT)
        for n, v in zip(ns, vals, strict=True)
    ]
    ax1.bar(ns, vals, color=bar_colors, edgecolor=OI_DARK, linewidth=0.6, zorder=3)
    ax1.axvline(13.5, color=OI_VERM, linestyle="--", linewidth=1.2, zorder=4)
    ax1.text(
        14.2, 4.8, "Barker barrier\n$n \\leq 13$\n(0 in $14..24$)",
        color=OI_VERM, fontsize=8.8, fontweight="bold",
        bbox=dict(boxstyle="round,pad=0.25", facecolor="#FFF7ED", edgecolor=OI_VERM, linewidth=0.8),
        zorder=5,
    )
    ax1.set_title(r"(a) Exact Barker Counts $n=1..24$ (Rust + Python + C11)")
    ax1.set_xlabel(r"Sequence length $n$")
    ax1.set_ylabel(r"Exact number of Barker sequences")
    ax1.set_xticks(np.arange(1, 25, 2))
    ax1.set_ylim(0, 9.5)
    ax1.grid(axis="y", color=OI_LIGHT, linewidth=0.6, zorder=0)
    legend_handles = [
        mpatches.Patch(color=OI_BLUE, label="Odd / $n=2$ Barker"),
        mpatches.Patch(color=OI_GREEN, label="Circulant Hadamard ($n=1,4$)"),
    ]
    ax1.legend(handles=legend_handles, loc="upper right", frameon=True, facecolor="white")

    # Right panel: n=13 Barker (|C_k|<=1) vs n=15 Sharpness witness (max |C_k|=2)
    b13_ac = next(p for p in exhaustive["canonical_witness_profiles"] if p["n"] == 13)["aperiodic_autocorrelations"]
    s15_ac = sharp["relaxed_bound_2_length_15"]["aperiodic_autocorrelations"]
    k13 = np.arange(1, 13)
    k15 = np.arange(1, 15)
    ax2.axhspan(-1, 1, color=OI_SKY, alpha=0.16, zorder=0, label=r"Barker corridor $|C_k| \leq 1$")
    ax2.axhline(2, color=OI_VERM, linestyle=":", linewidth=1.0)
    ax2.axhline(-2, color=OI_VERM, linestyle=":", linewidth=1.0)
    ax2.axhline(0, color=OI_GRAY, linewidth=0.6)
    ax2.plot(k13, b13_ac, "o-", color=OI_BLUE, linewidth=1.6, markersize=5.5, label=r"$n=13$ Barker ($\max |C_k| = 1$)", zorder=4)
    ax2.plot(k15, s15_ac, "s--", color=OI_VERM, linewidth=1.4, markersize=5.0, label=r"$n=15$ witness ($\max |C_k| = 2$)", zorder=3)
    ax2.set_title(r"(b) Threshold Sharpness: $|C_k| \leq 1$ vs. $|C_k| \leq 2$")
    ax2.set_xlabel(r"Nontrivial shift $k \geq 1$")
    ax2.set_ylabel(r"Aperiodic autocorrelation $C_k(a)$")
    ax2.set_xticks(np.arange(1, 15))
    ax2.set_ylim(-2.6, 2.8)
    ax2.grid(axis="y", color=OI_LIGHT, linewidth=0.6, zorder=0)
    ax2.legend(loc="lower right", frameon=True, facecolor="white", fontsize=8.0)

    save_fig(fig, "fig2_exhaustive_and_sharpness")


def make_fig3_schmidt_willms_runs(odd_audit: dict[str, Any]) -> None:
    """Fig 3: Run-endpoint decomposition & skew-symmetry structure of n=11 and n=13 normalized odd Barker sequences."""
    reps = {r["n"]: r for r in odd_audit["normalized_odd_representatives"]}
    fig, axes = plt.subplots(2, 1, figsize=(10.8, 4.8), gridspec_kw={"hspace": 0.58})

    for ax, n, label in [
        (axes[0], 11, r"$n = 11$ (Case 1: $e=3$, $s_1=3$, $s_2=6$, $s_3=7$, $2 s_e - 3 = 11 = s_1 + s_e + 1$)"),
        (axes[1], 13, r"$n = 13$ (Case 2: $e=2$, $s_1=5$, $s_2=7$, $2 s_e - 3 = 11 \leq 13 = s_1 + s_e + 1$)"),
    ]:
        rec = reps[n]
        seq = rec["sequence"]
        ends = rec["run_endpoints"]
        s1 = rec["s1"]
        se = rec["s_e"]
        xs = np.arange(n)
        colors = [OI_BLUE if v == 1 else OI_VERM for v in seq]
        ax.bar(xs, seq, width=0.72, color=colors, edgecolor=OI_DARK, linewidth=0.7, zorder=3)
        ax.axhline(0, color=OI_DARK, linewidth=0.8)
        for _j, idx in enumerate(ends[1:-1], start=1):
            is_se = idx == se
            is_s1 = idx == s1
            ls = "-" if is_se else "--"
            col = OI_GREEN if is_se else (OI_PURPLE if is_s1 else OI_GRAY)
            ax.axvline(idx - 0.5, color=col, linestyle=ls, linewidth=1.6 if (is_se or is_s1) else 0.9, zorder=4)
            if is_s1:
                ax.text(
                    idx - 0.5, 1.24, rf"$s_1={idx}$", ha="center", va="bottom",
                    fontsize=8.6, color="#7E22CE", fontweight="bold", zorder=6,
                    bbox=dict(boxstyle="round,pad=0.14", facecolor="white", edgecolor="#7E22CE", linewidth=0.6),
                )
            elif is_se:
                ax.text(
                    idx - 0.5, 1.24, rf"$s_e={idx}$", ha="center", va="bottom",
                    fontsize=8.6, color=OI_GREEN, fontweight="bold", zorder=6,
                    bbox=dict(boxstyle="round,pad=0.14", facecolor="white", edgecolor=OI_GREEN, linewidth=0.6),
                )
        for i, v in enumerate(seq):
            ax.text(i, 0.52 * v, "+" if v == 1 else "−", ha="center", va="center", color="white", fontweight="bold", fontsize=10)
        ax.set_title(label, fontsize=10.3, color=OI_DARK, pad=18)
        ax.set_xticks(xs)
        ax.set_xticklabels([str(i) for i in xs])
        ax.set_yticks([-1, 1])
        ax.set_yticklabels(["$-1$", "$+1$"])
        ax.set_ylim(-1.35, 1.72)
        ax.set_xlabel(r"0-based index $i$ (green: first $s_1 \nmid s_e$; purple: first run $s_1$)")

    save_fig(fig, "fig3_schmidt_willms_runs")


def make_fig4_tcb_architecture() -> None:
    """Fig 4: 3-Pillar Proof Dependency Graph, Upstream Bridge, and 6-Kernel + 4-Language TCB Architecture."""
    fig, ax = plt.subplots(figsize=(11.2, 5.2))
    ax.set_xlim(0, 12)
    ax.set_ylim(0, 6.2)
    ax.axis("off")

    def box(x: float, y: float, w: float, h: float, title: str, body: str, fc: str, ec: str) -> None:
        rect = mpatches.FancyBboxPatch(
            (x, y), w, h, boxstyle="round,pad=0.12,rounding_size=0.14",
            facecolor=fc, edgecolor=ec, linewidth=1.4, zorder=3
        )
        ax.add_patch(rect)
        ax.text(x + w / 2, y + h - 0.18, title, ha="center", va="top", fontsize=9.1, fontweight="bold", color=ec, zorder=4)
        ax.text(x + w / 2, y + h / 2 - 0.16, body, ha="center", va="center", fontsize=7.8, color=OI_DARK, zorder=4)

    def arrow(x1: float, y1: float, x2: float, y2: float, col: str = OI_DARK) -> None:
        ax.annotate(
            "", xy=(x2, y2), xytext=(x1, y1),
            arrowprops=dict(arrowstyle="-|>,head_length=0.55,head_width=0.3", color=col, lw=1.6, shrinkA=0, shrinkB=0),
            zorder=6,
        )

    # Row 1: Pillars 1 & 2
    box(0.3, 4.25, 3.3, 1.52, "Pillar 1: Even & Hadamard",
        "PeriodicEven.lean (T1a-T1h)\n4|n, M^T M=nI, n=4u^2, S_e*S_o=0\nd-Quotient Folding & n != 16\nAxioms: [propext, Quot.sound]",
        "#EEF6FB", OI_BLUE)
    box(4.2, 4.25, 3.6, 1.52, "Pillar 2: Odd Classification",
        "OddSymmetry + OddClassification\n(T2a-T2f): Skew, Doubling,\n2s_e-3 <= n <= s_1+s_e+1 -> n<=13\nAxioms: [propext, Quot.sound]",
        "#EDF8F4", OI_GREEN)
    box(8.4, 4.25, 3.3, 1.52, "Non-Vacuity & Sharpness",
        "WitnessesAndAdversarial.lean\nAll 8 Barker + 2 CH + T1g witnesses\nRefutes n<=12, CH<=3, 14<=n<=35\nSharpness n=15 (|C_k|<=2)",
        "#FDF3EB", OI_VERM)

    # Row 2: Pillar 3 & Upstream Bridge
    oi_deep_purple = "#7E22CE"
    box(0.75, 2.15, 4.95, 1.42, "Pillar 3: Kernel-Checked Reduction (T3a-T3d)",
        "Reduction.lean + FormalConjecturesBridge.lean\nH_CirculantHadamard -> UpstreamBarkerConjecture\nUnconditional n>13 -> n=4u^2>=36 (9097e2f90e66)",
        "#F5F0F9", oi_deep_purple)
    box(6.45, 2.15, 5.05, 1.42, "Palomar Comparator Contract (19 Targets)",
        "Challenge.lean / Solution.lean / comparator.json\nPalomarChallenge (excluded) vs PalomarSolution\n40/40 decls [propext, Quot.sound] (0 Classical.choice)",
        "#F8FAFC", OI_DARK)

    # Row 3: Six-Kernel + 4-Language Verification Base
    box(0.3, 0.25, 5.55, 1.25, "6 Independent Lean 4.35.0 Proof Kernels",
        "lean | leanchecker --fresh | leanchecker-paranoid\ncon-leche --verified | con-ron --verified | nanoda_bin\n+ live negative tamper rejection (Ubuntu bwrap CI)",
        "#EEF6FB", OI_BLUE)
    box(6.35, 0.25, 5.35, 1.25, "4-Language Differential & Cryptographic Provenance",
        "Rust (#![forbid(unsafe_code)], n<=24) | ISO C11 (100k fuzz)\nPython exact + Hypothesis + Mutation | DigiCert RFC 3161\n+ 3-Calendar Bitcoin OpenTimestamps + SHA-256",
        "#EDF8F4", OI_GREEN)

    arrow(1.95, 4.13, 2.65, 3.69, OI_BLUE)
    arrow(6.0, 4.13, 4.35, 3.69, OI_GREEN)
    arrow(5.82, 2.86, 6.33, 2.86, oi_deep_purple)
    arrow(10.05, 4.13, 9.35, 3.69, OI_VERM)
    arrow(7.7, 2.03, 3.8, 1.62, OI_BLUE)
    arrow(9.0, 2.03, 9.0, 1.62, OI_GREEN)

    ax.set_title(
        "Sovereign Zero-Mathlib Verification Architecture (barker-hadamard-frontier v1.0.0)",
        fontsize=11.5, fontweight="bold", color=OI_DARK, pad=6,
    )
    save_fig(fig, "fig4_six_kernel_tcb_architecture")


def write_social_preview() -> None:
    MEDIA_DIR.mkdir(parents=True, exist_ok=True)
    svg = """<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1280 640" role="img" aria-label="barker-hadamard-frontier social preview">
  <rect width="1280" height="640" fill="#0F172A"/>
  <rect x="44" y="44" width="1192" height="552" rx="20" fill="#111827" stroke="#334155" stroke-width="2"/>
  <text x="88" y="132" font-family="Georgia, serif" font-size="44" font-weight="700" fill="#F8FAFC">barker-hadamard-frontier</text>
  <text x="88" y="184" font-family="Segoe UI, Arial, sans-serif" font-size="24" fill="#38BDF8">Zero-Mathlib Lean 4.35.0 Six-Kernel Formalization (v1.0.0)</text>
  <text x="88" y="250" font-family="Segoe UI, Arial, sans-serif" font-size="22" fill="#E2E8F0">• Complete Odd-Length Barker Classification: n ∈ {1, 3, 5, 7, 11, 13} (T2a–T2f)</text>
  <text x="88" y="294" font-family="Segoe UI, Arial, sans-serif" font-size="22" fill="#E2E8F0">• Circulant Hadamard n = 4u², 2-Coset Balance, d-Folding &amp; n ≠ 16 (T1a–T1h)</text>
  <text x="88" y="338" font-family="Segoe UI, Arial, sans-serif" font-size="22" fill="#E2E8F0">• Unconditional n &gt; 13 ⇒ n = 4u² ≥ 36 &amp; Reduction H_CH → UpstreamBarker (T3a–T3d)</text>
  <text x="88" y="382" font-family="Segoe UI, Arial, sans-serif" font-size="22" fill="#E2E8F0">• 19 Palomar Targets · 6 Independent Kernels · Rust (n≤24) + ISO C11 (100k fuzz) + Python</text>
  <rect x="88" y="438" width="1104" height="2" fill="#334155"/>
  <text x="88" y="492" font-family="Consolas, monospace" font-size="20" fill="#34D399">Axioms: 40/40 decls strictly [propext, Quot.sound] — 100% ZERO Classical.choice!</text>
  <text x="88" y="542" font-family="Segoe UI, Arial, sans-serif" font-size="19" fill="#94A3B8">Alexander Stephen Donahue · Independent Researcher · ORCID 0009-0006-8168-9648 · Not peer reviewed</text>
</svg>
"""
    (MEDIA_DIR / "social-preview.svg").write_text(svg, encoding="utf-8", newline="\n")


def main() -> int:
    setup_style()
    exhaustive = load_json("barker_exhaustive_n1_to_24.json")
    sharp = load_json("sharpness_witnesses.json")
    odd_audit = load_json("odd_symmetry_audit.json")
    make_fig1_sidelobe_atlas(exhaustive)
    make_fig2_exhaustive_and_sharpness(exhaustive, sharp)
    make_fig3_schmidt_willms_runs(odd_audit)
    make_fig4_tcb_architecture()
    write_social_preview()
    print("Generated 4 Okabe-Ito vector figures (PDF + PNG) and docs/media/social-preview.svg.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
