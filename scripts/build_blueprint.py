#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Build interactive WCAG 2.2 AA, strict-CSP Proof Blueprint & Barker Sidelobe Explorer
under docs/site/ (deployed via .github/workflows/pages.yml)."""

from __future__ import annotations

import html
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SITE_DIR = ROOT / "docs" / "site"
BLUEPRINT_DIR = SITE_DIR / "blueprint"
DATA_DIR = ROOT / "data"

THEOREM_NODES = [
    ("T1a", "Periodic Mod-4 Law", "BarkerFrontier.Palomar.prove_t1a", "Pillar 1", "P, Q", "Unconditional", []),
    ("T1b", "Impossibility of n ≡ 2 (mod 4), n ≥ 6", "BarkerFrontier.Palomar.prove_t1b", "Pillar 1", "P, Q", "Unconditional", ["T1a"]),
    ("T1c", "Even Barker (n>2) ⇒ Circulant Hadamard", "BarkerFrontier.Palomar.prove_t1c", "Pillar 1", "P, Q", "Unconditional", ["T1a", "T1b"]),
    ("T1d", "Perfect-Square Sum Law (∑ a_i)² = n", "BarkerFrontier.Palomar.prove_t1d", "Pillar 1", "P, Q", "Unconditional", []),
    ("T1e", "Even Barker ⇒ n = 4u² & Even-Shift Zero", "BarkerFrontier.Palomar.prove_t1e", "Pillar 1", "P, Q", "Unconditional", ["T1c", "T1d"]),
    ("T1f", "2-Coset Balance: S_even · S_odd = 0", "BarkerFrontier.Palomar.prove_t1f", "Pillar 1", "P, Q", "Unconditional", ["T1d"]),
    ("T1g", "General d-Quotient Folding (∑ c_r² = n, R_s(c) = 0)", "BarkerFrontier.Palomar.prove_t1g", "Pillar 1", "P, Q", "Unconditional", ["T1c"]),
    ("T1h", "Algebraic Impossibility of Circ. Hadamard Order 16", "BarkerFrontier.Palomar.prove_t1h", "Pillar 1", "P, Q", "Unconditional", ["T1g"]),
    ("T2a", "Exact Odd Autocorrelations", "BarkerFrontier.Palomar.prove_t2a", "Pillar 2", "P, Q", "Unconditional", ["T1a"]),
    ("T2b", "Turyn–Storer Skew-Symmetry", "BarkerFrontier.Palomar.prove_t2b", "Pillar 2", "P, Q", "Unconditional", ["T2a"]),
    ("T2c", "Turyn–Storer Doubling Law", "BarkerFrontier.Palomar.prove_t2c", "Pillar 2", "P, Q", "Unconditional", ["T2a", "T2b"]),
    ("T2d", "Schmidt–Willms Lemma 3 (2s_e - 3 ≤ n)", "BarkerFrontier.Palomar.prove_t2d", "Pillar 2", "P, Q", "Unconditional", ["T2b", "T2c"]),
    ("T2e", "Schmidt–Willms Lemma 4 (n ≤ s_1 + s_e + 1)", "BarkerFrontier.Palomar.prove_t2e", "Pillar 2", "P, Q", "Unconditional", ["T2a", "T2b", "T2d"]),
    ("T2f", "Odd Barker Classification {1,3,5,7,11,13}", "BarkerFrontier.Palomar.prove_t2f", "Pillar 2", "P, Q", "Unconditional", ["T2b", "T2c", "T2d", "T2e"]),
    ("T3a", "Reduction: H_CirculantHadamard → Barker", "BarkerFrontier.Palomar.prove_t3a", "Pillar 3", "P, Q", "Conditional", ["T1c", "T2f"]),
    ("T3b", "Unconditional n > 13 ⇒ n = 4u² ≥ 36 Filter", "BarkerFrontier.Palomar.prove_t3b", "Pillar 3", "P, Q", "Unconditional", ["T1c", "T1e", "T1f", "T1h", "T2f"]),
    ("T3c", "Upstream Statement Equivalence", "BarkerFrontier.Palomar.prove_t3c", "Pillar 3", "P, Q", "Unconditional", []),
    ("T3d", "Bridged Upstream Reduction", "BarkerFrontier.Palomar.prove_t3d", "Pillar 3", "P, Q", "Conditional", ["T3a", "T3c"]),
    ("ALL", "Grand 18-Theorem Conjunction", "BarkerFrontier.Palomar.prove_all_barker_theorems", "Palomar", "P, Q", "Combined", ["T1a", "T1b", "T1c", "T1d", "T1e", "T1f", "T1g", "T1h", "T2a", "T2b", "T2c", "T2d", "T2e", "T2f", "T3a", "T3b", "T3c", "T3d"]),
]


def main() -> int:
    SITE_DIR.mkdir(parents=True, exist_ok=True)
    BLUEPRINT_DIR.mkdir(parents=True, exist_ok=True)

    exhaustive = json.loads((DATA_DIR / "barker_exhaustive_n1_to_24.json").read_text(encoding="utf-8"))
    sharp = json.loads((DATA_DIR / "sharpness_witnesses.json").read_text(encoding="utf-8"))
    axioms_text = (ROOT / "results" / "lean_axioms.txt").read_text(encoding="utf-8").strip()

    rows_html = []
    for tid, title, decl, pillar, axs, status, deps in THEOREM_NODES:
        dep_str = ", ".join(deps) if deps else "Root"
        badge_cls = "badge-cond" if status == "Conditional" else "badge-ok"
        rows_html.append(
            f"<tr><td><code>{html.escape(tid)}</code></td>"
            f"<td>{html.escape(title)}</td>"
            f"<td><code>{html.escape(decl)}</code></td>"
            f"<td>{html.escape(pillar)}</td>"
            f"<td><code>{html.escape(axs)}</code></td>"
            f"<td><span class=\"{badge_cls}\">{html.escape(status)}</span></td>"
            f"<td><code>{html.escape(dep_str)}</code></td></tr>"
        )

    profiles_payload = {
        "barker": exhaustive["canonical_witness_profiles"],
        "sharp15": sharp["relaxed_bound_2_length_15"],
    }
    (SITE_DIR / "profiles.json").write_text(json.dumps(profiles_payload, indent=2) + "\n", encoding="utf-8", newline="\n")

    css = """/* Okabe-Ito colorblind-safe WCAG 2.2 AA stylesheet */
:root {
  --bg: #ffffff;
  --fg: #111827;
  --muted: #4b5563;
  --surface: #f8fafc;
  --border: #cbd5e1;
  --blue: #0072B2;
  --green: #009E73;
  --verm: #D55E00;
  --purple: #6B21A8;
}
* { box-sizing: border-box; }
body { font-family: system-ui, -apple-system, Segoe UI, Roboto, sans-serif; color: var(--fg); background: var(--bg); line-height: 1.55; margin: 0; }
.skip-link { position: absolute; left: -9999px; top: 0; background: var(--blue); color: #fff; padding: 8px 14px; z-index: 100; }
.skip-link:focus { left: 8px; top: 8px; }
header, main, footer { max-width: 1120px; margin: 0 auto; padding: 1.25rem 1.5rem; }
header { border-bottom: 2px solid var(--border); background: var(--surface); }
h1 { margin: 0 0 0.35rem 0; font-size: 1.8rem; }
.subtitle { color: var(--muted); margin: 0 0 0.75rem 0; }
.notice { background: #eff6ff; border-left: 4px solid var(--blue); padding: 0.75rem 1rem; margin: 1rem 0; font-size: 0.95rem; }
.tabs { display: flex; gap: 0.5rem; flex-wrap: wrap; margin: 1rem 0; }
.tab-btn { border: 1px solid var(--border); background: #fff; color: var(--fg); padding: 0.45rem 0.9rem; border-radius: 6px; cursor: pointer; font-weight: 600; }
.tab-btn[aria-selected="true"] { background: var(--blue); color: #fff; border-color: var(--blue); }
.tab-btn:focus-visible { outline: 3px solid var(--verm); outline-offset: 2px; }
table { width: 100%; border-collapse: collapse; font-size: 0.9rem; margin: 1rem 0; }
th, td { border: 1px solid var(--border); padding: 0.45rem 0.6rem; text-align: left; }
th { background: var(--surface); }
.badge-ok { background: #d1fae5; color: #065f46; padding: 2px 7px; border-radius: 999px; font-weight: 600; font-size: 0.8rem; }
.badge-cond { background: #fef3c7; color: #92400e; padding: 2px 7px; border-radius: 999px; font-weight: 600; font-size: 0.8rem; }
pre { background: #0f172a; color: #f8fafc; padding: 1rem; border-radius: 8px; overflow-x: auto; font-size: 0.82rem; }
.bar-grid { display: flex; align-items: flex-end; gap: 6px; height: 180px; padding: 12px; border: 1px solid var(--border); background: var(--surface); border-radius: 8px; }
.bar-col { flex: 1; display: flex; flex-direction: column; align-items: center; justify-content: flex-end; height: 100%; }
.bar-fill { width: 80%; border-radius: 3px 3px 0 0; min-height: 2px; }
@media (prefers-reduced-motion: reduce) { * { transition: none !important; animation: none !important; } }
"""
    (SITE_DIR / "style.css").write_text(css, encoding="utf-8", newline="\n")

    js = """(function () {
  "use strict";
  const tabBtns = Array.from(document.querySelectorAll('[role="tab"]'));
  const panels = Array.from(document.querySelectorAll('[role="tabpanel"]'));
  const live = document.getElementById("live-status");

  function activateTab(idx) {
    tabBtns.forEach((b, i) => {
      const sel = i === idx;
      b.setAttribute("aria-selected", sel ? "true" : "false");
      b.tabIndex = sel ? 0 : -1;
      panels[i].hidden = !sel;
    });
    if (live) live.textContent = "Switched to " + tabBtns[idx].textContent;
  }

  tabBtns.forEach((btn, idx) => {
    btn.addEventListener("click", () => activateTab(idx));
    btn.addEventListener("keydown", (ev) => {
      if (ev.key === "ArrowRight") { ev.preventDefault(); const n = (idx + 1) % tabBtns.length; activateTab(n); tabBtns[n].focus(); }
      else if (ev.key === "ArrowLeft") { ev.preventDefault(); const p = (idx - 1 + tabBtns.length) % tabBtns.length; activateTab(p); tabBtns[p].focus(); }
      else if (ev.key === "Home") { ev.preventDefault(); activateTab(0); tabBtns[0].focus(); }
      else if (ev.key === "End") { ev.preventDefault(); const l = tabBtns.length - 1; activateTab(l); tabBtns[l].focus(); }
    });
  });

  const sel = document.getElementById("seq-select");
  const chart = document.getElementById("sidelobe-chart");
  const meta = document.getElementById("seq-meta");

  function renderProfile(item) {
    if (!chart || !meta) return;
    const ac = item.aperiodic_autocorrelations;
    const maxV = Math.max(2, ...ac.map((v) => Math.abs(v)));
    chart.innerHTML = "";
    ac.forEach((val, i) => {
      const col = document.createElement("div");
      col.className = "bar-col";
      const bar = document.createElement("div");
      bar.className = "bar-fill";
      bar.style.height = Math.max(8, Math.round((Math.abs(val) / maxV) * 110)) + "px";
      bar.style.background = Math.abs(val) <= 1 ? "#0072B2" : "#D55E00";
      bar.title = "C_" + (i + 1) + " = " + val;
      const lbl = document.createElement("span");
      lbl.style.fontSize = "0.75rem";
      lbl.textContent = String(val);
      const klbl = document.createElement("span");
      klbl.style.fontSize = "0.7rem";
      klbl.style.color = "#4b5563";
      klbl.textContent = "k=" + (i + 1);
      col.appendChild(lbl);
      col.appendChild(bar);
      col.appendChild(klbl);
      chart.appendChild(col);
    });
    meta.textContent = "Sequence (n=" + item.n + "): [" + item.sequence.join(", ") + "] | max |C_k| = " + item.max_nontrivial_abs_autocorrelation;
    if (live) live.textContent = "Displayed sidelobe profile for n=" + item.n;
  }

  const profilesUrl = document.body.getAttribute("data-profiles") || "profiles.json";
  fetch(profilesUrl).then((r) => r.json()).then((data) => {
    const items = data.barker.filter((x) => x.n >= 3).concat([data.sharp15]);
    items.forEach((it, idx) => {
      const opt = document.createElement("option");
      opt.value = String(idx);
      opt.textContent = it.n === 15 ? "n=15 Adversarial Sharpness (max |C_k|=2)" : "n=" + it.n + " Barker Witness (max |C_k|<=1)";
      sel.appendChild(opt);
    });
    sel.addEventListener("change", () => renderProfile(items[Number(sel.value)]));
    renderProfile(items[items.length - 2]);
    sel.value = String(items.length - 2);
  }).catch(() => {});
})();
"""
    (SITE_DIR / "app.js").write_text(js, encoding="utf-8", newline="\n")

    csp = "default-src 'self'; script-src 'self'; style-src 'self'; img-src 'self' data:; object-src 'none'; base-uri 'self'"
    page = f"""<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <meta http-equiv="Content-Security-Policy" content="{csp}">
  <title>barker-hadamard-frontier — Proof Blueprint &amp; Barker Sidelobe Explorer</title>
  <link rel="stylesheet" href="style.css">
</head>
<body data-profiles="profiles.json">
  <a class="skip-link" href="#main-content">Skip to main content</a>
  <header>
    <h1>barker-hadamard-frontier (v1.0.0)</h1>
    <p class="subtitle">Zero-Mathlib Lean 4.35.0 Six-Kernel Formalization · Odd Barker Classification &amp; Reduction to Ryser's Circulant Hadamard Conjecture</p>
    <div class="notice" role="note">
      <strong>Epistemic Status:</strong> Not peer reviewed. Unconditionally proves <code>T1a</code>–<code>T1h</code>, <code>T2a</code>–<code>T2f</code>, <code>T3b</code> (filtering any <code>n &gt; 13</code> to <code>n = 4u&sup2; &ge; 36</code>), <code>T3c</code>, and proves the kernel-checked reduction <code>H_CirculantHadamard → UpstreamBarkerConjecture</code> (<code>T3a</code>, <code>T3d</code>) — ALL 40/40 audited declarations strictly on <code>[propext, Quot.sound]</code> with ZERO <code>Classical.choice</code>. Does <em>not</em> claim an unconditional proof of <code>H_CirculantHadamard</code>.
    </div>
  </header>
  <main id="main-content">
    <div id="live-status" class="skip-link" aria-live="polite"></div>
    <div class="tabs" role="tablist" aria-label="Observatory views">
      <button class="tab-btn" role="tab" id="tab-blueprint" aria-selected="true" aria-controls="panel-blueprint">Proof Blueprint (19 Targets)</button>
      <button class="tab-btn" role="tab" id="tab-explorer" aria-selected="false" aria-controls="panel-explorer" tabindex="-1">Sidelobe Explorer</button>
      <button class="tab-btn" role="tab" id="tab-axioms" aria-selected="false" aria-controls="panel-axioms" tabindex="-1">Six-Kernel Axiom Audit</button>
    </div>

    <section id="panel-blueprint" role="tabpanel" aria-labelledby="tab-blueprint">
      <h2>Formal Theorem Dependency Blueprint</h2>
      <p>Axiom legend: <code>P = propext</code>, <code>Q = Quot.sound</code>. <strong>100% zero <code>Classical.choice</code></strong>, zero <code>sorryAx</code>, zero <code>_native</code>, zero custom axioms.</p>
      <table>
        <thead><tr><th>ID</th><th>Theorem</th><th>Lean Declaration</th><th>Pillar</th><th>Axioms</th><th>Status</th><th>Dependencies</th></tr></thead>
        <tbody>
          {"".join(rows_html)}
        </tbody>
      </table>
    </section>

    <section id="panel-explorer" role="tabpanel" aria-labelledby="tab-explorer" hidden>
      <h2>Interactive Barker Sidelobe &amp; Sharpness Explorer</h2>
      <label for="seq-select"><strong>Select verified sequence:</strong></label>
      <select id="seq-select"></select>
      <p id="seq-meta"></p>
      <div id="sidelobe-chart" class="bar-grid" aria-label="Aperiodic autocorrelation bar chart"></div>
    </section>

    <section id="panel-axioms" role="tabpanel" aria-labelledby="tab-axioms" hidden>
      <h2>Verbatim Lean 4.35.0 Axiom Audit (40 Declarations — Zero Classical.choice)</h2>
      <pre>{html.escape(axioms_text)}</pre>
    </section>
  </main>
  <footer>
    <p>Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA · ORCID 0009-0006-8168-9648) · Code: Apache-2.0 · Docs: CC-BY-4.0</p>
  </footer>
  <script src="app.js"></script>
</body>
</html>
"""
    (SITE_DIR / "index.html").write_text(page, encoding="utf-8", newline="\n")
    (BLUEPRINT_DIR / "index.html").write_text(
        page.replace('href="style.css"', 'href="../style.css"')
        .replace('src="app.js"', 'src="../app.js"')
        .replace('data-profiles="profiles.json"', 'data-profiles="../profiles.json"'),
        encoding="utf-8",
        newline="\n",
    )
    print("Built WCAG 2.2 AA strict-CSP Blueprint & Sidelobe Explorer in docs/site/.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
