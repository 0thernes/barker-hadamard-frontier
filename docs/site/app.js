(function () {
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
