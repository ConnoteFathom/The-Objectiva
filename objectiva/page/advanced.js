// Advanced: the full instrument under the three steps, shown or hidden, remembered.
function setAdvanced(on) {
  $("advanced").hidden = !on;
  $("advBtn").setAttribute("aria-pressed", String(on));
  store("advanced", on ? "1" : "");
  if (on && preview) drawChart();
}
$("advBtn").onclick = () => {
  const on = $("advanced").hidden; setAdvanced(on);
  if (on) $("advanced").scrollIntoView({ behavior: "smooth", block: "start" });
};
setAdvanced(recall("advanced") === "1");
for (const [g, first] of [["in", "force"], ["out", "cards"]]) {
  const v = recall("pane." + g);
  if (v && document.querySelector(`.seg[data-group="${g}"] [data-show="${v}"]`)) showPane(g, v); else showPane(g, first);
}

// Downloads. Each one first makes sure the result matches what is on the page now.
function download(name, text, type) {
  const a = document.createElement("a");
  a.href = URL.createObjectURL(new Blob([text], { type })); a.download = name;
  document.body.appendChild(a); a.click(); a.remove();
  setTimeout(() => URL.revokeObjectURL(a.href), 1000);
}
function csv(rows) {
  const cell = v => { const s = String(v ?? ""); return /[",\n]/.test(s) ? `"${s.replace(/"/g, '""')}"` : s; };
  return rows.map(r => r.map(cell).join(",")).join("\r\n") + "\r\n";
}
function stamp() { return new Date().toISOString().slice(0, 16).replace("T", "-").replace(":", ""); }
async function freshResult() {
  let sig = null;
  try { sig = JSON.stringify(requestBody()); } catch (e) {}
  if (result && sig === lastSig) return true;
  stopTimer();
  if (!(await fetchRun())) return false;
  render(); return true;
}
function cellRows(cells) {
  return Object.entries(cells).flatMap(([n, cs]) => cs.map(c => [n, c.attribute, ...c.state.map(v => +Number(v).toFixed(6)), c.verdict, c.end]));
}
$("dlTable").onclick = async () => {
  if (!(await freshResult())) return;
  const rows = [["moment", "line", "t", "speaker", "attribute", "C", "E", "A", "verdict", "end", "observed"]];
  result.steps.forEach((s, i) => cellRows(s.cells).forEach(r => rows.push(["after line", i + 1, s.time, ...r, ""])));
  const tEnd = Math.max(result.steps.length - 1, 0) * result.gap + result.t_end;
  cellRows(result.final).forEach(r => rows.push(["end", "", tEnd, ...r, obsOf(r[0], r[1])]));
  download(`objectiva-results-${stamp()}.csv`, csv(rows), "text/csv");
};
$("dlSeries").onclick = async () => {
  if (!(await freshResult())) return;
  const rows = [["t", "line", "phase", "speaker", "attribute", "C", "E", "A", "end"]];
  for (const fr of result.frames)
    for (const [n, cs] of Object.entries(frameCells(fr)))
      for (const c of cs) rows.push([+fr.t.toFixed(6), fr.step + 1, fr.tail ? "settling" : "talk", n, c.attribute, ...c.state, c.end]);
  download(`objectiva-series-${stamp()}.csv`, csv(rows), "text/csv");
};
$("dlRun").onclick = async () => {
  if (!(await freshResult())) return;
  const { frames, ...rest } = result, { s } = picked();
  const out = { kind: RUN_KIND, version: 1, created: new Date().toISOString(),
    scenario: snapshot(s ? s.name : "My run"), request: JSON.parse(lastSig), result: rest };
  download(`objectiva-run-${stamp()}.json`, JSON.stringify(out, null, 2), "application/json");
};

// Sweeps: the same conversation run once per value of one setting (see objectiva/sweep.py).
const SWEEP_RANGE = { lam: [0.001, 2, true], alpha: [0.5, 10], beta: [0.1, 5], gamma: [0.1, 5], delta: [0.5, 14], eta: [0.1, 5],
  kappa: [0, 4], rho: [0, 0.1], omega: [0, 5], kappa_r: [0, 5], gap: [0, 10], t_end: [10, 1000, true] };
const ENDS = ["asis", "vanature", "eclipse", "unresolved", "displaced"];
let sweepOut = null, sweepSig = null;

function sweepVars(labels) {
  $("swVary").innerHTML = Object.entries(labels).map(([k, l]) => `<option value="${k}">${esc(l)}</option>`).join("");
  let saved = null;
  try { saved = JSON.parse(recall("sweep") || "null"); } catch (e) {}
  if (saved && labels[saved.vary]) {
    $("swVary").value = saved.vary; $("swFrom").value = saved.from; $("swTo").value = saved.to;
    $("swSteps").value = saved.steps; $("swLog").checked = !!saved.log;
  } else sweepRange();
}
function sweepRange() {
  const [lo, hi, log] = SWEEP_RANGE[$("swVary").value] || [0, 1];
  $("swFrom").value = lo; $("swTo").value = hi; $("swLog").checked = !!log;
}
$("swVary").onchange = sweepRange;

// The value a setting has on the page now, to mark on the map (null for a changing force).
function currentValue(vary) {
  const id = { alpha: "p0", beta: "p1", gamma: "p2", delta: "p3", eta: "p4", kappa: "kappa", rho: "rho", omega: "omega", kappa_r: "kappaR", gap: "gap", t_end: "tend" }[vary];
  if (id) return parseFloat($(id).value);
  return force.shape === "constant" ? parseFloat(force.lam) : null;
}
// Two close values, with just enough digits to tell them apart.
function pair([a, b]) {
  for (let p = 3; p < 8; p++) { const x = +a.toPrecision(p), y = +b.toPrecision(p); if (x !== y) return [String(x), String(y)]; }
  return [String(+a.toPrecision(8)), String(+b.toPrecision(8))];
}
function fmtV(v) { return v === 0 ? "0" : Math.abs(v) >= 1000 || Math.abs(v) < 0.001 ? Number(v).toExponential(2) : String(+Number(v).toPrecision(3)); }

async function runSweep() {
  let body;
  try {
    body = { run: requestBody(), vary: $("swVary").value, from: parseFloat($("swFrom").value), to: parseFloat($("swTo").value),
             steps: parseInt($("swSteps").value, 10), log: $("swLog").checked };
    if ([body.from, body.to, body.steps].some(Number.isNaN)) throw new Error("The sweep needs a start, an end and a number of steps.");
  } catch (e) { $("swNote").textContent = ""; $("swOut").innerHTML = `<p class="error" style="padding:12px 0 0">${esc(e.message)}</p>`; return; }
  store("sweep", JSON.stringify({ vary: body.vary, from: body.from, to: body.to, steps: body.steps, log: body.log }));
  $("swRun").disabled = true; $("swRun").textContent = "Sweeping…";
  $("swNote").textContent = `${body.steps} runs, then narrowing down…`;
  try {
    const out = await post("/sweep", body);
    sweepOut = out; sweepSig = JSON.stringify(body);
    $("swNote").textContent = `${out.runs} runs`;
    drawSweep();
  } catch (e) {
    $("swNote").textContent = "";
    $("swOut").innerHTML = `<p class="error" style="padding:12px 0 0">${esc(problem(e))}</p>`;
  } finally { $("swRun").disabled = false; $("swRun").textContent = "Run sweep"; }
}

function drawSweep() {
  const d = sweepOut; if (!d) return;
  if (!d.cells.length) { $("swOut").innerHTML = '<p class="empty" style="margin-top:12px">Nobody holds anything in this conversation, so there is nothing to sweep.</p>'; return; }
  const n = d.values.length, W = 640, L = 132, R = 8, T = 18, RH = 18, GAP = 6, w = W - L - R;
  const rowsN = d.cells.length + (d.agreement ? 1 : 0);
  const H = T + rowsN * (RH + GAP) + 26, step = w / n;
  const tv = v => (d.log ? Math.log(v) : v), t0 = tv(d.values[0]), t1 = tv(d.values[n - 1]);
  const xv = v => L + step * (0.5 + (n - 1) * (tv(v) - t0) / (t1 - t0));
  let svg = "";
  d.cells.forEach((c, r) => {
    const y = T + r * (RH + GAP);
    const name = `${c.speaker} · ${c.attribute}`;
    svg += `<text class="lab" x="${L - 8}" y="${y + RH / 2 + 4}" text-anchor="end">${esc(name.length > 22 ? name.slice(0, 21) + "…" : name)}<title>${esc(name)}</title></text>`;
    // one rect per value (hover target), then a label over each long enough run of the same end
    for (let i = 0; i < n; i++) {
      const e = c.ends[i];
      const color = e ? `var(--${e})` : "var(--sunk)";
      svg += `<rect class="cellr" data-r="${r}" data-i="${i}" x="${(L + i * step + 1).toFixed(1)}" y="${y}" width="${(step - 2).toFixed(1)}" height="${RH}" rx="2" fill="${color}"/>`;
    }
    let i = 0;
    while (i < n) {
      let j = i; while (j + 1 < n && c.ends[j + 1] === c.ends[i]) j++;
      const span = (j - i + 1) * step, e = c.ends[i];
      if (e && span > e.length * 6.2 + 8) svg += `<text class="runlab" x="${(L + (i + j + 1) / 2 * step).toFixed(1)}" y="${y + RH / 2 + 3.5}" text-anchor="middle">${e}</text>`;
      i = j + 1;
    }
    for (const fl of d.flips.filter(f => f.speaker === c.speaker && f.attribute === c.attribute))
      svg += `<line class="flip" x1="${xv(fl.at).toFixed(1)}" x2="${xv(fl.at).toFixed(1)}" y1="${y - 3}" y2="${y + RH + 3}"/>`;
  });
  if (d.agreement) {
    // one more row: the share of your observations the engine gets right at each value
    const y = T + d.cells.length * (RH + GAP);
    svg += `<text class="lab" x="${L - 8}" y="${y + RH / 2 + 4}" text-anchor="end" font-weight="600">agreement</text>`;
    d.agreement.forEach((r, i) => {
      svg += `<rect class="cellr agr" data-a="${i}" x="${(L + i * step + 1).toFixed(1)}" y="${y}" width="${(step - 2).toFixed(1)}" height="${RH}" rx="2" fill="var(--accent)" fill-opacity="${(0.08 + 0.92 * r).toFixed(2)}"/>`;
    });
  }
  const yb = T + rowsN * (RH + GAP) - GAP + 6;
  svg += `<line class="axis" x1="${L}" x2="${L + w}" y1="${yb}" y2="${yb}"/>`;
  const ticks = [0, Math.floor((n - 1) / 2), n - 1];
  for (const i of ticks) svg += `<text class="tickl" x="${(L + (i + 0.5) * step).toFixed(1)}" y="${yb + 13}" text-anchor="middle">${fmtV(d.values[i])}</text>`;
  svg += `<text class="tickl" x="${L - 8}" y="${yb + 13}" text-anchor="end">${esc(d.label)}${d.log ? " (log)" : ""}</text>`;
  const cur = currentValue(d.vary);
  if (cur !== null && Number.isFinite(cur) && cur >= d.values[0] && cur <= d.values[n - 1] && (!d.log || cur > 0)) {
    const x = xv(cur).toFixed(1);
    svg += `<line class="cur" x1="${x}" x2="${x}" y1="${T - 12}" y2="${yb}"/><text class="tickl" x="${x}" y="${T - 8}" text-anchor="middle">now ${fmtV(cur)}</text>`;
  }
  const used = ENDS.filter(e => d.cells.some(c => c.ends.includes(e)));
  const legend = `<div class="legend">${used.map(e => `<span><i style="background:var(--${e})"></i>${e}</span>`).join("")}<span><svg width="10" height="12" style="vertical-align:-2px"><line x1="5" x2="5" y1="0" y2="12" stroke="currentColor" stroke-width="1.5"/></svg> where an end changes</span></div>`;
  const best = d.agreement
    ? `<p class="caption" style="margin:10px 0 0;color:var(--ink)">Best agreement with your ${d.observed} observation${d.observed === 1 ? "" : "s"}: <b>${Math.round(d.best.rate * 100)}%</b> at ${esc(d.label)} `
      + (d.best.values.length === 1 ? `= ${fmtV(d.best.values[0])}` : `from ${fmtV(d.best.values[0])} to ${fmtV(d.best.values[d.best.values.length - 1])} (${d.best.values.length} of ${n} values)`) + `. Darker squares in the agreement row agree more.</p>`
    : "";
  const flips = d.flips.length
    ? `<ul class="flips">${d.flips.map(fl => `<li><b>${esc(fl.speaker)} · ${esc(fl.attribute)}</b>: ${fl.from} → ${fl.to || "nothing held"} at ${esc(d.label)} ≈ <span class="v">${fmtV(fl.at)}</span> <span class="caption">(between ${pair(fl.between).join(" and ")})</span></li>`).join("")}</ul>`
    : `<p class="caption" style="margin-top:10px">No end changes anywhere in this range.</p>`;
  $("swOut").innerHTML = `<div class="map"><svg viewBox="0 0 ${W} ${H}" role="img" aria-label="Where each cell ends across the sweep">${svg}</svg></div>${legend}${best}${flips}`;
}

// Hover: the value, the end and the numbers under the pointer.
const tip = document.createElement("div"); tip.className = "tip"; tip.hidden = true; document.body.appendChild(tip);
$("swOut").addEventListener("mousemove", e => {
  const el = e.target.closest("rect.cellr");
  if (!el || !sweepOut) { tip.hidden = true; return; }
  if (el.dataset.a !== undefined) {
    const i = +el.dataset.a, r = sweepOut.agreement[i];
    tip.innerHTML = `<b>agreement</b> at ${esc(sweepOut.label)} = ${fmtV(sweepOut.values[i])}<br>${Math.round(r * sweepOut.observed)} of ${sweepOut.observed} observations match (${Math.round(r * 100)}%)`;
    tip.hidden = false;
    tip.style.left = Math.min(e.clientX + 12, innerWidth - tip.offsetWidth - 8) + "px"; tip.style.top = (e.clientY + 14) + "px";
    return;
  }
  const c = sweepOut.cells[+el.dataset.r], i = +el.dataset.i, st = c.states[i];
  tip.innerHTML = `<b>${esc(c.speaker)} · ${esc(c.attribute)}</b> at ${esc(sweepOut.label)} = ${fmtV(sweepOut.values[i])}<br>`
    + (st ? `${c.ends[i]} · C ${f(st[0])} · E ${f(st[1])} · A ${f(st[2])}` : "not held at this value");
  tip.hidden = false;
  tip.style.left = Math.min(e.clientX + 12, innerWidth - tip.offsetWidth - 8) + "px"; tip.style.top = (e.clientY + 14) + "px";
});
$("swOut").addEventListener("mouseleave", () => { tip.hidden = true; });
$("swRun").onclick = runSweep;
$("swGrid").onclick = () => {
  if (!sweepOut) { $("swNote").textContent = "Run a sweep first."; return; }
  const agr = sweepOut.agreement, rows = [[sweepOut.vary, "speaker", "attribute", "C", "E", "A", "end", ...(agr ? ["agreement"] : [])]];
  sweepOut.values.forEach((v, i) => sweepOut.cells.forEach(c => { const st = c.states[i]; if (st) rows.push([v, c.speaker, c.attribute, ...st, c.ends[i], ...(agr ? [agr[i]] : [])]); }));
  download(`objectiva-sweep-${sweepOut.vary}-${stamp()}.csv`, csv(rows), "text/csv");
};
$("swFlips").onclick = () => {
  if (!sweepOut) { $("swNote").textContent = "Run a sweep first."; return; }
  const rows = [["speaker", "attribute", "from", "to", sweepOut.vary, "between", "and"]];
  sweepOut.flips.forEach(fl => rows.push([fl.speaker, fl.attribute, fl.from, fl.to || "", fl.at, ...fl.between]));
  download(`objectiva-flips-${sweepOut.vary}-${stamp()}.csv`, csv(rows), "text/csv");
};

// Batch: many conversations at once (see objectiva/batch.py), scored together.
let batchOut = null;
async function runBatch(payload, what) {
  let base;
  try { base = requestBody(); } catch (e) { $("bOut").innerHTML = `<p class="error" style="padding:12px 0 0">${esc(e.message)}</p>`; return; }
  delete base.lines; delete base.observed;
  $("bOut").innerHTML = `<p class="caption" style="margin-top:12px">Running ${esc(what)}…</p>`;
  $("bOpen").disabled = true;
  try {
    const out = await post("/batch", { run: base, ...payload });
    batchOut = { ...out, source: what }; drawBatch();
  } catch (e) {
    $("bOut").innerHTML = `<p class="error" style="padding:12px 0 0">${esc(problem(e))}</p>`;
  } finally { $("bOpen").disabled = false; }
}

function drawBatch() {
  const d = batchOut, p = d.pooled, convs = d.conversations;
  const score = p.n
    ? `<div class="agree"><div class="score"><span class="big">${Math.round(p.rate * 100)}%</span>
        <span>${p.matched} of ${p.n} observed ${p.n === 1 ? "cell matches" : "cells match"}, across ${convs.length} conversation${convs.length === 1 ? "" : "s"}</span>
        <span>Cohen's kappa ${p.kappa === null ? "n/a" : p.kappa.toFixed(2)}</span></div>${confTable(p.confusion)}</div>`
    : `<p class="caption" style="margin-top:12px">${convs.length} conversation${convs.length === 1 ? "" : "s"} run. No observations to score: add rows with <code>speaker</code>, <code>attribute</code> and <code>observed</code>.</p>`;
  const probs = d.problems ? `<p class="error" style="padding:8px 0 0">${d.problems} problem${d.problems === 1 ? "" : "s"}: see the rows marked below.</p>` : "";
  const rows = convs.map((c, i) => `<tr class="pick" data-b="${i}" title="Open this conversation on the page"><td>${esc(c.id)}</td><td class="n">${c.lines}</td><td class="n">${c.cells}</td><td class="n">${c.observed}</td>`
    + `<td class="n">${c.rate === null ? "" : Math.round(c.rate * 100) + "%"}</td><td class="prob">${c.problems.map(esc).join("<br>")}</td></tr>`).join("");
  $("bOut").innerHTML = `<p class="caption" style="margin:12px 0 0">From ${esc(d.source)}.</p>${score}${probs}
    <div class="tablewrap bsum"><table class="data"><thead><tr><th>conversation</th><th class="n">lines</th><th class="n">cells</th><th class="n">observed</th><th class="n">match</th><th></th></tr></thead><tbody>${rows}</tbody></table></div>
    <p class="caption" style="margin-top:6px">Click a conversation to open it on the page with its observations.</p>`;
}

// A force as the command line spells it ("0.3", "ramp:0.01,2,0,20", "steps:0,0.1;2,1") in the Force tab's terms.
function specToForce(spec) {
  const [shape, rest] = spec.includes(":") ? spec.split(":", 2) : ["constant", spec];
  if (!SHAPES[shape]) return undefined;
  if (shape === "steps") return { shape, levels: rest.split(";").map(r => r.split(",").map(Number)) };
  const vals = rest.split(",").map(Number), out = { shape };
  SHAPES[shape].fields.forEach(([n], i) => { out[n] = vals[i] === undefined ? "" : vals[i]; });
  return out;
}

$("bOpen").onclick = () => $("bFile").click();
$("bFile").onchange = async () => {
  const f = $("bFile").files[0]; $("bFile").value = "";
  if (f) runBatch({ csv: await f.text() }, f.name);
};
$("bOut").addEventListener("click", e => {
  const tr = e.target.closest("tr[data-b]"); if (!tr || !batchOut) return;
  const c = batchOut.inputs[+tr.dataset.b];
  const sc = clean({ name: c.id, lines: c.lines, observed: c.observed, rivals: c.rivals, ...(c.settings || {}),
    force: typeof c.force === "string" ? specToForce(c.force) : c.force });
  if (sc) { apply(sc); setAdvanced(true); showPane("out", "table"); note(`Opened “${c.id}” from the batch.`); }
});
$("bTemplate").onclick = async () => {
  try { download("objectiva-batch-template.csv", await (await fetch("/batch-template.csv")).text(), "text/csv"); }
  catch (e) { $("bOut").innerHTML = `<p class="error" style="padding:12px 0 0">${CLOSED}</p>`; }
};
$("bCells").onclick = () => {
  if (!batchOut) { $("bOut").insertAdjacentHTML("afterbegin", '<p class="caption" style="margin-top:12px">Run a batch first.</p>'); return; }
  const rows = [["conversation", "speaker", "attribute", "C", "E", "A", "verdict", "end", "observed", "match"]];
  for (const c of batchOut.cells) rows.push([c.conversation, c.speaker, c.attribute, ...(c.state || ["", "", ""]), c.verdict, c.end, c.observed, c.match === null ? "" : c.match ? "yes" : "no"]);
  download(`objectiva-batch-cells-${stamp()}.csv`, csv(rows), "text/csv");
};
$("bSummary").onclick = () => {
  if (!batchOut) { $("bOut").insertAdjacentHTML("afterbegin", '<p class="caption" style="margin-top:12px">Run a batch first.</p>'); return; }
  const rows = [["conversation", "lines", "cells", "observed", "matched", "agreement", "force", "problems"]];
  for (const c of batchOut.conversations) rows.push([c.id, c.lines, c.cells, c.observed, c.matched, c.rate ?? "", c.force || "", c.problems.join(" | ")]);
  const p = batchOut.pooled;
  rows.push(["ALL", "", "", p.n, p.matched, p.rate ?? "", "", `Cohen's kappa ${p.kappa === null ? "n/a" : p.kappa}`]);
  download(`objectiva-batch-summary-${stamp()}.csv`, csv(rows), "text/csv");
};
