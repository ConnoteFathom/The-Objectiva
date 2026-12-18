const $ = id => document.getElementById(id);
// Calls to the engine (web.py). Calls that save or change settings carry X-Objectiva, so only this page can make them.
const JSON_POST = { "Content-Type": "application/json" }, UPD = { headers: { ...JSON_POST, "X-Objectiva": "1" } };
const CLOSED = "The engine window is closed. Start it again and reload this page.";
async function post(path, body, headers = JSON_POST, fallback = "something went wrong") {
  const r = await fetch(path, { method: "POST", headers, body: JSON.stringify(body) });
  const d = await r.json();
  if (!r.ok) throw new Error(d.error || fallback);
  return d;
}
// What to say when a call fails: the engine's own words, or that its window was closed.
function problem(e) { return e.message.includes("fetch") ? CLOSED : e.message; }
let defaults = { params: [5, 1, 1, 7, 1], lam: 0.01, kappa: 2, rho: 0, omega: 0, kappa_r: 0 }, result = null, chosen = null, preview = null;
// Playback: frame is the moment being shown (an index into result.frames), or null when not playing.
let frame = null, timer = null, lastSig = null;

// Each shape's fields, in the order the command line takes them. Time is the conversation's clock:
// 0 at the first line, then "time between lines" for each line after it.
const SHAPES = {
  constant: { help: "One number for the whole conversation, like before.",
    fields: [["lam", "force λ", null]] },
  ramp: { help: "Holds the first level until the start time, moves in a straight line to the second level by the end time, then stays there.",
    fields: [["start", "level at first", 0.01], ["end", "level at last", 2], ["t0", "starts moving at time", 0], ["t1", "arrives at time", 20]] },
  fade: { help: "Starts at the first level and eases toward the second. After one “time constant” it has gone about two thirds of the way.",
    fields: [["start", "level at first", 2], ["end", "level it eases to", 0.01], ["tau", "time constant", 5]] },
  pulse: { help: "Stays at the usual level, then jumps to the burst level for a while. Leave “repeat every” empty for a single burst.",
    fields: [["base", "usual level", 0.01], ["peak", "burst level", 2], ["at", "burst starts at time", 1], ["width", "burst lasts", 1], ["period", "repeat every (optional)", ""]] },
  sine: { help: "Swings around a middle level. The swing can be at most the middle level, so the force never goes below 0. A bigger speed swings faster.",
    fields: [["mean", "middle level", 1], ["amp", "swing up and down", 0.9], ["omega", "speed ω", 0.5]] },
  steps: { help: "Each row says: from this time on, the force is this level. Times must go up row by row.", fields: [] }
};
const STEP_LEVELS = [[0, 0.01], [2, 2], [5, 0.01]];
let force = { shape: "constant" }, levels = STEP_LEVELS.map(r => r.slice());

function store(k, v) { try { localStorage.setItem("objectiva." + k, v); } catch (e) {} }
function recall(k) { try { return localStorage.getItem("objectiva." + k); } catch (e) { return null; } }

function setDefaults() {
  defaults.params.forEach((v, i) => $("p" + i).value = v);
  $("gap").value = 1; $("tend").value = 400; $("kappa").value = defaults.kappa; $("rho").value = defaults.rho;
  $("omega").value = defaults.omega || 0;
  $("kappaR").value = defaults.kappa_r || 0;
  $("sharedNot").checked = false;
  force = { shape: "constant", lam: defaults.lam }; levels = STEP_LEVELS.map(r => r.slice());
  renderForce();
}

function fieldValue(shape, name) {
  if (force.shape === shape && force[name] !== undefined) return force[name];
  const fd = SHAPES[shape].fields.find(x => x[0] === name);
  return name === "lam" ? defaults.lam : fd[2];
}

function renderForce() {
  const shape = force.shape;
  $("shape").value = shape;
  $("shapeHelp").textContent = SHAPES[shape].help;
  if (shape === "steps") {
    $("fields").innerHTML = "";
    let html = '<div class="levels"><span class="help" style="margin:0">from time</span><span class="help" style="margin:0">the force is</span><span></span>';
    levels.forEach((r, i) => {
      html += `<input type="number" step="any" min="0" data-row="${i}" data-col="0" value="${esc(r[0])}" aria-label="from time">`
        + `<input type="number" step="any" min="0" data-row="${i}" data-col="1" value="${esc(r[1])}" aria-label="force level">`
        + `<button data-del="${i}" title="Remove this row" aria-label="Remove this row" ${levels.length < 2 ? "disabled" : ""}>×</button>`;
    });
    html += '</div><div class="row" style="margin-top:8px"><button id="addRow">Add a row</button></div>';
    $("levelsBox").innerHTML = html;
  } else {
    $("levelsBox").innerHTML = "";
    $("fields").innerHTML = SHAPES[shape].fields.map(([n, label]) =>
      `<label>${esc(label)}<input type="number" step="any" min="0" data-f="${n}" value="${esc(fieldValue(shape, n))}"></label>`).join("");
  }
  readForce();
  schedulePreview();
}

function readForce() {
  const shape = $("shape").value;
  const out = { shape };
  if (shape === "steps") {
    out.levels = levels.map(r => r.slice());
  } else {
    document.querySelectorAll("#fields [data-f]").forEach(el => { out[el.dataset.f] = el.value.trim() === "" ? "" : el.value; });
  }
  force = out;
  store("force", JSON.stringify({ force, levels }));
  return out;
}

function forceBody() {
  const f = readForce(), body = { shape: f.shape };
  if (f.shape === "steps") {
    body.levels = f.levels.map(r => r.map(Number));
    if (body.levels.some(r => r.some(Number.isNaN))) throw new Error("Every step row needs a time and a level.");
    return body;
  }
  for (const [n, label] of SHAPES[f.shape].fields) {
    if (n === "period" && f[n] === "") continue;
    const v = parseFloat(f[n]);
    if (Number.isNaN(v)) throw new Error(`The force needs a number for “${label}”.`);
    body[n] = v;
  }
  return body;
}

function lineCount() { return engineLines().filter(l => l.trim()).length; }

// The span the picture shows: long enough for the shape to play out and for every line, not the whole run on.
function previewHorizon() {
  const gap = parseFloat($("gap").value) || 0, tend = parseFloat($("tend").value) || 0;
  const talk = Math.max(lineCount() - 1, 0) * gap, full = talk + tend;
  const f = force, n = k => parseFloat(f[k]) || 0;
  let key = 0;
  if (f.shape === "ramp") key = Math.max(n("t0"), n("t1"));
  if (f.shape === "fade") key = 5 * n("tau");
  if (f.shape === "pulse") key = f.period !== "" && n("period") > 0 ? 3 * n("period") : n("at") + n("width");
  if (f.shape === "sine") key = n("omega") > 0 ? 3 * 2 * Math.PI / n("omega") : 0;
  if (f.shape === "steps") key = Math.max(0, ...levels.map(r => Number(r[0]) || 0));
  const want = Math.max(talk, key) * 1.25 + 2;
  return Math.max(1, Math.min(full || want, want));
}

let previewTimer = null, previewSeq = 0;
function schedulePreview() { clearTimeout(previewTimer); previewTimer = setTimeout(updatePreview, 250); }

async function updatePreview() {
  const seq = ++previewSeq;
  let body;
  try {
    body = { force: forceBody(), horizon: previewHorizon(), params: [0, 1, 2, 3, 4].map(i => parseFloat($("p" + i).value)) };
    if (body.params.some(Number.isNaN)) delete body.params;
  } catch (e) { showPreviewError(e.message); return; }
  try {
    const r = await fetch("/force", { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify(body) });
    const out = await r.json();
    if (seq !== previewSeq) return;
    if (!r.ok) throw new Error(out.error || "something went wrong");
    preview = out; drawChart();
  } catch (e) {
    if (seq === previewSeq) showPreviewError(problem(e));
  }
}

function showPreviewError(msg) {
  preview = null;
  $("chart").innerHTML = `<p class="error" style="margin:0">${esc(msg)}</p>`;
  $("spec").innerHTML = "";
}

function drawChart() {
  const d = preview; if (!d) return;
  const W = 320, H = 130, L = 34, R = 8, T = 10, B = 22, w = W - L - R, h = H - T - B;
  const top = Math.max(d.hi, d.lam_c, 1e-6) * 1.12;
  const x = t => L + w * t / d.horizon, y = v => T + h * (1 - v / top);
  const path = d.curve.map((p, i) => `${i ? "L" : "M"}${x(p[0]).toFixed(1)},${y(p[1]).toFixed(1)}`).join("");
  const gap = parseFloat($("gap").value) || 0;
  let ticks = "";
  for (let i = 0; i < lineCount(); i++) {
    const t = i * gap; if (t > d.horizon) break;
    ticks += `<line class="tick" x1="${x(t)}" x2="${x(t)}" y1="${T + h}" y2="${T + h + 5}"/>`;
  }
  let now = "", t = null;
  if (result && frame !== null) t = result.frames[frame].t;
  else if (result && chosen !== null && result.steps[chosen]) t = result.steps[chosen].time;
  if (t !== null && t <= d.horizon) now = `<line class="now" x1="${x(t)}" x2="${x(t)}" y1="${T}" y2="${T + h}"/>`;
  const yc = y(d.lam_c);
  $("chart").innerHTML = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="The force over time">
    <line class="axis" x1="${L}" x2="${L}" y1="${T}" y2="${T + h}"/><line class="axis" x1="${L}" x2="${L + w}" y1="${T + h}" y2="${T + h}"/>
    <line class="crit" x1="${L}" x2="${L + w}" y1="${yc}" y2="${yc}"/>
    <text x="${L + w}" y="${yc - 3}" text-anchor="end">critical λc ${f(d.lam_c)}</text>
    <path class="curve" d="${path}"/>${ticks}${now}
    <text x="${L - 4}" y="${T + 4}" text-anchor="end">${+top.toPrecision(2)}</text>
    <text x="${L - 4}" y="${T + h}" text-anchor="end">0</text>
    <text x="${L}" y="${H - 4}">t = 0</text>
    <text x="${L + w}" y="${H - 4}" text-anchor="end">t = ${+d.horizon.toPrecision(3)}</text>
  </svg>`;
  $("spec").innerHTML = `The marks under the line are your lines. The dashed line is the critical level λ<sub>c</sub>: above it, an Eclipse cannot hold.`
    + `<br>Same as <code>--lam ${esc(d.spec)}</code> on the command line.`;
}

function esc(s) { return String(s).replace(/[&<>"]/g, c => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" })[c]); }
function f(x) { return Number(x).toFixed(3); }

function bar(label, v, color) {
  return `<div class="bar" title="${label} = ${f(v)}"><span>${label}</span><div class="track"><div class="fill" style="width:${Math.max(0, Math.min(1, v)) * 100}%;background:${color}"></div></div><span class="num">${f(v)}</span></div>`;
}

// Every cell at one playback moment: names and verdicts from the last line said, numbers from the frame.
function frameCells(fr) {
  const base = result.steps[fr.step].cells, out = {};
  for (const [n, rows] of Object.entries(fr.states))
    out[n] = rows.map((r, j) => ({ ...base[n][j], state: r.slice(0, 3), end: r[3] }));
  return out;
}

// Observations: where each speaker's attribute really ended, as {speaker: {attribute: end}}.
// Kept with the page, sent with every run, and scored against the end (see objectiva/observe.py).
let observed = {};
try { observed = JSON.parse(recall("observed") || "{}") || {}; } catch (e) { observed = {}; }
function obsOf(n, a) { return (observed[n] || {})[a] || ""; }
function setObs(n, a, v) {
  if (v) (observed[n] = observed[n] || {})[a] = v;
  else if (observed[n]) { delete observed[n][a]; if (!Object.keys(observed[n]).length) delete observed[n]; }
  store("observed", JSON.stringify(observed));
}
function obsCount() { return Object.values(observed).reduce((k, c) => k + Object.keys(c).length, 0); }

// The same score as observe.agreement in Python, worked out here so it updates as you mark.
function scoreObserved(final) {
  const pred = {};
  for (const [n, cs] of Object.entries(final)) for (const c of cs) pred[n + "\u0000" + c.attribute] = c.end;
  const pairs = [];
  for (const [n, cs] of Object.entries(observed)) for (const [a, e] of Object.entries(cs)) pairs.push([e, pred[n + "\u0000" + a] || "none"]);
  const N = pairs.length; if (!N) return null;
  const matched = pairs.filter(([o, p]) => o === p).length, po = matched / N;
  const labels = [...new Set(pairs.flat())];
  const pe = labels.reduce((t, k) => t + (pairs.filter(([o]) => o === k).length / N) * (pairs.filter(([, p]) => p === k).length / N), 0);
  const confusion = {};
  for (const [o, p] of pairs) { confusion[o] = confusion[o] || {}; confusion[o][p] = (confusion[o][p] || 0) + 1; }
  return { n: N, matched, rate: po, kappa: pe >= 1 ? null : (po - pe) / (1 - pe), confusion, labels };
}

// Observed (rows) against predicted (columns), with the matches shaded.
function confTable(confusion) {
  const ends = ENDS.concat(["none"]), obsL = ends.filter(e => confusion[e]), predL = ends.filter(e => Object.values(confusion).some(r => r[e]));
  return `<table class="data"><thead><tr><th>observed ↓ · predicted →</th>${predL.map(p => `<th class="n">${p}</th>`).join("")}</tr></thead><tbody>`
    + obsL.map(o => `<tr><td>${o}</td>${predL.map(p => `<td class="n${o === p ? " hit" : ""}">${confusion[o][p] || ""}</td>`).join("")}</tr>`).join("") + "</tbody></table>";
}

function renderAgree() {
  if (!result) { $("agree").innerHTML = ""; return; }
  const sc = scoreObserved(result.final);
  if (!sc) {
    $("agree").innerHTML = `<p class="caption" style="margin:0">Know how it really ended for someone? Pick it under <b>observed</b> to score the engine against it.</p>`;
    return;
  }
  const conf = confTable(sc.confusion);
  $("agree").innerHTML = `<div class="score"><span class="big">${Math.round(sc.rate * 100)}%</span>
      <span>${sc.matched} of ${sc.n} observed ${sc.n === 1 ? "cell matches" : "cells match"} the engine at the end</span>
      <span>Cohen's kappa ${sc.kappa === null ? "n/a" : sc.kappa.toFixed(2)}</span>
      <button id="obsClear" style="margin-left:auto">Clear observations</button></div>${conf}`;
}

function renderCards() {
  const atStep = chosen !== null, fr = frame !== null ? result.frames[frame] : null;
  const cells = fr ? frameCells(fr) : atStep ? result.steps[chosen].cells : result.final;
  const title = fr ? `at t = ${fmtT(fr.t)}` : atStep ? `right after line ${chosen + 1}` : "at the end";
  $("cardsTitle").textContent = "Speakers " + title;
  $("tableTitle").textContent = "Every cell " + title;
  const names = Object.keys(cells);
  if (!names.length) { $("cards").innerHTML = '<p class="empty">No speakers yet.</p>'; $("table").innerHTML = ""; return; }
  $("cards").innerHTML = names.map(n => {
    const rows = cells[n].map(c => `<div class="cell">
        <div class="cellhead"><span class="attr" title="${esc(c.attribute)}">${esc(c.attribute)}</span>
          <span class="verdict" title="verdict">${esc(c.verdict)}</span><span class="badge ${c.end}">${c.end}</span></div>
        ${obsOf(n, c.attribute) ? `<div class="obs">observed ${obsOf(n, c.attribute)}</div>` : ""}
        <div class="bars">${bar("C", c.state[0], "var(--c)")}${bar("E", c.state[1], "var(--e)")}${bar("A", c.state[2], "var(--a)")}</div>
      </div>`).join("");
    return `<div class="card"><h3>${esc(n)}</h3>${rows || '<p class="empty">Holds nothing yet.</p>'}</div>`;
  }).join("");
  // matches are judged at the end, whatever moment the table shows
  const atEnd = !fr && !atStep, finalEnd = {};
  for (const [n, cs] of Object.entries(result.final)) for (const c of cs) finalEnd[n + "\u0000" + c.attribute] = c.end;
  const pick = (n, a) => `<select data-obs data-n="${esc(n)}" data-a="${esc(a)}" aria-label="Observed end of ${esc(n)} ${esc(a)}"><option value="">—</option>`
    + ENDS.map(e => `<option${obsOf(n, a) === e ? " selected" : ""}>${e}</option>`).join("") + "</select>";
  const mark = (n, a) => { const o = obsOf(n, a); if (!o) return "<td></td>"; return finalEnd[n + "\u0000" + a] === o ? '<td class="ok" title="matches the end">✓</td>' : '<td class="miss" title="does not match the end">✗</td>'; };
  let rows = names.flatMap(n => cells[n].map(c => `<tr><td>${esc(n)}</td><td>${esc(c.attribute)}</td>`
      + c.state.map(v => `<td class="n">${f(v)}</td>`).join("") + `<td>${esc(c.verdict)}</td><td><span class="badge ${c.end}">${c.end}</span></td><td>${pick(n, c.attribute)}</td>${mark(n, c.attribute)}</tr>`));
  // observations of cells this run never made still count, as misses
  for (const [n, cs] of Object.entries(observed)) for (const a of Object.keys(cs))
    if (!(cells[n] || []).some(c => c.attribute === a) && !(n + "\u0000" + a in finalEnd))
      rows.push(`<tr class="gone"><td>${esc(n)}</td><td>${esc(a)}</td><td class="n">—</td><td class="n">—</td><td class="n">—</td><td></td><td>not held</td><td>${pick(n, a)}</td>${mark(n, a)}</tr>`);
  $("table").innerHTML = '<thead><tr><th>speaker</th><th>attribute</th><th class="n">C</th><th class="n">E</th><th class="n">A</th><th>verdict</th><th>end</th><th>observed</th><th><span class="sr-only">agrees</span></th></tr></thead><tbody>'
    + rows.join("") + "</tbody>";
  $("tableTitle").textContent = "Every cell " + title + (atEnd || !obsCount() ? "" : ". Matches are judged at the end.");
  renderAgree();
  renderSimple();
}
$("table").addEventListener("change", e => {
  const el = e.target.closest("select[data-obs]"); if (!el) return;
  setObs(el.dataset.n, el.dataset.a, el.value); renderCards();
});
document.addEventListener("click", e => {
  if (!["obsClear", "obsClear2"].includes(e.target.id)) return;
  e.preventDefault();
  if (!confirm("Clear every mark of what really happened?")) return;
  observed = {}; store("observed", "{}"); renderCards();
});

// Arrow keys move between the choices of a radio group or tab list (Conversation / Song / Script, tabs), as
// screen-reader users expect; Tab still reaches every button too.
document.addEventListener("keydown", e => {
  if (!["ArrowLeft", "ArrowRight", "ArrowUp", "ArrowDown", "Home", "End"].includes(e.key)) return;
  const me = e.target.closest && e.target.closest('[role="radio"], [role="tab"]'); if (!me) return;
  const box = me.closest('[role="radiogroup"], [role="tablist"]'); if (!box) return;
  const all = [...box.querySelectorAll('[role="radio"], [role="tab"]')].filter(b => !b.hidden && !b.disabled);
  const i = all.indexOf(me), n = all.length;
  const to = e.key === "Home" ? 0 : e.key === "End" ? n - 1 : (i + (e.key === "ArrowLeft" || e.key === "ArrowUp" ? -1 : 1) + n) % n;
  e.preventDefault(); all[to].focus(); all[to].click();
});
// A window opened from the More menu can't hand focus back to its button (the menu has closed by then), so
// keyboard users would land at the top of the page; send them back to More instead.
document.querySelectorAll("dialog").forEach(d => d.addEventListener("close", () => setTimeout(() => {
  if (document.activeElement === document.body && !document.querySelector("dialog[open]")) document.querySelector("#moreMenu summary").focus();
})));
