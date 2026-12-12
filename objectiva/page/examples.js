// Examples: the ready-made scenarios come from the engine (scenarios.py). Your own words are kept
// in My pieces; a full run downloaded under Advanced opens again through Open a file.
const FILE_KIND = "objectiva-scenarios", RUN_KIND = "objectiva-run";
let builtIn = [];

// A scenario from the engine or a file, with only the parts the page understands.
function clean(s) {
  if (!s || typeof s !== "object") return null;
  const lines = Array.isArray(s.lines) ? s.lines.map(String) : typeof s.lines === "string" ? s.lines.split("\n") : null;
  if (!lines) return null;
  const out = { name: String(s.name || "Untitled").slice(0, 80).trim() || "Untitled", lines: lines.slice(0, 200) };
  if (s.about) out.about = String(s.about).slice(0, 600);
  if (s.saved) out.saved = String(s.saved).slice(0, 40);
  if (s.rivals) out.rivals = String(s.rivals);
  if (s.observed && typeof s.observed === "object") {
    const o = {};
    for (const [n, cs] of Object.entries(s.observed)) if (cs && typeof cs === "object")
      for (const [a, e] of Object.entries(cs)) if (ENDS.includes(e)) (o[n] = o[n] || {})[a] = e;
    if (Object.keys(o).length) out.observed = o;
  }
  if (s.shared_not === true) out.shared_not = true;
  for (const k of ["gap", "t_end", "kappa", "rho", "omega", "kappa_r"]) if (Number.isFinite(Number(s[k])) && s[k] !== "" && s[k] !== null) out[k] = Number(s[k]);
  if (Array.isArray(s.params) && s.params.length === 5 && s.params.every(x => Number.isFinite(Number(x)))) out.params = s.params.map(Number);
  if (typeof s.force === "number" || typeof s.force === "string") out.force = { shape: "constant", lam: s.force };
  else if (s.force && SHAPES[s.force.shape]) out.force = s.force.shape === "steps"
    ? { shape: "steps", levels: (Array.isArray(s.force.levels) ? s.force.levels : []).filter(Array.isArray).slice(0, 50).map(r => [r[0], r[1]]) }
    : Object.fromEntries([["shape", s.force.shape], ...SHAPES[s.force.shape].fields.filter(([n]) => s.force[n] !== undefined).map(([n]) => [n, s.force[n]])]);
  if (out.force && out.force.shape === "steps" && !out.force.levels.length) delete out.force;
  return out;
}

// Everything on the page now, as a scenario.
function snapshot(name) {
  const f = readForce(), num = v => (v === "" || Number.isNaN(Number(v)) ? v : Number(v));
  const force = f.shape === "steps" ? { shape: "steps", levels: f.levels.map(r => r.map(num)) }
    : Object.fromEntries(Object.entries(f).map(([k, v]) => [k, k === "shape" ? v : num(v)]));
  return { name, saved: new Date().toISOString().slice(0, 10),
    lines: engineLines().filter(l => l.trim()), rivals: $("rivals").value.trim(), force,
    gap: num($("gap").value), t_end: num($("tend").value), params: [0, 1, 2, 3, 4].map(i => num($("p" + i).value)),
    kappa: num($("kappa").value), rho: num($("rho").value), omega: num($("omega").value), kappa_r: num($("kappaR").value), shared_not: $("sharedNot").checked,
    ...(obsCount() ? { observed: JSON.parse(JSON.stringify(observed)) } : {}) };
}

function apply(s) {
  stopTimer();
  setDefaults();
  original = null;
  if (s.kind && s.kind !== "lines" && s.text) {  // a piece brought in as a conversation, song or script
    $("lines").value = s.text;
    const g = s.song || {};
    $("songBy").value = g.speaker || ""; $("songYou").value = g.listener || ""; $("songRepeats").checked = !!g.repeats;
    setKind(s.kind);
  } else { $("lines").value = s.lines.join("\n"); setKind("lines"); }
  setCurrent(null);
  $("rivals").value = s.rivals || "";
  observed = s.observed ? JSON.parse(JSON.stringify(s.observed)) : {};
  store("observed", JSON.stringify(observed));
  setAuto(s.auto ? JSON.parse(JSON.stringify(s.auto)) : null);
  if (s.gap !== undefined) $("gap").value = s.gap;
  if (s.t_end !== undefined) $("tend").value = s.t_end;
  if (s.kappa !== undefined) $("kappa").value = s.kappa;
  if (s.rho !== undefined) $("rho").value = s.rho;
  $("omega").value = s.omega !== undefined ? s.omega : 0;
  $("kappaR").value = s.kappa_r !== undefined ? s.kappa_r : 0;
  $("sharedNot").checked = s.shared_not === true;
  if (s.params) s.params.forEach((v, i) => $("p" + i).value = v);
  if (s.force) {
    force = { ...s.force };
    if (force.shape === "steps") levels = force.levels.map(r => r.slice());
    if (force.shape === "pulse" && force.period === undefined) force.period = "";
  }
  renderForce();
  run();
}

function picked() {
  const i = Number(($("scenario").value || "").slice(2));
  return { s: builtIn[i] || null };
}

function renderScenarios(value) {
  $("scenario").innerHTML = builtIn.map((s, i) => `<option value="b:${i}">${esc(s.name)}</option>`).join("");
  if (value && [...$("scenario").options].some(o => o.value === value)) $("scenario").value = value;
  showAbout();
}

function showAbout() {
  const { s } = picked();
  store("scenario", $("scenario").value);
  $("scAbout").textContent = s ? s.about || "" : "";
  $("scLoad").disabled = !s;
}

function note(msg) { $("scNote").textContent = msg; }

// Scenarios kept as a piece each: those in a scenario file, and those older versions kept in this browser.
async function scenariosToPieces(list) {
  let added = 0;
  for (const sc of list) {
    let name = sc.name, k = 2;
    while (pieces.some(p => p.name.toLowerCase() === name.toLowerCase())) name = `${sc.name} (${k++})`;
    const settings = Object.fromEntries(["gap", "t_end", "params", "kappa", "rho", "omega", "kappa_r", "shared_not"].filter(x => sc[x] !== undefined).map(x => [x, sc[x]]));
    await piecesAsk("save", { piece: { name, kind: "lines", text: sc.lines.join("\n"), lines: sc.lines.filter(l => l.trim()),
      observed: sc.observed || {}, force: sc.force, rivals: sc.rivals || "", settings } });
    added++;
  }
  return added;
}
// A JSON file that is not a saved thread: a full run (opened as it was) or a scenario file (into My pieces).
async function openRunFile(data, fileName) {
  if (data && data.kind === RUN_KIND && data.scenario) {
    const sc = clean(data.scenario);
    if (!sc) return false;
    apply(sc); note(`Opened the run “${sc.name}” from ${fileName}.`);
    return true;
  }
  const list = data && data.kind === FILE_KIND && Array.isArray(data.scenarios) ? data.scenarios.map(clean).filter(Boolean) : null;
  if (!list) return false;
  const n = await scenariosToPieces(list);
  note(`Added ${plural(n, "scenario")} from ${fileName} to My pieces.`);
  return true;
}
async function moveOldScenarios() {
  let old = [];
  try { old = JSON.parse(recall("scenarios") || "[]").map(clean).filter(Boolean); } catch (e) { return; }
  if (!old.length) return;
  const kept = recall("scenarios");
  try { localStorage.removeItem("objectiva.scenarios"); } catch (e) { return; }  // first, so a second window cannot move them too
  try {
    const n = await scenariosToPieces(old);
    note(`Your ${plural(n, "saved example")} ${n === 1 ? "is" : "are"} now in My pieces.`);
  } catch (e) { store("scenarios", kept); }  // tried again next time
}

$("scenario").onchange = () => { showAbout(); note(""); };
$("scLoad").onclick = () => { const { s } = picked(); if (s) { apply(s); note(`Loaded “${s.name}”.`); } };
// A pop-up menu closes once one of its items is picked, or on a click anywhere else.
document.addEventListener("click", e => {
  document.querySelectorAll("details.menu[open]").forEach(m => {
    if (!m.contains(e.target) || e.target.closest(".pop button")) m.open = false;
  });
});
