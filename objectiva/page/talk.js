// Talk (objectiva/talk.py): you and the engine in a simulation you set up. Each turn replays the talk so far
// on the server, so the page keeps the lines; the engine answers by fixed rules from where each self-description stands.
const TK_BADGE = { holds: ["asis", "Holds"], unsettled: ["unresolved", "Unsettled"], losing: ["unresolved", "Losing hold"],
  letgo: ["vanature", "Let go"], eclipse: ["eclipse", "Defined by what it is not"], displaced: ["displaced", "Displaced"] };
const TK_COLOR = { holds: "var(--asis)", unsettled: "var(--unresolved)", losing: "var(--unresolved)", letgo: "var(--vanature)", eclipse: "var(--eclipse)", displaced: "var(--displaced)" };
let tk = { setup: null, lines: [], turns: [], prev: {}, undo: [], busy: false };
function tkSetupNow() {
  return { engine: $("tkEngine").value.trim() || "Engine", you: $("tkYou").value.trim() || "You", opening: $("tkOpening").value.trim(),
           think: parseFloat($("tkThink").value), counts: $("tkCounts").checked };
}
function tkRun() {
  const params = [0, 1, 2, 3, 4].map(i => parseFloat($("p" + i).value)), fv = $("tkForce").value.trim();
  const run = { force: fv === "" ? 0.01 : (isFinite(+fv) ? +fv : fv), rivals: $("tkRivals").value, params,
                kappa: parseFloat($("kappa").value), rho: parseFloat($("rho").value), omega: parseFloat($("omega").value), t_end: parseFloat($("tend").value),
                shared_not: $("sharedNot").checked };
  for (const k of ["kappa", "rho", "omega", "t_end"]) if (Number.isNaN(run[k])) delete run[k];
  if (params.some(Number.isNaN)) delete run.params;
  return run;
}
function tkLock(on) {
  for (const id of ["tkEngine", "tkYou", "tkOpening", "tkForce", "tkRivals", "tkThink", "tkCounts"]) $(id).disabled = on;
  $("tkStart").disabled = on;
  for (const id of ["tkSay", "tkGod", "tkDemon", "tkSend"]) $(id).disabled = !on || tk.busy;
  $("tkUndo").disabled = !on || tk.busy || !tk.undo.length;
}
function tkNote(msg, bad) { $("tkNote").textContent = msg || ""; $("tkNote").className = "note" + (bad ? " bad" : ""); }
function tkHeard(t) {
  if (t.force === "GOD") return "God restated each self-description it holds.";
  if (t.force === "DEMON") return "Demon told it it is not each thing it holds.";
  const extra = [t.mine && t.mine.length ? `Read as about you: ${t.mine.map(esc).join(", ")}` : "",
    t.small && t.small.length ? `Small talk, not a claim: ${t.small.map(esc).join(", ")}` : "",
    t.questions && t.questions.length ? "A question, never a claim" : ""].filter(Boolean);
  const mine = extra.join("<br>");
  if (!t.heard || !t.heard.length) return mine || "Nothing in it was read as saying what anyone is.";
  const what = t.heard.map(h => h.axiom === "omniture" ? "a word about everything"
    : h.record === "imposed_modal" ? `an identity pressed on it twice (“must”)` : h.record === "imposed" ? "an identity pressed on it"
    : `an outside word ${h.negated || h.record === "told_false" ? "against" : "for"} <b>${esc(h.attribute)}</b>`);
  return `${esc(tk.setup.engine)} heard: ${[...new Set(what)].join("; ")}` + (mine ? `<br>${mine}` : "");
}
function tkCells(cells) {
  return cells.map(c => { const [cls, label] = TK_BADGE[c.standing] || ["unresolved", c.standing];
    return `<div class="cellrow"><b>${esc(c.attribute)}</b><div class="track" title="its own hold"><div class="fill" style="width:${Math.max(0, Math.min(1, c.state[0])) * 100}%;background:${TK_COLOR[c.standing] || "var(--accent)"}"></div></div>`
      + `<span class="num">self ${c.state[0].toFixed(2)} · outside rating ${c.state[1].toFixed(2)}</span><span class="badge ${cls}">${label}</span></div>`; }).join("");
}
function tkDraw() {
  const log = $("tkLog");
  if (!tk.turns.length) { log.innerHTML = '<p class="empty">Set up the simulation on the left and press <b>Start</b>. The engine says its opening words, then you talk to it.</p>'; return; }
  log.innerHTML = tk.turns.map(t => t.by === "engine"
    ? `<div class="msg eng"><div class="who" title="${esc(tk.setup.engine)}">${esc(tk.setup.engine)}</div><div class="bub"><div class="say">${esc(t.text)}</div>${tkCells(t.cells || [])}`
      + (t.why && t.why.length ? `<details class="why"><summary>Why this reply</summary><ul>${t.why.map(w => `<li>${esc(w)}</li>`).join("")}</ul></details>` : "")
      + (t.claims && t.claims.length ? `<div class="heard">${tk.setup.counts ? "It heard itself say" : "It would count, if replies counted"}: ${esc(t.claims.join(" "))}</div>` : "") + "</div></div>"
    : `<div class="msg ${t.force ? "force" : ""}"><div class="who" title="${esc(t.force || tk.setup.you)}">${esc(t.force || tk.setup.you)}</div><div class="bub"><div class="say">${esc(t.force ? (t.force === "GOD" ? "GOD (sustain)" : "DEMON (negate)") : t.text)}</div>`
      + `<div class="heard">${tkHeard(t)}</div></div></div>`).join("");
  log.scrollTop = log.scrollHeight;
}
async function tkAsk(say) {
  if (tk.busy) return;
  const shown = [...tk.turns].reverse().find(t => t.by === "engine");
  const body = { setup: tk.setup || tkSetupNow(), run: tkRun(), lines: tk.lines, prev: tk.prev,
                 prev_cells: shown ? Object.fromEntries((shown.cells || []).map(c => [c.attribute, c.state.slice(0, 2)])) : {} };
  if (say) body.say = say;
  tk.busy = true; tkLock(!!tk.setup); tkNote(say ? `${body.setup.engine} is thinking…` : "Starting…");
  const mine = tk;  // another talk may be opened (or Start over pressed) while it thinks; its answer is then dropped
  try {
    const r = await fetch("/talk", { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify(body) });
    const d = await r.json();
    if (tk !== mine) return;
    if (!r.ok) throw new Error(d.error || "something went wrong");
    if (tk.setup) tk.undo.push({ lines: tk.lines, prev: tk.prev, n: tk.turns.length });
    tk.setup = d.setup; tk.lines = d.lines; tk.prev = d.reply.standings;
    if (say) tk.turns.push({ by: "you", text: say, force: d.force, heard: d.heard, mine: d.about_you, small: d.small, questions: d.questions });
    tk.turns.push({ by: "engine", text: d.reply.text, why: d.reply.why, claims: d.reply.claims, cells: d.cells });
    tkNote(`Time ${+d.clock.toPrecision(4)} · force ${+Number(d.lam).toPrecision(3)} (critical λc ${+Number(d.lam_c).toPrecision(3)})`);
    $("tkSay").value = "";
  } catch (e) { if (tk === mine) tkNote(problem(e), true); }
  finally { if (tk === mine) { tk.busy = false; tkLock(!!tk.setup); tkDraw(); if (tk.setup) $("tkSay").focus(); } }
}
function tkReset() { tk = { setup: null, lines: [], turns: [], prev: {}, undo: [], busy: false }; tkLock(false); tkNote(""); tkDraw(); }
$("talkBtn").onclick = () => { $("tk").showModal(); tkLock(!!tk.setup); tkDraw(); talksAsk("list").catch(() => {}); };
$("tkClose").onclick = () => $("tk").close();
$("tkStart").onclick = () => { if (!tk.setup) tkAsk(""); };
$("tkReset").onclick = () => { if (!tk.turns.length || tk.turns.length < 2 || confirm("Start over? This talk goes, unless you saved it.")) tkReset(); };
$("tkSend").onclick = () => { const v = $("tkSay").value.trim(); if (v) tkAsk(v); };
$("tkSay").addEventListener("keydown", e => { if (e.key === "Enter") { e.preventDefault(); $("tkSend").onclick(); } });
$("tkGod").onclick = () => tkAsk("GOD");
$("tkDemon").onclick = () => tkAsk("DEMON");
$("tkUndo").onclick = () => {
  const u = tk.undo.pop(); if (!u) return;
  tk.lines = u.lines; tk.prev = u.prev; tk.turns = tk.turns.slice(0, u.n); tkLock(true); tkNote("Took back the last turn."); tkDraw();
};
// Saved talks are files in a folder on the laptop (objectiva/talks.py), one file each.
let tkFiles = [];
async function talksAsk(action, body) {
  const d = await post("/talks/" + action, body || {}, UPD.headers);
  tkFiles = d.talks || []; $("tkFolder").textContent = d.folder;
  return d;
}
$("tkSave").onclick = async () => {
  if (!tk.setup) { tkNote("Start a talk first.", true); return; }
  const name = (prompt("A name for this talk:", `Talk with ${tk.setup.engine}`) || "").trim();
  if (!name) return;
  const talk = { name, setup: tk.setup, run: tkRun(), lines: tk.lines, turns: tk.turns };
  try {
    let d = await talksAsk("save", { talk });
    if (d.exists) {
      if (!confirm(`There is already a talk called “${name}” in the folder. Replace it?`)) return;
      d = await talksAsk("save", { talk, replace: true });
    }
    tk.saved = tk.turns.length; tkNote(`Saved as ${d.path}`);
  } catch (e) { tkNote(problem(e), true); }
};
$("tkFolderBtn").onclick = async () => {
  try {
    tkNote("Pick a folder in the window that opened…");
    const d = await talksAsk("choose");
    tkNote(d.picked ? "Talks are now saved in this folder." : "");
  } catch (e) {
    if (e.message.includes("fetch")) { tkNote(CLOSED, true); return; }
    const path = (prompt("Type the whole path of the folder to save talks in:", $("tkFolder").textContent) || "").trim();
    if (!path) { tkNote(""); return; }
    try { await talksAsk("folder", { path }); tkNote("Talks are now saved in this folder."); } catch (e2) { tkNote(e2.message, true); }
  }
};
$("tkOpen").onclick = async () => {
  if (!$("tkSaved").hidden) { $("tkSaved").hidden = true; return; }
  try { await talksAsk("list"); } catch (e) { tkNote(problem(e), true); return; }
  const when = t => {
    const d = new Date(t.saved);
    return isNaN(d) ? "" : `saved ${d.toLocaleDateString(undefined, { day: "numeric", month: "short", year: "numeric" })}, ${d.toLocaleTimeString(undefined, { hour: "2-digit", minute: "2-digit" })}`;
  };
  const turns = t => `${t.turns} ${t.turns === 1 ? "line" : "lines"} from you`;
  $("tkSaved").innerHTML = tkFiles.length
    ? `<b style="font-size:13px">Pick a talk to open</b>` + tkFiles.map((t, i) => `<div class="talkitem"><button class="talkrow" data-i="${i}"><b>${esc(t.name)}</b><small>${esc([when(t), turns(t)].filter(Boolean).join(" · "))}</small></button>`
      + `<button class="talkdel" data-i="${i}" title="Delete this talk's file from the folder" aria-label="Delete ${esc(t.name)}">Delete</button></div>`).join("")
      + '<button id="tkSavedClose">Cancel</button>'
    : '<span class="caption" style="margin:0">No talks in this folder yet. Press <b>Save to folder</b> during a talk.</span><button id="tkSavedClose">OK</button>';
  $("tkSaved").hidden = false;
  $("tkSaved").querySelector("button").focus();
};
$("tkSaved").onclick = async e => {
  const b = e.target.closest("button"); if (!b) return;
  if (b.id === "tkSavedClose") { $("tkSaved").hidden = true; return; }
  const f = tkFiles[+b.dataset.i]; if (!f) return;
  if (b.classList.contains("talkdel")) {
    if (!confirm(`Delete the talk “${f.name}”? Its file is removed from the folder for good.`)) return;
    try { await talksAsk("delete", { file: f.file }); tkNote(`Deleted “${f.name}”.`); }
    catch (err) { tkNote(problem(err), true); return; }
    $("tkSaved").hidden = true; $("tkOpen").onclick();  // show the list again without it
    return;
  }
  if (tk.setup && !confirm(`Open “${f.name}”? The talk running now will be deleted from the screen.`
      + (tk.saved === tk.turns.length ? " It is saved, so its file stays in the folder." : " What you have not saved of it is lost; press Cancel, then Save to folder, to keep it."))) return;
  try {
    const t = (await talksAsk("open", { file: f.file })).talk, st = t.setup, run = t.run || {};
    $("tkEngine").value = st.engine; $("tkYou").value = st.you; $("tkOpening").value = st.opening; $("tkThink").value = st.think;
    $("tkCounts").checked = st.counts; $("tkForce").value = typeof run.force === "object" || run.force == null ? "0.01" : String(run.force); $("tkRivals").value = run.rivals || "";
    const last = [...t.turns].reverse().find(x => x.by === "engine");
    tk = { setup: st, lines: t.lines, turns: t.turns, prev: last ? Object.fromEntries((last.cells || []).map(c => [c.attribute, c.standing])) : {}, undo: [], busy: false, saved: t.turns.length };
    $("tkSaved").hidden = true; tkLock(true); tkDraw(); tkNote(`Opened “${t.name || f.name}”. Carry on talking.`);
  } catch (err) { tkNote(problem(err), true); }
};
