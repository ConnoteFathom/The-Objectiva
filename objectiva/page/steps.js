// Steps 2 and 3: one row per self-description at the end, in plain words, with buttons to mark what really happened.
const PLAIN = { asis: "Holds", vanature: "Let go", eclipse: "Defined by what it is not", unresolved: "Undecided",
  displaced: "Pushed out by a rival", none: "Not held" };
const MARKS = ["asis", "vanature", "eclipse"];
function times(k) { return k === 1 ? "" : k === 2 ? " twice" : ` ${k} times`; }

// Who said what about each speaker's attribute, from the lines the engine read.
function whoSaid(res = result) {
  const out = {}, get = (n, a) => out[n + "\u0000" + a] = out[n + "\u0000" + a] || { own: { t: 0, f: 0, imp: 0, role: 0 }, words: null, first: null, others: {}, god: 0, demon: 0, gone: 0 };
  for (const st of res.steps) {
    if (st.force) {
      for (const [n, as] of Object.entries(st.touched)) for (const a of as) get(n, a)[st.force === "GOD" ? "god" : "demon"]++;
      continue;
    }
    for (const g of st.let_go || []) get(g.speaker, g.attribute).gone++;
    for (const [n, rs] of Object.entries(st.heard)) for (const r of rs) {
      const as = r.attribute ? [r.attribute] : (st.cells[n] || []).map(c => c.attribute);
      for (const a of as) {
        const w = get(n, a), t = r.record === "told_true", f = r.record === "told_false" || r.record === "left_behind";
        if (a === "self" && !w.words && st.text) w.words = st.text.replace(/[.!]+$/, "");  // the words that made "the self" one
        if (st.speaker === n && r.pattern === "subjected") { w.own.role++; continue; }  // "God Object, Man Subject"
        if (st.speaker === n) { if (t) w.own.t++; if (f) w.own.f++; if (r.record.startsWith("imposed")) w.own.imp++; if (!w.first && (t || f)) w.first = t ? "t" : "f"; continue; }
        const o = w.others[st.speaker] = w.others[st.speaker] || { t: 0, f: 0, imp: 0, lb: 0 };
        if (t) o.t++; else if (r.record === "left_behind") o.lb++; else if (f) o.f++; else if (r.record.startsWith("imposed")) o.imp++;
      }
    }
  }
  return out;
}

function saidLine(n, w) {
  if (!w) return "";
  const bits = [];
  if (w.own.role) bits.push(`${n} named it a Subject under an Object, so nothing of ${n}'s own claims it`);
  if (w.own.t) bits.push(`${n} said it${times(w.own.t)}`);
  if (w.own.f) bits.push(`${n} said${times(w.own.f)} they are not this (or no longer)`);
  let pushed = !!w.own.imp;  // "We will be what it is", "I must be what you are": an outside word they put on themselves
  if (w.own.imp) bits.push(`${n} said they will be what something else is${times(w.own.imp)}`);
  for (const [sp, o] of Object.entries(w.others)) {
    if (o.t) bits.push(`${sp} agreed${times(o.t)}`);
    if (o.f) { bits.push(`${sp} said${times(o.f)} that ${n} is not`); pushed = true; }
    if (o.lb) bits.push(`${sp} said${times(o.lb)} that they both are no longer this`);
    if (o.imp) { bits.push(`${sp} told ${n} to be it${times(o.imp)}`); pushed = true; }
  }
  if (w.god) bits.push(`God restated it${times(w.god)}`);
  if (w.demon) { bits.push(`the Demon denied it${times(w.demon)}`); pushed = true; }
  if (w.gone) { bits.push(`two people agreed on the “not”, so ${n} let go of it${times(w.gone)}`); pushed = true; }
  if (!pushed) bits.push("nobody pushed against it");
  const text = bits.join("; ");
  // names keep their own spelling; only "the Demon" and "nobody" need a capital
  return (/^(the|nobody)\b/.test(text) ? text.charAt(0).toUpperCase() + text.slice(1) : text) + ".";
}

function predTitle(n, a, w) {
  if (a === "self") return `${esc(n)}’s self` + (w && w.words ? `: “${esc(w.words)}”` : "");
  if (w && w.own.role && !w.own.t) return `${esc(n)} as “${esc(a)}”, the Subject`;
  const not = w && w.first === "f" && !w.own.t;
  return `${esc(n)} is ${not ? "not " : ""}“${esc(a)}”`;
}

function marksHtml(n, a, end) {
  const o = obsOf(n, a);
  const btn = (v, label) => `<button data-mark="${v}" aria-pressed="${!!v && o === v}">${label}</button>`;
  let verdict = "";
  if (o) verdict = o === end ? '<span class="ok">✓ agrees</span>' : '<span class="miss">✗ differs</span>';
  const other = o && !MARKS.includes(o) ? ` <span>(marked ${esc(PLAIN[o] || o).toLowerCase()} under Advanced)</span>` : "";
  return `<div class="marks" role="group" aria-label="What really happened to ${esc(n)}: ${esc(a)}" data-n="${esc(n)}" data-a="${esc(a)}">What really happened?
    ${MARKS.map(e => btn(e, PLAIN[e])).join("")}${btn("", "Not sure")} ${verdict}${other}</div>`;
}

function renderSimple() {
  if (!result) return;
  const said = whoSaid(), rows = [];
  for (const [n, cs] of Object.entries(result.final)) for (const c of cs) {
    const w = said[n + "\u0000" + c.attribute];
    rows.push(`<div class="pred"><div><div class="who">${predTitle(n, c.attribute, w)}</div><div class="said">${esc(saidLine(n, w))}</div></div>
      <span class="badge ${c.end}" title="${c.end}">${PLAIN[c.end] || c.end}</span>${marksHtml(n, c.attribute, c.end)}${autoHtml(n, c.attribute, c.end)}</div>`);
  }
  // marks on self-descriptions these words never make still count, as misses
  for (const [n, cs] of Object.entries(observed)) for (const a of Object.keys(cs))
    if (!(result.final[n] || []).some(c => c.attribute === a))
      rows.push(`<div class="pred gone"><div><div class="who">${esc(n)} is “${esc(a)}”</div><div class="said">Marked earlier, but these words do not make it. Press Not sure to drop the mark.</div></div>
        <span class="badge" style="background:var(--faint)">Not held</span>${marksHtml(n, a, "none")}</div>`);
  $("preds").innerHTML = rows.length ? rows.join("")
    : '<p class="empty">No self-descriptions found. Lines like <code>Ana: I am kind.</code> make one.</p>';

  const sc = scoreObserved(result.final);
  const total = Object.values(result.final).reduce((k, cs) => k + cs.length, 0);
  const kap = k => k === null ? "n/a" : k.toFixed(2);
  let html = '<p class="empty">Mark what really happened for at least one self-description above.</p>';
  if (sc) {
    const left = Object.entries(result.final).reduce((k, [n, cs]) => k + cs.filter(c => !obsOf(n, c.attribute)).length, 0);
    html = `<div class="line"><span class="big">${sc.matched} of ${sc.n}</span>
      <span>of the ones you marked agree with the engine${left ? `. ${left} of ${total} still to mark` : ""}.</span></div>
    <div class="more">${Math.round(sc.rate * 100)}% agreement · Cohen's kappa ${kap(sc.kappa)} (agreement beyond chance: 0 is chance, 1 is perfect)
      · <a href="#" id="obsClear2">Clear my marks</a></div>`;
  }
  // the second coder, scored on its own: against the engine, and against you
  const am = autoScores(result.final);
  if (am.engine) {
    const who = "the marker";
    html += `<div class="line second"><span class="big">${am.engine.matched} of ${am.engine.n}</span>
      <span>of ${who}'s marks agree with the engine.</span></div>
      <div class="more">${Math.round(am.engine.rate * 100)}% · kappa ${kap(am.engine.kappa)}`
      + (am.you ? ` · You and ${who} agree on <b>${am.you.matched} of ${am.you.n}</b> (kappa ${kap(am.you.kappa)}), which shows how far to trust its marks` : "")
      + `. Kept apart from your marks and from the blind test · <a href="#" id="autoClear">Clear its marks</a></div>`;
  }
  $("score").innerHTML = html;
  markNoteNow();
}
// The second coder (objectiva/marker.py), on this computer only. Its marks are kept apart from yours
// ("observed") and from blind tests, with the lines it marked so a change of words shows.
// The page always starts without them (base mode): they show only after Mark for me, and Undo takes a run back.
let auto = null, markUndo = null;
function setAuto(a) { auto = a && a.marks ? a : null; if (!auto) markUndo = null; }
function autoOf(n, a) { return auto ? (auto.marks[n] || {})[a] || "" : ""; }
function nowLines() { return engineLines().filter(l => l.trim()); }
function autoStale() { return !!(auto && auto.lines && JSON.stringify(auto.lines) !== JSON.stringify(nowLines())); }
function autoHtml(n, a, end) {
  if (!auto) return "";
  const who = "Marker", m = autoOf(n, a);
  if (!m) return `<div class="auto">${who}: left unmarked, since the words do not show how it ended.</div>`;
  const o = obsOf(n, a), why = (auto.reasons[n] || {})[a] || "";
  const vs = (m === end ? "agrees with the engine" : "differs from the engine") + (o ? (o === m ? ", agrees with you" : ", differs from you") : "");
  return `<div class="auto">${who} marks <b>${PLAIN[m] || m}</b>. ${esc(why)} <span>(${vs})</span></div>`;
}
function autoScores(final) {
  if (!auto) return {};
  const pred = {}, toEngine = [], toYou = [];
  for (const [n, cs] of Object.entries(final)) for (const c of cs) pred[n + "\u0000" + c.attribute] = c.end;
  for (const [n, cs] of Object.entries(auto.marks)) for (const [a, m] of Object.entries(cs)) {
    toEngine.push([m, pred[n + "\u0000" + a] || "none"]);
    if (obsOf(n, a)) toYou.push([obsOf(n, a), m]);
  }
  return { engine: agreeOf(toEngine), you: agreeOf(toYou) };
}
function markNoteNow() {
  if (!auto) { $("markNote").textContent = ""; return; }
  const n = Object.values(auto.marks).reduce((k, c) => k + Object.keys(c).length, 0);
  $("markNote").innerHTML = (autoStale() ? "The words changed since they were marked. Press Mark for me again."
    : `The marker made ${n} mark${n === 1 ? "" : "s"}.`) + (markUndo ? ' <a href="#" id="markUndo">Undo</a>' : "");
}
// Undo: the marks from before this run come back (none, at the start), on the screen and in the saved piece.
$("markNote").addEventListener("click", async e => {
  if (e.target.id !== "markUndo") return;
  e.preventDefault();
  const u = markUndo; if (!u) return;
  if (u.piece) {
    try { await piecesAsk("auto", { name: u.piece, auto: u.stored }); }
    catch (err) { $("markNote").textContent = err.message; return; }
  }
  setAuto(u.auto); markUndo = null;
  renderSimple(); markNoteNow();
  if (!auto) $("markNote").textContent = "The marker's run was taken back.";
});
async function markerAsk(action, body) {
  const d = await post("/marker/" + action, body || {}, UPD.headers);
  return d;
}
// What to send for one piece: the words as they are, how they were read, and the settings, never an answer.
function markBody(lines, settings, text) {
  const run = { ...settings, lines };
  delete run.observed;
  return { run, text };
}
async function markForMe() {
  if (!(await freshResult())) return;
  let base;
  try { base = requestBody(); } catch (e) { $("error").textContent = e.message; return; }
  const b = $("markBtn");
  b.disabled = true; $("markNote").textContent = "Marking…";
  try {
    const d = await markerAsk("mark", markBody(base.lines, base, $("lines").value));
    const p = currentPiece && pieces.find(x => x.name === currentPiece);
    const before = { auto, piece: p ? p.name : null, stored: p && p.auto ? JSON.parse(JSON.stringify(p.auto)) : null };
    setAuto({ ...d, at: new Date().toISOString(), lines: nowLines() });
    markUndo = before;
    if (currentPiece) piecesAsk("auto", { name: currentPiece, auto }).catch(() => {});  // kept with the piece at once
    renderSimple();
  } catch (e) {
    $("markNote").textContent = problem(e);
  } finally { b.disabled = false; }
}
$("markBtn").onclick = markForMe;
$("markerSet").onclick = e => { e.preventDefault(); $("mk").showModal(); };
$("mkClose").onclick = () => $("mk").close();
$("score").addEventListener("click", e => {
  if (e.target.id !== "autoClear") return;
  e.preventDefault(); setAuto(null);
  if (currentPiece) piecesAsk("auto", { name: currentPiece, auto: null }).catch(() => {});
  renderSimple();
});
$("preds").addEventListener("click", e => {
  const b = e.target.closest("button[data-mark]"); if (!b) return;
  const m = b.closest(".marks");
  setObs(m.dataset.n, m.dataset.a, b.dataset.mark); renderCards();
});

function renderSteps() {
  const items = result.steps.map((s, i) => {
    let head, body;
    if (s.force) {
      head = `<span class="who">${s.force}</span> acts on everyone`;
      body = Object.entries(s.touched).map(([n, a]) => `${esc(n)}: ${a.length ? esc(a.join(", ")) : "nothing to act on"}`).join(" · ");
    } else {
      head = `<span class="who">${esc(s.speaker)}</span>${s.to ? " to " + esc(s.to) : ""}: ${esc(s.text)}`;
      body = Object.entries(s.heard).map(([n, rs]) =>
        `${esc(n)} hears ` + rs.map(r => `${esc(r.attribute || "everything")} (${r.axiom}${r.fold ? ", fold " + r.fold : ""})`).join(", ")).join(" · ");
      for (const g of s.let_go || []) body += ` · <b>${esc(g.speaker)} lets go of ${esc(g.attribute)}</b> (two people agreed on a “not”)`;
    }
    const lam = result.lam === null ? ` <span class="lam">· t = ${+s.time.toPrecision(4)}, force ${f(s.lam)}</span>` : "";
    const fr = frame !== null ? result.frames[frame] : null;
    const cls = fr ? (fr.step === i && !fr.tail ? "on" : i > fr.step ? "later" : "") : chosen === i ? "on" : "";
    return `<li data-i="${i}" class="${cls}"><div>${i + 1}. ${head}${lam}</div><div class="heard">${body}</div></li>`;
  });
  const endOn = frame !== null ? !!result.frames[frame].tail : chosen === null;
  items.push(`<li data-i="end" class="${endOn ? "on" : ""}"><div><span class="who">End</span>: everything runs on for t = ${result.t_end}</div></li>`);
  $("steps").innerHTML = items.join("");
  const links = Object.entries(result.links);
  const p = result.params;
  const fl = result.lam !== null ? `λ = ${result.lam}` : `force ${esc(result.force.label)} (from ${f(result.force.lo)} to ${f(result.force.hi)})`;
  $("meta").innerHTML = `${fl}, critical λ<sub>c</sub> = ${f(result.lam_c)} · α=${p.alpha} β=${p.beta} γ=${p.gamma} δ=${p.delta} η=${p.eta}`
    + (result.rho ? `<br>Rehearsal ρ = ${result.rho}` : "")
    + (result.omega ? `<br>“We” coupling ω = ${result.omega}` : "")
    + (result.kappa_r ? `<br>Shared hold κᵣ = ${result.kappa_r}` : "")
    + (result.shared_not ? "<br>Shared “not” lets go: on" : "")
    + (result.rivals.length ? "<br>Rivals (κ = " + result.kappa + "): " + result.rivals.map(g => g.map(esc).join(" & ")).join("; ") : "")
    + (links.length ? "<br>Linked by “we”: " + links.map(([a, ps]) => `${esc(a)} (${ps.map(x => x.map(esc).join(" & ")).join(", ")})`).join("; ") : "");
}

// Step 1: what the words in the box are. Ready lines go to the engine as they are; a conversation, song or script
// is first read by the importer (objectiva/ingest.py, works.py), which keeps what someone says they are or are not.
const KINDS = {
  lines: { hint: "<code>Ana: I am kind.</code> Ana says it to everyone · <code>Ben&gt;Ana: You are not kind.</code> Ben says it to Ana",
    ph: "Ana: I am kind.\nBen>Ana: You are not kind." },
  chat: { hint: "One turn per line, as <code>Name: what they said</code>. Only what someone says they are or are not is kept, and “I used to be …” becomes “I am no longer …”.",
    ph: "Sam: Honestly I think I'm a decent writer.\nRiley: No offense, but you're not a good writer.\nSam: Ok... I used to be good." },
  song: { hint: "One voice. Verses are separated by a blank line, and “you” is the listener.",
    ph: "[Verse 1]\nI used to be afraid\nYou are the light\n\n[Chorus]\nI am free" },
  script: { hint: "Each speech starts with its speaker: <code>HAMLET: …</code>, <code>HAMLET. …</code> or a name in capitals on its own line. Stage directions are left out.",
    ph: "BEN\n(to Ana)\nYou're not kind.\n\nANA\nI'm kind. I used to be afraid of you." },
};
const KIND_WORDS = { chat: "a conversation", song: "a song or poem", script: "a script" };
let kind = "chat", read = null, opened = null, original = null, guessed = false;

function guessKind(text) {
  const ls = text.split("\n").map(l => l.trim()).filter(Boolean);
  if (!ls.length) return kind;
  const named = ls.filter(l => /^[^:>\n]{1,40}(>[^:\n]{1,40})?:\s/.test(l) || /^(GOD|DEMON)$/.test(l));
  const cues = ls.filter(l => /^[A-Z][A-Z .'\-]{1,30}$/.test(l) || /^[A-Z][A-Z'\-]{1,20}\.\s/.test(l) || /^(INT|EXT)\./.test(l));
  if (cues.length >= 2 && named.length < ls.length * 0.6) return "script";
  if (named.length < ls.length * 0.6) return "song";
  const plain = named.every(l => {
    if (/^(GOD|DEMON)$/.test(l)) return true;
    const t = l.replace(/^[^:]*:\s*/, "");
    return t.split(/\s+/).length <= 8 && !/[’']|\bused to\b|\bstopped\b|\bquit\b/i.test(t) && (t.match(/[.!?]+/g) || []).length <= 1;
  });
  return plain ? "lines" : "chat";
}

function setKind(k, byGuess) {
  kind = k; guessed = !!byGuess;
  document.querySelectorAll(".kinds [data-kind]").forEach(b => b.setAttribute("aria-checked", String(b.dataset.kind === k)));
  $("songRow").hidden = k !== "song";
  $("kindHint").innerHTML = KINDS[k].hint;
  $("lines").placeholder = KINDS[k].ph;
  renderReadNote();
}
document.querySelector(".kinds").onclick = e => { const b = e.target.closest("[data-kind]"); if (b) setKind(b.dataset.kind); };

function readKey() {
  return JSON.stringify([kind, $("lines").value, kind === "song" ? [$("songBy").value.trim(), $("songYou").value.trim(), $("songRepeats").checked] : 0]);
}

// The lines the engine runs on now: the box itself, or what was read from it (empty until it is read again).
function engineLines() {
  if (kind === "lines") return $("lines").value.split("\n");
  return read && read.key === readKey() ? read.lines.map(l => l.line) : [];
}

// Read the box with the importer when it is not ready lines. Returns false when it could not be read.
async function ensureRead() {
  if (kind === "lines") return true;
  const key = readKey();
  if (read && read.key === key) return true;
  if (!$("lines").value.trim()) { $("error").textContent = "Put some words in the box first."; return false; }
  try {
    const ask = { text: $("lines").value, kind, speaker: $("songBy").value.trim(), listener: $("songYou").value.trim(), repeats: $("songRepeats").checked };
    const d = await post("/ingest", ask);
    read = { key, ...d };
    renderReadNote();
    return true;
  } catch (e) {
    read = null; renderReadNote();
    $("error").textContent = problem(e);
    return false;
  }
}

function plural(n, one, many) { return `${n} ${n === 1 ? one : many || one + "s"}`; }

// Under the box: what the importer made of the words, what it left out, and a way back to the original.
function renderReadNote() {
  let html = "";
  if (opened && opened.text === $("lines").value) html += `<div>${esc(opened.note)}</div>`;
  if (original && kind === "lines")
    html += `<div class="row"><span>These lines were read from ${KIND_WORDS[original.kind]}.</span><button id="backOrig">Back to the original words</button></div>`;
  if (kind !== "lines") {
    const fresh = read && read.key === readKey();
    if (!fresh) html += `<div style="color:var(--muted)">Read as ${KIND_WORDS[kind]}${guessed ? " (a guess: pick another kind above if it is wrong)" : ""}. Press Predict to read it.</div>`;
    else {
      const d = read, n = d.lines.length, left = d.left_out || [];
      const what = d.stanzas !== undefined ? plural(d.stanzas, "verse") : `${plural(d.turns, "turn")} by ${plural(d.speakers.length, "person", "people")}`;
      const we = d.lines.filter(l => /^[^:]*>[^:]*:\s*We\b/.test(l.line)).length;  // a "we" line makes a row for each of the two
      html += `<div>Read as ${KIND_WORDS[kind]}${guessed ? " (a guess)" : ""}: ${what}, ${plural(n, "statement")} about who someone is`
        + (we ? ` (${we} with “we”, which ${we === 1 ? "shows" : "show"} once for each person)` : "") + "."
        + (d.repeats_skipped ? ` ${plural(d.repeats_skipped, "repeated line")} read only the first time.` : "") + "</div>";
      if (d.problems && d.problems.length) html += `<div style="color:var(--muted)">Left out: ${esc(d.problems.join("; "))}.</div>`;
      if (n) html += `<details><summary>What the engine read</summary><table>${d.lines.map(l =>
          `<tr><td class="l">${esc(l.line)}</td><td class="s">from “${esc(l.source)}”</td></tr>`).join("")}</table>
        <div class="row"><button id="editRead">Edit these lines by hand</button></div></details>`;
      if (left.length) html += `<details${n ? "" : " open"}><summary>${plural(left.length, "line")} about I, you or we gave nothing</summary><table>${left.map((l, k) =>
          `<tr><td class="s" style="color:var(--ink)">${esc(l.speaker)}: “${esc(l.source)}”</td><td style="width:1%"><button data-left="${k}">Add</button></td></tr>`).join("")}</table></details>`;
    }
  }
  $("readNote").innerHTML = html;
}

// Turn what was read into ready lines in the box, keeping the original words to go back to.
function toReadyLines(extra) {
  const lines = read.lines.map(l => l.line).concat(extra ? [extra] : []);
  original = { kind, text: $("lines").value, by: $("songBy").value, you: $("songYou").value, repeats: $("songRepeats").checked };
  $("lines").value = lines.join("\n");
  setKind("lines");
}
$("readNote").addEventListener("click", e => {
  const t = e.target;
  if (t.id === "editRead") { toReadyLines(); $("lines").focus(); }
  else if (t.id === "backOrig" && original) {
    $("lines").value = original.text; $("songBy").value = original.by; $("songYou").value = original.you; $("songRepeats").checked = original.repeats;
    const k = original.kind; original = null; setKind(k); run();
  } else if (t.dataset.left !== undefined && read) {
    const l = read.left_out[+t.dataset.left], add = `${l.speaker}: ${l.source}`;
    toReadyLines(add);
    const box = $("lines"); box.focus(); box.setSelectionRange(box.value.length - l.source.length, box.value.length);
    note("Added at the end. Rewrite it as “I am …” or “You are …”, then press Predict.");
  }
});

// New words: the marks and the piece were about the old ones, so they go (a saved piece keeps its own).
function freshWords() {
  if (obsCount()) { observed = {}; store("observed", "{}"); }
  setAuto(null);
  setCurrent(null);
}
$("lines").addEventListener("paste", e => setTimeout(() => {
  const pasted = (e.clipboardData && e.clipboardData.getData("text")) || "";
  if (pasted && pasted.trim() === $("lines").value.trim()) freshWords();
  const k = guessKind($("lines").value);
  if (k !== kind) setKind(k, true); else renderReadNote();
}, 0));
// Typing or deleting over all the words (select all first) also starts a new piece.
$("lines").addEventListener("beforeinput", () => {
  const box = $("lines");
  if (box.value.trim() && box.selectionStart === 0 && box.selectionEnd === box.value.length) freshWords();
});
$("lines").addEventListener("input", () => {
  if (!$("lines").value.trim()) freshWords();  // emptied: whatever comes next is a new piece
  if (opened || kind !== "lines") renderReadNote();
});
for (const id of ["songBy", "songYou", "songRepeats"]) $(id).addEventListener("change", renderReadNote);

// A saved thread, not a song that starts with "[Verse 1]".
function looksJson(name, text) {
  if (/\.json$/i.test(name)) return true;
  if (!/^\s*[\[{]/.test(text)) return false;
  try { JSON.parse(text); return true; } catch (e) { return false; }
}
// Open a file: a text file goes in the box as it is; a saved thread comes in as a conversation.
$("openBtn").onclick = () => $("openIn").click();
$("openIn").onchange = async () => {
  const f = $("openIn").files[0]; $("openIn").value = "";
  if (!f) return;
  const text = await f.text();
  $("error").textContent = ""; original = null;
  freshWords();
  if (looksJson(f.name, text)) {
    try {
      let data = null;
      try { data = JSON.parse(text); } catch (e) {}
      if (await openRunFile(data, f.name)) return;
      const d = await post("/ingest", { saved: text, name: f.name, as_text: true });
      $("lines").value = d.text;
      opened = { text: d.text, name: d.title, note: `Opened “${d.title}” (${plural(d.turns, "comment")}).`
        + (d.skipped ? ` ${plural(d.skipped, "deleted or bot comment")} left out.` : "")
        + (d.not_loaded ? ` ${d.not_loaded} more ${d.not_loaded === 1 ? "was" : "were"} hidden behind “load more” on the site and not read.` : "") };
      setKind("chat");
    } catch (e) { $("error").textContent = problem(e); return; }
  } else {
    $("lines").value = text;
    opened = { text, name: f.name.replace(/\.[^.]*$/, ""), note: `Opened ${f.name}.` };
    setKind(guessKind(text), true);
  }
  run();
};

function requestBody() {
  const params = [0, 1, 2, 3, 4].map(i => parseFloat($("p" + i).value));
  const body = { lines: engineLines(), force: forceBody(), gap: parseFloat($("gap").value),
                 t_end: parseFloat($("tend").value), params, rivals: $("rivals").value,
                 kappa: parseFloat($("kappa").value), rho: parseFloat($("rho").value), omega: parseFloat($("omega").value),
                 kappa_r: parseFloat($("kappaR").value), shared_not: $("sharedNot").checked };
  if (obsCount()) body.observed = JSON.parse(JSON.stringify(observed));
  if ([body.gap, body.t_end, body.kappa, body.rho, body.omega, body.kappa_r, ...params].some(Number.isNaN)) throw new Error("Every setting needs a number.");
  return body;
}

// Ask the engine for the whole run. Returns true when there is a fresh result to show.
async function fetchRun() {
  $("error").textContent = "";
  store("rivals", $("rivals").value);
  if (!(await ensureRead())) return false;
  let body;
  try { body = requestBody(); } catch (e) { $("error").textContent = e.message; return false; }
  $("run").disabled = true; $("run").textContent = "Running…";
  try {
    const out = await post("/run", body);
    result = out; chosen = null; frame = null; lastSig = JSON.stringify(body);
    $("scrub").max = Math.max(result.frames.length - 1, 0); $("scrub").disabled = !result.frames.length;
    return true;
  } catch (e) {
    $("error").textContent = problem(e);
    return false;
  } finally {
    $("run").disabled = false; $("run").textContent = "Predict";
  }
}

function render() { renderSteps(); renderCards(); drawChart(); renderPlayer(); }

async function run() {
  stopTimer();
  if (await fetchRun()) { dropGoneMarks(); render(); }
}
// Predict again: a mark on a self-description the words no longer make (its line was taken out) goes,
// so the score is only ever about what is predicted now.
function dropGoneMarks() {
  let gone = 0;
  for (const [n, cs] of Object.entries(observed)) for (const a of Object.keys(cs))
    if (!(result.final[n] || []).some(c => c.attribute === a)) { setObs(n, a, ""); gone++; }
  if (gone) note(`Removed ${gone === 1 ? "the mark" : `${gone} marks`} on ${gone === 1 ? "a self-description" : "self-descriptions"} these words no longer make.`
    + (currentPiece ? ` Press Save changes to keep that in “${currentPiece}”.` : ""));
}

function fmtT(t) { return +Number(t).toPrecision(t < 10 ? 3 : 4); }

function renderPlayer() {
  const playing = timer !== null;
  for (const b of [$("play"), $("play2")]) b.textContent = playing ? "❚❚ Pause" : "▶ Play";
  if (!result) return;
  if (frame === null) {
    $("scrub").value = $("scrub").max;
    $("now").textContent = chosen !== null ? `Showing right after line ${chosen + 1}. Press Play to watch from the start.`
      : `Showing the end, t = ${fmtT(result.frames.length ? result.frames[result.frames.length - 1].t : 0)}. Press Play to watch from the start.`;
    return;
  }
  const fr = result.frames[frame], total = result.steps.length;
  $("scrub").value = frame;
  $("now").textContent = `t = ${fmtT(fr.t)} · ` + (fr.tail ? `after the last line, settling` : `line ${fr.step + 1} of ${total}`)
    + (playing ? "" : " · paused");
}

function stopTimer() { if (timer !== null) { clearInterval(timer); timer = null; } }

function tick() {
  if (frame >= result.frames.length - 1) { stopTimer(); frame = null; chosen = null; render(); return; }
  frame++; render();
}

function startTimer() {
  stopTimer();
  timer = setInterval(tick, 1000 / Number($("speed").value));
}

async function playPause() {
  if (timer !== null) { stopTimer(); renderPlayer(); return; }
  let sig = null;
  try { sig = JSON.stringify(requestBody()); } catch (e) {}
  if (!result || sig !== lastSig) { if (!(await fetchRun())) return; }
  if (!result.frames.length) { render(); return; }
  if (frame === null) { frame = 0; chosen = null; }
  startTimer(); render();
}

function end() { stopTimer(); frame = null; chosen = null; if (result) render(); }

$("run").onclick = run;
$("reset").onclick = setDefaults;
$("lines").addEventListener("keydown", e => { if (e.key === "Enter" && (e.ctrlKey || e.metaKey)) run(); });
$("steps").onclick = e => {
  const li = e.target.closest("li"); if (!li || !result) return;
  stopTimer(); frame = null;
  chosen = li.dataset.i === "end" ? null : Number(li.dataset.i);
  render();
};
$("play").onclick = playPause;
$("play2").onclick = playPause;
$("end").onclick = end;
$("speed").onchange = () => { if (timer !== null) startTimer(); };
$("scrub").oninput = () => { if (!result) return; stopTimer(); frame = Number($("scrub").value); chosen = null; render(); };
document.addEventListener("keydown", e => {
  if (e.key !== " " || $("help").open || $("bt").open || $("pcs").open || $("advanced").hidden || e.target.closest("textarea, input, select, button")) return;
  e.preventDefault(); playPause();
});

// The tabs over the inputs and over the results: each button shows the pane with the same name.
function showPane(group, name) {
  const nav = document.querySelector(`.seg[data-group="${group}"]`), panel = nav.closest(".panel");
  nav.querySelectorAll("[data-show]").forEach(b => b.setAttribute("aria-selected", String(b.dataset.show === name)));
  panel.querySelectorAll("[data-pane]").forEach(p => p.hidden = p.dataset.pane !== name);
  store("pane." + group, name);
}
document.querySelectorAll(".seg").forEach(nav => nav.addEventListener("click", e => {
  const b = e.target.closest("[data-show]"); if (b) showPane(nav.dataset.group, b.dataset.show);
}));
