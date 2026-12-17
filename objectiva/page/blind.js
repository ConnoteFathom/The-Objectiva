// Blind test (pieces.py "blind"): pick pieces from a setlist, in order or shuffled; each is a test of its own.
// The self-descriptions are shown without the engine's answers or any earlier marks; Reveal shows them and keeps the test.
// Only a piece's first blind test counts in the blind score, since a retake has seen the answers.
const KW = { lines: "ready lines", chat: "conversation", song: "song or poem", script: "script" };
let btOrder = recall("btOrder") === "shuffle" ? "shuffle" : "sequence", btPicked = new Set(), btQueue = [], btAt = 0, btTest = null, btSet = [], btOut = null, btNote = "";
function btView(v) { document.querySelectorAll("#bt [data-view]").forEach(d => d.hidden = d.dataset.view !== v); }
function agreeOf(pairs) {  // the same sums as scoreObserved
  const N = pairs.length; if (!N) return null;
  const matched = pairs.filter(([o, p]) => o === p).length, po = matched / N;
  const pe = [...new Set(pairs.flat())].reduce((t, k) => t + (pairs.filter(([o]) => o === k).length / N) * (pairs.filter(([, p]) => p === k).length / N), 0);
  return { n: N, matched, rate: po, kappa: pe >= 1 ? null : (po - pe) / (1 - pe) };
}
function scoreLine(sc, what) {
  return `<span class="big">${sc.matched} of ${sc.n}</span><span>${what}</span>
    <span class="caption" style="flex-basis:100%">${Math.round(sc.rate * 100)}% agreement · Cohen's kappa ${sc.kappa === null ? "n/a" : sc.kappa.toFixed(2)} (0 is chance, 1 is perfect)</span>`;
}
function pieceRun(p) {  // a /run request for a saved piece, the way My pieces runs it
  let body = {};
  try { body = requestBody(); } catch (e) {}
  delete body.observed;
  body.lines = p.lines;
  if (p.force) body.force = p.force;
  if (p.rivals) body.rivals = p.rivals;
  return Object.assign(body, p.settings || {});
}
async function openBlind() {
  $("bt").showModal(); btView("pick");
  $("btScore").innerHTML = '<p class="caption" style="margin:0">Working out your blind score…</p>'; $("btList").innerHTML = "";
  try { await piecesAsk("list"); } catch (e) { $("btScore").innerHTML = `<p class="error">${esc(e.message)}</p>`; return; }
  btPicked = new Set([...btPicked].filter(n => pieces.some(p => p.name === n)));
  drawSetlist();
  const tested = pieces.filter(p => (p.blind || []).length);
  btOut = null;
  if (tested.length) {
    try {
      const r = await fetch("/batch", { method: "POST", headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ run: (b => (delete b.lines, b))(pieceRun({ lines: [] })),
          conversations: tested.map(p => ({ id: p.name, lines: p.lines, observed: p.blind[0].marks, force: p.force, rivals: p.rivals, settings: p.settings })) }) });
      btOut = await r.json();
      if (!r.ok) throw new Error(btOut.error || "something went wrong");
    } catch (e) { btOut = null; $("btScore").innerHTML = `<p class="error">${esc(e.message)}</p>`; return; }
  }
  drawBlindScore(); drawSetlist();
}
function btNoteHtml() { return btNote ? `<p class="caption" role="status" style="margin:0 0 8px;color:var(--accent)">${esc(btNote)}</p>` : ""; }
function drawBlindScore() {
  const pl = btOut && btOut.pooled;
  if (!pl || !pl.n) {
    $("btScore").innerHTML = btNoteHtml() + `<div class="total"><span class="big">No blind tests yet</span></div>
      <p class="caption">Your blind score shows here once you have tested a piece. It is kept apart from the marks in My pieces, which were made with the answers in view.</p>`;
    return;
  }
  const fresh = new Set(pieces.filter(p => p.blind && p.blind[0] && p.blind[0].fresh).map(p => p.name));
  const fsc = agreeOf(btOut.cells.filter(c => c.observed && fresh.has(c.conversation)).map(c => [c.observed, c.end]));
  const npieces = btOut.conversations.length;
  $("btScore").innerHTML = btNoteHtml() + `<div class="total">${scoreLine(pl, `of your blind marks agree with the engine, across ${npieces} piece${npieces === 1 ? "" : "s"}`)}</div>`
    + (fsc ? `<div class="total" style="margin-top:8px">${scoreLine(fsc, `on <span class="tag fresh">fresh</span> pieces, whose answers you had never seen before the test`)}</div>`
      : `<p class="caption">None of these was fresh: you had seen the engine's answers for every piece before testing it. Use <b>Add new words for a blind test</b> for the strongest evidence.</p>`)
    + `<p class="caption">Only the first blind test of each piece counts. Kept apart from the marks in My pieces.</p>`;
}
function btStatus(p) {
  const tests = p.blind || [], c = btOut && btOut.conversations.find(x => x.id === p.name);
  if (!tests.length) return p.seen === false ? '<span class="tag fresh">fresh</span> not tested' : '<span class="tag">answers seen before</span> not tested';
  const when = new Date(tests[0].at).toLocaleDateString([], { day: "numeric", month: "short" });
  const sc = c && c.rate !== null && c.rate !== undefined ? `<b>${c.matched} of ${c.observed}</b>` : `${Object.values(tests[0].marks).reduce((k, x) => k + Object.keys(x).length, 0)} marked`;
  return `${tests[0].fresh ? '<span class="tag fresh">fresh</span> ' : ""}${sc} · ${when}${tests.length > 1 ? ` · ${tests.length - 1} retake${tests.length > 2 ? "s" : ""}` : ""}`;
}
function drawSetlist() {
  document.querySelectorAll("#bt [data-order]").forEach(b => b.setAttribute("aria-checked", String(b.dataset.order === btOrder)));
  if (!pieces.length) {
    $("btList").innerHTML = '<li style="cursor:default;grid-template-columns:1fr"><span class="k">No pieces yet. Save some to My pieces, or add new words below.</span></li>';
  } else $("btList").innerHTML = pieces.map((p, i) => `<li data-i="${i}" class="${btPicked.has(p.name) ? "on" : ""}">
      <input type="checkbox" ${btPicked.has(p.name) ? "checked" : ""} aria-label="Test ${esc(p.name)}" tabindex="-1">
      <span class="no">${i + 1}</span>
      <span style="min-width:0"><div class="t">${esc(p.name)}</div><div class="k">${KW[p.kind] || p.kind} · ${plural(p.lines.length, "line")}</div></span>
      <span class="st">${btStatus(p)}</span></li>`).join("");
  const n = btPicked.size;
  $("btStart").disabled = !n;
  const rs = btResetTargets();
  $("btReset").disabled = !rs.length;
  $("btReset").textContent = !rs.length ? "Reset blind tests…" : n ? `Reset blind tests of ${plural(rs.length, "ticked piece")}…` : "Reset all blind tests…";
  $("btStart").textContent = n ? `Start ${plural(n, "test")}${btOrder === "shuffle" && n > 1 ? ", shuffled" : ""}` : "Start";
}
$("btList").onclick = e => {
  const li = e.target.closest("li[data-i]"); if (!li) return;
  const name = pieces[+li.dataset.i].name;
  if (btPicked.has(name)) btPicked.delete(name); else btPicked.add(name);
  drawSetlist();
};
document.querySelector("#bt .pills").onclick = e => {
  const b = e.target.closest("[data-order]"); if (!b) return;
  btOrder = b.dataset.order; store("btOrder", btOrder); drawSetlist();
};
$("btAll").onclick = () => { btPicked = new Set(pieces.map(p => p.name)); drawSetlist(); };
$("btNone").onclick = () => { btPicked.clear(); drawSetlist(); };
$("btUntested").onclick = () => { btPicked = new Set(pieces.filter(p => !(p.blind || []).length).map(p => p.name)); drawSetlist(); };
$("btStart").onclick = () => {
  btQueue = pieces.filter(p => btPicked.has(p.name)).map(p => p.name);
  if (btOrder === "shuffle") for (let i = btQueue.length - 1; i > 0; i--) { const j = Math.floor(Math.random() * (i + 1)); [btQueue[i], btQueue[j]] = [btQueue[j], btQueue[i]]; }
  btAt = 0; btSet = []; startTest();
};

async function startTest() {
  const p = pieces.find(x => x.name === btQueue[btAt]);
  if (!p) { btAt++; return btAt < btQueue.length ? startTest() : finishSet(); }
  btView("test");
  $("btWhere").textContent = `Test ${btAt + 1} of ${btQueue.length}`;
  $("btName").textContent = p.name;
  $("btKind").innerHTML = KW[p.kind] + ((p.blind || []).length ? ' · <span class="tag retake">retake: will not count</span>' : p.seen === false ? ' · <span class="tag fresh">fresh</span>' : "");
  $("btBar").style.width = `${100 * btAt / btQueue.length}%`;
  $("btWords").textContent = p.kind !== "lines" && p.text ? p.text : p.lines.join("\n");
  $("btWordsBox").open = p.kind !== "lines";
  $("btVerdict").innerHTML = ""; $("btRows").innerHTML = '<p class="caption">Reading the piece…</p>';
  $("btReveal").hidden = false; $("btReveal").disabled = true; $("btNext").hidden = true; $("btSkip").hidden = false; $("btCount").textContent = "";
  btTest = { piece: p, marks: {}, out: null, revealed: false };
  try {
    const out = await post("/run", pieceRun(p));
    if (btTest.piece !== p) return;
    btTest.out = out;
  } catch (e) { $("btRows").innerHTML = `<p class="error">${esc(e.message)}</p>`; return; }
  drawTest();
}
function btCells() {
  const cells = [];
  for (const [n, cs] of Object.entries(btTest.out.final)) for (const c of cs) cells.push({ n, a: c.attribute, end: c.end });
  return cells;
}
function drawTest() {
  const t = btTest, said = whoSaid(t.out), cells = btCells();
  if (!cells.length) {
    $("btRows").innerHTML = '<p class="empty">The engine finds no self-descriptions in this piece, so there is nothing to test. Press <b>Skip this piece</b>.</p>';
    return;
  }
  $("btRows").innerHTML = cells.map(({ n, a, end }, k) => {
    const w = said[n + "\u0000" + a], o = (t.marks[n] || {})[a] || "";
    const btn = v => `<button data-bt="${k}" data-mark="${v}" aria-pressed="${o === v}"${t.revealed ? " disabled" : ""}>${PLAIN[v]}</button>`;
    const shown = t.revealed ? `<span class="badge ${end}" title="${end}">${PLAIN[end] || end}</span>` : '<span class="badge" style="background:var(--faint)">hidden</span>';
    const verdict = t.revealed ? (o ? (o === end ? '<span class="ok">✓ agrees</span>' : '<span class="miss">✗ differs</span>') : "<span>not marked</span>") : "";
    return `<div class="pred"><div><div class="who">${predTitle(n, a, w)}</div><div class="said">${esc(saidLine(n, w))}</div></div>${shown}
      <div class="marks">${t.revealed ? "You marked" : "What really happened?"} ${MARKS.map(btn).join("")} ${verdict}</div></div>`;
  }).join("");
  const marked = Object.values(t.marks).reduce((k, x) => k + Object.keys(x).length, 0);
  $("btCount").textContent = t.revealed ? "" : `${marked} of ${cells.length} marked${marked && marked < cells.length ? ". Any you leave are not counted." : ""}`;
  $("btReveal").disabled = !marked;
}
$("btRows").onclick = e => {
  const b = e.target.closest("button[data-bt]"); if (!b || btTest.revealed) return;
  const { n, a } = btCells()[+b.dataset.bt], m = btTest.marks[n] = btTest.marks[n] || {};
  if (m[a] === b.dataset.mark) delete m[a]; else m[a] = b.dataset.mark;  // pressing it again takes it away
  if (!Object.keys(m).length) delete btTest.marks[n];
  drawTest();
};
$("btReveal").onclick = async () => {
  const t = btTest, p = t.piece, retake = (p.blind || []).length > 0;
  $("btReveal").disabled = true;
  let at = null;
  try {
    const d = await piecesAsk("blind", { name: p.name, marks: t.marks });
    const kept = (d.pieces.find(x => x.name === p.name) || {}).blind || [];
    at = kept.length ? kept[kept.length - 1].at : null;
  } catch (e) { $("btCount").textContent = e.message; $("btReveal").disabled = false; return; }
  t.revealed = true;
  const pairs = btCells().filter(c => (t.marks[c.n] || {})[c.a]).map(c => [t.marks[c.n][c.a], c.end]);
  const sc = agreeOf(pairs);
  btSet.push({ name: p.name, at, sc, retake, fresh: !retake && p.seen === false });
  $("btVerdict").innerHTML = `<div class="verdictbox"><span class="big">${sc.matched} of ${sc.n}</span><span>of your marks agree with the engine${retake ? ". A retake, so it does not change your blind score" : ""}.</span></div>`;
  $("btReveal").hidden = true; $("btSkip").hidden = true; $("btNext").hidden = false;
  $("btNext").textContent = btAt + 1 < btQueue.length ? "Next piece" : "See the results";
  $("btBar").style.width = `${100 * (btAt + 1) / btQueue.length}%`;
  drawTest(); $("btNext").focus();
};
$("btNext").onclick = () => { btAt++; if (btAt < btQueue.length) startTest(); else finishSet(); };
$("btSkip").onclick = () => { btSet.push({ name: btTest.piece.name, skipped: true }); btTest = null; $("btNext").onclick(); };
function finishSet() {
  btView("done"); btTest = null;
  const done = btSet.filter(x => !x.skipped), counted = done.filter(x => !x.retake);
  const sum = xs => xs.reduce((t, x) => ({ matched: t.matched + x.sc.matched, n: t.n + x.sc.n }), { matched: 0, n: 0 });
  const all = sum(done);
  $("btDone").innerHTML = `<h3 style="margin:0 0 8px">Set finished</h3>`
    + (all.n ? `<div class="verdictbox"><span class="big">${all.matched} of ${all.n}</span><span>of your marks in this set agree with the engine (${Math.round(100 * all.matched / all.n)}%).</span></div>` : '<p class="caption">Nothing was marked in this set.</p>')
    + (done.length && counted.length < done.length ? `<p class="caption">${plural(done.length - counted.length, "retake")} did not change your blind score.</p>` : "")
    + `<table class="data"><thead><tr><th>#</th><th>piece</th><th class="n">agree</th><th><span class="sr-only">how it was taken</span></th></tr></thead><tbody>`
    + btSet.map((x, i) => `<tr><td>${i + 1}</td><td style="white-space:normal">${esc(x.name)}</td><td class="n">${x.skipped ? "skipped" : `${x.sc.matched} of ${x.sc.n}`}</td>
        <td>${x.skipped ? "" : x.retake ? '<span class="tag retake">retake</span>' : x.fresh ? '<span class="tag fresh">fresh</span>' : '<span class="tag">answers seen before</span>'}</td></tr>`).join("")
    + "</tbody></table>";
  $("btUndo").hidden = $("btUndoNote").hidden = !done.length;
  $("btUndo").disabled = false; $("btUndoNote").textContent = "Takes back every test in this set, as if it was never run.";
  $("btBack").focus();
}
$("btBack").onclick = () => { btNote = ""; openBlind(); };
// Undo: every test in the set just finished is taken back, and each piece is as it was before the set.
$("btUndo").onclick = async () => {
  const tests = btSet.filter(x => !x.skipped && x.at).map(x => ({ name: x.name, at: x.at }));
  if (!tests.length || !confirm(`Take back ${plural(tests.length, "test")} from this set? The marks you made in it are deleted, and each piece goes back to how it was before.`)) return;
  $("btUndo").disabled = true;
  try { await piecesAsk("blind_undo", { tests }); }
  catch (e) { $("btUndoNote").textContent = e.message; $("btUndo").disabled = false; return; }
  btSet = []; btNote = `${plural(tests.length, "test")} taken back. Your blind score is as it was before the set.`;
  openBlind();
};
function btResetTargets() {
  const picked = pieces.filter(p => btPicked.has(p.name));
  return (picked.length ? picked : pieces).filter(p => (p.blind || []).length);
}
$("btReset").onclick = async () => {
  const ps = btResetTargets(); if (!ps.length) return;
  const which = btPicked.size ? `the ${plural(ps.length, "ticked piece")}` : `all ${plural(ps.length, "piece")}`;
  if (!confirm(`Reset the blind tests of ${which}? Every blind test of ${ps.length === 1 ? "it" : "them"} is deleted, so the next test counts again. This cannot be undone.`)) return;
  try { await piecesAsk("blind_reset", { names: ps.map(p => p.name) }); }
  catch (e) { $("btResetNote").textContent = e.message; return; }
  btNote = `Blind tests cleared for ${plural(ps.length, "piece")}.`;
  openBlind();
};
$("blindBtn").onclick = () => { btNote = ""; openBlind(); };
$("btClose").onclick = () => $("bt").close();
$("bt").addEventListener("close", () => { btTest = null; btQueue = []; btSet = []; btNote = ""; });  // the app always comes back to the main screen

// New words straight into My pieces, never predicted, so the first test of them is fresh.
let btAddKind = "song";
function btAddSetKind(k) {
  btAddKind = k;
  document.querySelectorAll("#btAddKinds [data-kind]").forEach(b => b.setAttribute("aria-checked", String(b.dataset.kind === k)));
  $("btAddSong").hidden = k !== "song"; $("btAddText").placeholder = KINDS[k].ph;
}
$("btAddKinds").onclick = e => { const b = e.target.closest("[data-kind]"); if (b) btAddSetKind(b.dataset.kind); };
$("btAddBtn").onclick = () => { btView("add"); btAddSetKind(btAddKind); $("btAddMsg").textContent = ""; $("btAddName").focus(); };
$("btAddBack").onclick = openBlind;
$("btAddFile").onclick = () => $("btAddIn").click();
$("btAddIn").onchange = async () => {
  const f = $("btAddIn").files[0]; $("btAddIn").value = ""; if (!f) return;
  $("btAddText").value = await f.text();
  if (!$("btAddName").value.trim()) $("btAddName").value = f.name.replace(/\.[^.]*$/, "");
  btAddSetKind(guessKind($("btAddText").value));
};
$("btAddText").addEventListener("paste", () => setTimeout(() => btAddSetKind(guessKind($("btAddText").value)), 0));
$("btAddSave").onclick = async () => {
  const name = $("btAddName").value.trim(), text = $("btAddText").value, msg = $("btAddMsg");
  if (!name) { msg.textContent = "Give it a name first."; return; }
  if (!text.trim()) { msg.textContent = "Put some words in the box first."; return; }
  if (pieces.some(p => p.name.toLowerCase() === name.toLowerCase()) && !confirm(`There is already a piece called “${name}”. Replace it?`)) return;
  const song = { speaker: $("btAddBy").value.trim(), listener: $("btAddYou").value.trim(), repeats: $("btAddRepeats").checked };
  let lines = text.split("\n").filter(l => l.trim());
  try {
    if (btAddKind !== "lines") {
      const d = await post("/ingest", { text, kind: btAddKind, ...song });
      lines = d.lines.map(l => l.line);
    }
    if (!lines.length) { msg.textContent = "The reader found no statements about who someone is in these words, so there would be nothing to test."; return; }
    const sn = snapshot(name);  // the settings on the page now, as a piece saved from the main screen keeps them
    await piecesAsk("save", { piece: { name, kind: btAddKind, text, lines, observed: {}, seen: false, song, force: sn.force, rivals: sn.rivals,
      settings: { gap: sn.gap, t_end: sn.t_end, params: sn.params, kappa: sn.kappa, rho: sn.rho, omega: sn.omega, kappa_r: sn.kappa_r, shared_not: sn.shared_not } } });
  } catch (e) { msg.textContent = problem(e); return; }
  $("btAddName").value = ""; $("btAddText").value = "";
  btPicked.add(name);
  await openBlind();
};
