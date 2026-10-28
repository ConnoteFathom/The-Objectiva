// My pieces (objectiva/pieces.py): the words, how they were read, the settings and the marks, kept in a file by the app.
let pieces = [], currentPiece = null;  // the piece "Save changes" goes to; none on start, as the box starts empty
async function piecesAsk(action, body) {
  const d = await post("/pieces/" + action, body || {}, UPD.headers);
  pieces = d.pieces; $("pcsFile").textContent = `Kept in ${d.file}`;
  $("piecesN").textContent = pieces.length ? `(${pieces.length})` : "";
  return d;
}
function setCurrent(name) {
  currentPiece = name || null;
  if (currentPiece && !pieces.some(p => p.name === currentPiece)) currentPiece = null;
  $("pieceSave").textContent = currentPiece ? `Save changes to “${currentPiece}”` : "Save to My pieces";
  $("pieceSaveNew").hidden = !currentPiece;
  $("pieceNote").textContent = "";
}
function pieceNow(name) {
  const sn = snapshot(name);
  return { name, kind, text: $("lines").value, lines: sn.lines, observed: sn.observed || {}, force: sn.force, rivals: sn.rivals,
    song: { speaker: $("songBy").value.trim(), listener: $("songYou").value.trim(), repeats: $("songRepeats").checked },
    settings: { gap: sn.gap, t_end: sn.t_end, params: sn.params, kappa: sn.kappa, rho: sn.rho, shared_not: sn.shared_not }, ...(auto ? { auto } : {}) };
}
async function savePiece(asNew) {
  let name = currentPiece;
  if (asNew || !name) {
    const first = (opened && opened.text === $("lines").value && opened.name) || "";
    name = (prompt("A name for this piece, such as the song's title:", first) || "").trim();
    if (!name) return;
    if (pieces.some(p => p.name.toLowerCase() === name.toLowerCase()) && !confirm(`There is already a piece called “${name}”. Replace it?`)) return;
  }
  if (!(await freshResult())) return;
  try {
    await piecesAsk("save", { piece: pieceNow(name) });
    setCurrent(name);
    $("pieceNote").textContent = `Saved. You have ${pieces.length} piece${pieces.length === 1 ? "" : "s"}.`;
  } catch (e) { $("pieceNote").textContent = problem(e); }
}
$("pieceSave").onclick = () => savePiece(false);
$("pieceSaveNew").onclick = () => savePiece(true);

let piecesOut = null;
async function showPieces() {
  $("pcs").showModal();
  $("pcsTotal").innerHTML = '<p class="caption">Working out how well the engine agrees…</p>'; $("pcsList").innerHTML = "";
  try { await piecesAsk("list"); } catch (e) { $("pcsTotal").innerHTML = `<p class="error">${esc(e.message)}</p>`; return; }
  if (!pieces.length) { piecesOut = null; $("pcsTotal").innerHTML = '<p class="empty">No pieces yet. Bring in some words, mark what really happened, and press <b>Save to My pieces</b>.</p>'; return; }
  // every piece runs again now, with the settings it was saved with, so the score is always the engine's current answer
  let base = {};
  try { base = requestBody(); delete base.lines; delete base.observed; } catch (e) {}
  try {
    const r = await fetch("/batch", { method: "POST", headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ run: base, conversations: pieces.map(p => ({ id: p.name, lines: p.lines, observed: p.observed, force: p.force, rivals: p.rivals, settings: p.settings })) }) });
    piecesOut = await r.json();
    if (!r.ok) throw new Error(piecesOut.error || "something went wrong");
    // the marker's marks, scored against the engine the same way, apart from yours
    const marked = pieces.filter(p => p.auto && p.auto.marks);
    piecesAuto = null;
    if (marked.length) {
      const r2 = await fetch("/batch", { method: "POST", headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ run: base, conversations: marked.map(p => ({ id: p.name, lines: p.lines, observed: p.auto.marks, force: p.force, rivals: p.rivals, settings: p.settings })) }) });
      if (r2.ok) piecesAuto = await r2.json();
    }
  } catch (e) { piecesOut = null; $("pcsTotal").innerHTML = `<p class="error">${esc(e.message)}</p>`; }
  drawPieces();
}
let piecesAuto = null;
// You against the marker, over every piece where both marked the same self-description.
function youVsMarker() {
  const pairs = [];
  for (const p of pieces) if (p.auto) for (const [n, cs] of Object.entries(p.auto.marks)) for (const [a, m] of Object.entries(cs)) {
    const o = (p.observed[n] || {})[a]; if (o) pairs.push([o, m]);
  }
  return agreeOf(pairs);
}
$("pcsMark").onclick = async () => {
  const todo = pieces.filter(p => !(p.auto && p.auto.marks) || (p.auto.lines && JSON.stringify(p.auto.lines) !== JSON.stringify(p.lines.filter(l => l.trim()))));
  if (!todo.length) { $("pcsMarkNote").textContent = "Every piece is marked already. Open one and press Mark for me to mark it again."; return; }
  let base = {};
  try { base = requestBody(); delete base.lines; delete base.observed; } catch (e) {}
  $("pcsMark").disabled = true;
  let done = 0;
  pcsUndo = [];
  try {
    for (const p of todo) {
      pcsUndo.push({ name: p.name, auto: p.auto ? JSON.parse(JSON.stringify(p.auto)) : null });
      $("pcsMarkNote").textContent = `Marking “${p.name}” (${done + 1} of ${todo.length})…`;
      const d = await markerAsk("mark", markBody(p.lines, { ...base, ...(p.settings || {}), force: p.force || base.force, rivals: p.rivals || "" },
        p.text || p.lines.join("\n")));
      await piecesAsk("auto", { name: p.name, auto: { ...d, lines: p.lines.filter(l => l.trim()) } });
      if (p.name === currentPiece && auto) { setAuto(pieces.find(x => x.name === p.name).auto); if (result) renderSimple(); }
      done++;
    }
    $("pcsMarkNote").innerHTML = `Marked ${done} piece${done === 1 ? "" : "s"}. <a href="#" id="pcsUndo">Undo</a>`;
  } catch (e) {
    $("pcsMarkNote").innerHTML = `Marked ${done} of ${todo.length}, then: ${esc(e.message)}` + (done ? ' <a href="#" id="pcsUndo">Undo</a>' : "");
  } finally { $("pcsMark").disabled = false; }
  if (done) showPieces();
};
// Undo: each piece the marker just marked gets back the marks it had before (none, if it had none).
let pcsUndo = [];
$("pcsMarkNote").addEventListener("click", async e => {
  if (e.target.id !== "pcsUndo") return;
  e.preventDefault();
  const undo = pcsUndo; pcsUndo = [];
  let back = 0;
  try {
    for (const u of undo) {
      if (!pieces.some(p => p.name === u.name)) continue;
      await piecesAsk("auto", { name: u.name, auto: u.auto }); back++;
      if (u.name === currentPiece && auto) { setAuto(null); if (result) renderSimple(); }
    }
    $("pcsMarkNote").textContent = `The marker's run was taken back on ${back} piece${back === 1 ? "" : "s"}.`;
  } catch (err) { $("pcsMarkNote").textContent = err.message; }
  showPieces();
});
function drawPieces() {
  const byId = {};
  for (const c of piecesOut ? piecesOut.conversations : []) byId[c.id] = c;
  const pl = piecesOut && piecesOut.pooled;
  $("pcsTotal").innerHTML = pl && pl.n
    ? `<div class="total"><span class="big">${pl.matched} of ${pl.n}</span><span>of your marks agree with the engine, across ${pieces.length} piece${pieces.length === 1 ? "" : "s"}</span></div>
       <div class="caption">${Math.round(pl.rate * 100)}% agreement · Cohen's kappa ${pl.kappa === null ? "n/a" : pl.kappa.toFixed(2)} (0 is chance, 1 is perfect)</div>`
    : '<p class="caption">None of your pieces has a mark yet, so there is nothing to score.</p>';
  const ap = piecesAuto && piecesAuto.pooled, yv = youVsMarker();
  if (ap && ap.n) $("pcsTotal").innerHTML += `<div class="total" style="margin-top:10px"><span class="big" style="font-size:20px">${ap.matched} of ${ap.n}</span><span>of the marker's marks agree with the engine (kappa ${ap.kappa === null ? "n/a" : ap.kappa.toFixed(2)})</span></div>`
    + `<div class="caption">${yv ? `You and the marker agree on ${yv.matched} of ${yv.n} (kappa ${yv.kappa === null ? "n/a" : yv.kappa.toFixed(2)}). ` : ""}The marker's marks are kept apart from yours and from the blind test.</div>`;
  const autoById = {};
  for (const c of piecesAuto ? piecesAuto.conversations : []) autoById[c.id] = c;
  $("pcsList").innerHTML = `<table class="data"><thead><tr><th>piece</th><th>kind</th><th>saved</th><th class="n">marked</th><th class="n">agree</th><th class="n" title="the marker's marks that agree with the engine">marker</th><th></th></tr></thead><tbody>`
    + pieces.map((p, i) => { const c = byId[p.name] || {}, ac = autoById[p.name];
      return `<tr class="${p.name === currentPiece ? "cur" : ""}"><td style="white-space:normal">${esc(p.name)}</td><td>${KW[p.kind] || p.kind}</td><td>${esc(p.saved)}</td>
        <td class="n">${c.observed ?? ""}${c.cells !== undefined ? ` of ${c.cells}` : ""}</td><td class="n">${c.rate === null || c.rate === undefined ? "" : `${c.matched} (${Math.round(c.rate * 100)}%)`}</td>
        <td class="n">${ac && ac.observed ? `${ac.matched} of ${ac.observed}` : ""}</td>
        <td style="text-align:right"><button data-open="${i}">Open</button> <button data-del="${i}" title="Delete this piece">Delete</button></td></tr>`
        + (c.problems && c.problems.length ? `<tr><td colspan="7" class="prob">${c.problems.map(esc).join("; ")}</td></tr>` : ""); }).join("")
    + "</tbody></table>";
}
$("pcsList").onclick = async e => {
  const b = e.target.closest("button"); if (!b) return;
  if (b.dataset.open !== undefined) {
    const p = pieces[+b.dataset.open];
    $("pcs").close();
    apply({ lines: p.lines, rivals: p.rivals, observed: p.observed, auto: null, force: p.force, ...(p.settings || {}), kind: p.kind, text: p.text, song: p.song });
    setCurrent(p.name); note(`Opened “${p.name}”.`);
    if (p.seen === false) piecesAsk("seen", { name: p.name }).catch(() => {});  // its answers are on the screen now
  } else if (b.dataset.del !== undefined) {
    const p = pieces[+b.dataset.del];
    if (!confirm(`Delete “${p.name}”? This cannot be undone.`)) return;
    try { await piecesAsk("delete", { name: p.name }); } catch (err) { alert(err.message); return; }
    if (p.name === currentPiece) setCurrent(null);
    if (piecesOut) piecesOut.conversations = piecesOut.conversations.filter(c => c.id !== p.name);
    showPieces();
  }
};
$("pcsCsv").onclick = () => {
  if (!piecesOut) return;
  const rows = [["piece", "speaker", "attribute", "predicted", "observed", "agrees", "marker", "marker_reason"]];
  const autoOfPiece = (name, n, a) => { const p = pieces.find(x => x.name === name), au = p && p.auto;
    return au && (au.marks[n] || {})[a] ? [au.marks[n][a], (au.reasons[n] || {})[a] || ""] : ["", ""]; };
  for (const c of piecesOut.cells) rows.push([c.conversation, c.speaker, c.attribute, c.end, c.observed, c.match === null ? "" : c.match ? "yes" : "no", ...autoOfPiece(c.conversation, c.speaker, c.attribute)]);
  download(`objectiva-my-pieces-${stamp()}.csv`, csv(rows), "text/csv");
};
$("piecesBtn").onclick = showPieces;
$("pcsClose").onclick = () => $("pcs").close();
