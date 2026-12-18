function showTab(name) {
  document.querySelectorAll("[data-tab]").forEach(b => b.setAttribute("aria-selected", String(b.dataset.tab === name)));
  document.querySelectorAll("[data-page]").forEach(p => p.hidden = p.dataset.page !== name);
  store("helpTab", name);
}
document.querySelectorAll("[data-tab]").forEach(b => b.onclick = () => showTab(b.dataset.tab));
$("helpBtn").onclick = () => {
  const t = recall("helpTab");
  showTab(t && document.querySelector(`[data-page="${t}"]`) ? t : "start"); $("help").showModal();
};
$("helpClose").onclick = () => $("help").close();
$("aboutBtn").onclick = () => { $("help").close(); $("about").showModal(); };  // one window at a time, not one on top of another
$("aboutClose").onclick = () => $("about").close();
let concepts = null, termCur = "asis";
async function loadTerms() {
  if (!concepts) concepts = await fetch("/concepts").then(r => r.json());
  return concepts;
}
function termText(e) {
  return [e.term, e.plain, e.quote, e.meaning, e.in_app, e.example, (e.words || []).join(" ")].join(" ").toLowerCase();
}
function termList() {
  const q = $("termFind").value.toLowerCase().split(/\s+/).filter(Boolean);
  const hits = concepts.entries.filter(e => q.every(w => termText(e).includes(w)));
  $("termList").innerHTML = concepts.groups.map(g => {
    const es = hits.filter(e => e.group === g);
    return es.length ? `<h4>${esc(g)}</h4>` + es.map(e => `<button data-id="${e.id}" aria-current="${e.id === termCur}">${esc(e.term)}${e.plain && e.plain !== e.term ? ` <span class="caption" style="margin:0">${esc(e.plain)}</span>` : ""}</button>`).join("") : "";
  }).join("") || '<p class="empty">No term matches.</p>';
  if (hits.length && !hits.some(e => e.id === termCur)) termShow(hits[0].id, true);
}
function termShow(id, quiet) {
  const e = concepts.entries.find(x => x.id === id); if (!e) return;
  termCur = id; store("term", id);
  const row = (k, v) => v ? `<dt>${k}</dt><dd>${v}</dd>` : "";
  const see = (e.see || []).map(s => concepts.entries.find(x => x.id === s)).filter(Boolean);
  $("termEntry").innerHTML = `<h3>${esc(e.term)}</h3>
    <div class="src">${e.plain ? `In the app: <b>${esc(e.plain)}</b> · ` : ""}${esc(e.group)} · from ${esc(e.source)}</div>
    ${e.quote ? `<blockquote>${esc(e.quote)}</blockquote>` : ""}
    <dl>${row("What it means", esc(e.meaning || ""))}${row("How the app uses it", esc(e.in_app || ""))}
    ${row("Example", e.example ? `<code>${esc(e.example)}</code>` : "")}
    ${row("Its words", e.words ? `<div class="chips">${e.words.map(w => `<span>${esc(w)}</span>`).join("")}</div>` : "")}
    ${row("See also", see.length ? `<div class="chips">${see.map(x => `<a href="#" data-see="${x.id}">${esc(x.term)}</a>`).join("")}</div>` : "")}</dl>`;
  if (!quiet) termList();
}
async function openTerm(id) {
  try { await loadTerms(); } catch (err) { return; }
  $("termFind").value = "";
  termShow(id || recall("term") || termCur, true); termList();
  if (!$("terms").open) $("terms").showModal();
}
$("termsBtn").onclick = () => openTerm();
// The proof map opens over the page, in the app's own window; its Back link closes it again.
$("proofsBtn").onclick = () => {
  $("moreMenu").open = false;
  if (!$("proofsFrame").getAttribute("src")) $("proofsFrame").src = "/proofs";
  $("proofs").showModal();
};
$("termsClose").onclick = () => $("terms").close();
$("terms").addEventListener("click", e => { if (e.target === $("terms")) $("terms").close(); });
$("termFind").addEventListener("input", termList);
$("termList").addEventListener("click", e => { const b = e.target.closest("button[data-id]"); if (b) termShow(b.dataset.id); });
$("termEntry").addEventListener("click", e => { const a = e.target.closest("[data-see]"); if (a) { e.preventDefault(); termShow(a.dataset.see); } });
document.addEventListener("click", e => { const t = e.target.closest("[data-term]"); if (t) { e.preventDefault(); openTerm(t.dataset.term); } });
// the ending badges are reachable with Tab: Enter or Space opens the term, like a click
document.addEventListener("keydown", e => { const t = (e.key === "Enter" || e.key === " ") && e.target.closest && e.target.closest("[data-term][tabindex]"); if (t) { e.preventDefault(); openTerm(t.dataset.term); } });
$("help").addEventListener("click", e => { if (e.target === $("help")) $("help").close(); });
$("shape").onchange = () => { force = { shape: $("shape").value }; renderForce(); };
$("fields").addEventListener("input", () => { readForce(); schedulePreview(); });
document.addEventListener("input", e => {
  const el = e.target;
  if (el.dataset && el.dataset.row !== undefined) { levels[+el.dataset.row][+el.dataset.col] = el.value; readForce(); schedulePreview(); }
  if (["lines", "gap", "tend", "p0", "p1", "p2", "p3", "p4"].includes(el.id)) schedulePreview();
});
document.addEventListener("click", e => {
  const el = e.target;
  if (el.id === "addRow") {
    const last = levels[levels.length - 1] || [0, 0];
    levels.push([(Number(last[0]) || 0) + 5, last[1]]); renderForce();
  } else if (el.dataset && el.dataset.del !== undefined && levels.length > 1) {
    levels.splice(+el.dataset.del, 1); renderForce();
  }
});
