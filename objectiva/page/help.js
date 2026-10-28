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
// Word paths: the box as a whole, every word, and where each reference word lands. Only shown, never fed to the engine.
let wp = null, wpView = "refs", wpWord = "";
const WP_KIND = { self: "I, me", group: "we", you: "you", person: "he, she, they", thing: "it, this, that" };
async function openPaths() {
  if (!$("lines").value.trim()) { $("error").textContent = "Put some words in the box first."; return; }
  try {
    const ask = { text: $("lines").value, kind, speaker: $("songBy").value.trim(), listener: $("songYou").value.trim(), repeats: $("songRepeats").checked };
    const d = await post("/paths", ask);
    wp = d; wpWord = ""; $("wpFind").value = ""; wpShow(recall("wpView") || "refs");
    if (!$("wp").open) $("wp").showModal();
  } catch (e) {
    $("error").textContent = problem(e);
  }
}
function wpShow(view) {
  wpView = view; store("wpView", view);
  $("wpRefs").setAttribute("aria-pressed", String(view === "refs")); $("wpWords").setAttribute("aria-pressed", String(view === "words"));
  $("wpSort").hidden = view !== "words";
  const q = ($("wpFind").value || wpWord).toLowerCase().trim();
  if (view === "refs") {
    const landed = wp.refs.filter(r => r.lands).length;
    $("wpNote").textContent = `${plural(wp.turns.length, "turn")}, ${plural(wp.refs.length, "reference word")}, ${landed} placed. Hover a word for the rule that placed it. These rules are simple and can be wrong; nothing here changes the predictions.`;
    const turns = wp.turns.filter(t => !q || t.text.toLowerCase().includes(q));
    $("wpBody").innerHTML = turns.map(t => {
      const refs = wp.refs.filter(r => r.turn === t.n);
      let html = "", at = 0;
      for (const r of refs) {
        html += wpHit(t.text.slice(at, r.start), q);
        const cls = (r.lands ? "" : "none") + (q && r.word.toLowerCase() === q ? " hit" : "");
        html += `<mark class="${cls}" title="${esc(wp.rules[r.rule])}">${esc(r.word)}<sub>→ ${esc(r.lands || (r.rule === "join" ? "joins" : "?"))}</sub></mark>`;
        at = r.end;
      }
      html += wpHit(t.text.slice(at), q);
      return `<div class="turn"><div class="who">${t.n} · ${esc(t.speaker)}${t.to ? " to " + esc(t.to) : ""}</div>${html.replace(/\n/g, "<br>")}</div>`;
    }).join("") || '<p class="empty">No turn has that word.</p>';
  } else {
    let ws = wp.words.filter(w => !q || w.word.includes(q));
    const sort = $("wpSort").value;
    if (sort === "count") ws = ws.slice().sort((a, b) => b.count - a.count);
    if (sort === "az") ws = ws.slice().sort((a, b) => a.word.localeCompare(b.word));
    $("wpNote").textContent = `${plural(wp.words.length, "different word")}. Click a word to see it in its lines; click an axiom to read about it.`;
    $("wpBody").innerHTML = ws.length ? `<div class="tablewrap"><table><tr><th>Word</th><th>Times</th><th>Axiom</th><th>Said by</th><th>In turns</th><th>Lands on</th></tr>${ws.map(w =>
      `<tr><td><button data-word="${esc(w.word)}">${esc(w.word)}</button></td><td>${w.count}</td>
        <td>${w.axiom ? `<a href="#" data-term="axiom-${w.axiom}">${w.axiom[0].toUpperCase() + w.axiom.slice(1)}</a>` : ""}</td>
        <td>${esc(w.speakers.join(", "))}</td><td>${w.turns.slice(0, 12).join(", ")}${w.turns.length > 12 ? " …" : ""}</td>
        <td>${Object.entries(w.lands).map(([k, v]) => esc(k) + (v > 1 ? ` ×${v}` : "")).join(", ")}</td></tr>`).join("")}</table></div>`
      : '<p class="empty">No word matches.</p>';
  }
}
function wpHit(text, q) {
  if (!q) return esc(text);
  const re = new RegExp(`\\b(${q.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")})\\b`, "gi");
  return text.split(re).map((part, k) => k % 2 ? `<mark class="hit none">${esc(part)}</mark>` : esc(part)).join("");
}
$("wpBtn").onclick = openPaths;
$("wpClose").onclick = () => $("wp").close();
$("wp").addEventListener("click", e => { if (e.target === $("wp")) $("wp").close(); });
$("wpRefs").onclick = () => wpShow("refs");
$("wpWords").onclick = () => wpShow("words");
$("wpFind").addEventListener("input", () => { wpWord = ""; wpShow(wpView); });
$("wpSort").onchange = () => wpShow("words");
$("wpBody").addEventListener("click", e => { const b = e.target.closest("[data-word]"); if (b) { $("wpFind").value = b.dataset.word; wpShow("refs"); } });
$("termsBtn").onclick = () => openTerm();
$("termsClose").onclick = () => $("terms").close();
$("terms").addEventListener("click", e => { if (e.target === $("terms")) $("terms").close(); });
$("termFind").addEventListener("input", termList);
$("termList").addEventListener("click", e => { const b = e.target.closest("button[data-id]"); if (b) termShow(b.dataset.id); });
$("termEntry").addEventListener("click", e => { const a = e.target.closest("[data-see]"); if (a) { e.preventDefault(); termShow(a.dataset.see); } });
document.addEventListener("click", e => { const t = e.target.closest("[data-term]"); if (t) { e.preventDefault(); openTerm(t.dataset.term); } });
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
