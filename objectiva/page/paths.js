// Word paths: a switch over the words box. While it is on, the box shows the words read as turns, and pointing
// at a word draws its net through the whole piece: the same word wherever it comes back (dashed), where it lands
// if it refers to something (blue), and every word that refers to it (orange). Click to hold a net in place.
// "What" operators ("what I think", "what you do", "what if we") are underlined in their path's colour, and
// pointing at one draws its whole path: every operator of its kind through the piece, in order.
// Only shown, never fed to the engine.
let wpMap = null, wpKey = null, wpHeld = null, wpBusy = false;
let wpRefs = {}, wpInto = {}, wpOps = {};  // reference id -> reference; place id -> references landing there; word id -> its operator
const WP_PATHS = { subjective: "subjective path", objective: "objective path", shared: "shared path" };

function wpOn() { return $("wpOn").checked; }

async function wpLoad() {
  const key = readKey();
  if (!$("lines").value.trim()) { wpMap = null; wpKey = key; $("wpText").innerHTML = '<p class="empty">Put some words in the box first.</p>'; wpInfo(); return; }
  if (key === wpKey || wpBusy) return;
  wpBusy = true;
  try {
    const ask = { text: $("lines").value, kind, speaker: $("songBy").value.trim(), listener: $("songYou").value.trim(), repeats: $("songRepeats").checked };
    wpMap = await post("/paths", ask); wpKey = key; wpHeld = null;
    wpRefs = {}; wpInto = {}; wpOps = {};
    for (const r of wpMap.refs) {
      wpRefs[r.id] = r;
      for (const t of r.targets) (wpInto[t] = wpInto[t] || []).push(r.id);
      for (const w of r.words || []) wpOps[w] = r;
    }
    wpRender(); wpInfo();
  } catch (e) {
    $("wpInfo").textContent = problem(e);
  } finally { wpBusy = false; }
}

function wpRender() {
  $("wpText").innerHTML = wpMap.turns.map(t => {
    let html = "", at = 0;
    t.tokens.forEach((w, i) => {
      const id = `w${t.n}.${i}`;
      const op = wpOps[id], cls = op ? ` op op-${op.kind}` : wpRefs[id] ? " ref" : "";
      html += esc(t.text.slice(at, w.s)) + `<span class="w${cls}" data-id="${id}" data-k="${esc(w.k)}">${esc(t.text.slice(w.s, w.e))}</span>`;
      at = w.e;
    });
    html += esc(t.text.slice(at));
    return `<div class="turn"><span class="who" data-id="s${t.n}" data-k="${esc(t.key)}">${esc(t.speaker)}</span>${t.to ? " → " + esc(t.to) : ""}: ${html}</div>`;
  }).join("") || '<p class="empty">Nothing to read here.</p>';
  wpDraw(null);
}

// The element to draw from: the word itself, or for any word of a "what" operator, its "what".
function wpAt(el) {
  const op = el && wpOps[el.dataset.id];
  return op ? $("wpText").querySelector(`[data-id="${op.id}"]`) : el;
}

// The net of one word: the same word elsewhere, where it lands, and what lands on it or on the same word.
function wpNet(el) {
  const id = el.dataset.id, k = el.dataset.k;
  const all = [...$("wpText").querySelectorAll("[data-id]")];
  const same = all.filter(x => x !== el && x.dataset.k === k);
  const out = ((wpRefs[id] || {}).targets || []).map(t => all.find(x => x.dataset.id === t)).filter(Boolean);
  const into = [];
  for (const place of [el, ...same]) for (const r of wpInto[place.dataset.id] || []) {
    const from = all.find(x => x.dataset.id === r);
    if (from && from !== el) into.push([from, place]);
  }
  const op = wpRefs[id] && wpRefs[id].path ? wpRefs[id] : null;
  const path = op ? op.path.map(p => all.find(x => x.dataset.id === p)).filter(Boolean) : [];
  return { same, out, into, op, path };
}

function wpDraw(el) {
  const svg = $("wpText").previousElementSibling, box = $("wpText").parentElement.getBoundingClientRect();
  $("wpText").querySelectorAll(".on, .same, .to, .from, .onpath").forEach(x => x.classList.remove("on", "same", "to", "from", "onpath"));
  $("wpText").classList.toggle("lit", !!el);
  svg.innerHTML = "";
  if (!el) return;
  const net = wpNet(el), { same, out, into, op, path } = net;
  el.classList.add("on");
  if (op) for (const p of op.path) for (const w of wpRefs[p].words) { const x = $("wpText").querySelector(`[data-id="${w}"]`); if (x) x.classList.add("onpath"); }
  same.forEach(x => x.classList.add("same"));
  out.forEach(x => x.classList.add("to"));
  into.forEach(([from]) => from.classList.add("from"));
  const mid = x => { const r = x.getBoundingClientRect(); return [r.left + r.width / 2 - box.left, r.top - box.top + 3]; };
  const curve = (a, b, cls) => {
    const [x1, y1] = mid(a), [x2, y2] = mid(b), lift = 14 + Math.min(60, Math.abs(y2 - y1) * .2 + Math.abs(x2 - x1) * .08);
    return `<path class="${cls}" d="M${x1},${y1} Q${(x1 + x2) / 2},${Math.min(y1, y2) - lift} ${x2},${y2}"/>`;
  };
  svg.innerHTML = same.map(x => curve(el, x, "same")).join("") + into.map(([from, place]) => curve(from, place, "in")).join("")
    + path.slice(1).map((x, k) => curve(path[k], x, "path-" + op.kind)).join("") + out.map(x => curve(el, x, "out")).join("");
  wpInfo(el, net);
}

// The line under the box: what the word under the pointer is and where it goes, or how to use the switch.
function wpInfo(el, net) {
  if (!wpOn()) { $("wpInfo").textContent = ""; return; }
  if (!el || !wpMap) {
    const kinds = wpMap ? Object.keys(WP_PATHS).filter(k => wpMap.refs.some(r => r.kind === k && r.path)) : [];
    $("wpInfo").innerHTML = wpMap ? `Point at a word to see its path; click to hold it. <span class="wpkey"><span><i style="border-color:var(--faint);border-top-style:dashed"></i>same word</span><span><i style="border-color:var(--accent)"></i>lands on</span><span><i style="border-color:var(--unresolved)"></i>points here</span>`
      + kinds.map(k => `<span><i class="k-${k}"></i>${WP_PATHS[k]}</span>`).join("") + "</span>" : "";
    return;
  }
  if (net.op) {
    const op = net.op;
    $("wpInfo").innerHTML = `<b>${esc(op.phrase)}</b> · ${WP_PATHS[op.kind]}, ${op.path.indexOf(op.id) + 1} of ${op.path.length} · held by <b>${esc(op.lands || "?")}</b> <span>(${esc(wpMap.rules[op.rule])})</span>${wpHeld ? " · held: click again to let go" : ""}`;
    return;
  }
  const word = el.textContent, ref = wpRefs[el.dataset.id];
  const times = 1 + net.same.length, entry = wpMap.words.find(w => w.word === el.dataset.k);
  let html = `<b>${esc(word)}</b> · ${plural(times, "time")}`;
  if (entry && entry.axiom) html += ` · <a href="#" data-term="axiom-${entry.axiom}">${entry.axiom[0].toUpperCase() + entry.axiom.slice(1)}</a>`;
  if (ref) html += ` · ${ref.lands ? "lands on <b>" + esc(ref.lands) + "</b>" : ref.rule === "join" ? "joins two parts" : "lands nowhere"} <span title="${esc(wpMap.rules[ref.rule])}">(${esc(wpMap.rules[ref.rule])})</span>`;
  if (net.into.length) html += ` · ${plural(net.into.length, "word points", "words point")} here`;
  if (wpHeld) html += " · held: click again to let go";
  $("wpInfo").innerHTML = html;
}

function wpSwitch() {
  const on = wpOn();
  $("lines").hidden = on; $("wpView").hidden = !on;
  if (on) { wpKey = null; wpLoad(); } else { wpHeld = null; wpInfo(); }
}
$("wpOn").onchange = wpSwitch;
$("wpText").addEventListener("mouseover", e => {
  if (wpHeld) return;
  const el = wpAt(e.target.closest("[data-id]"));
  if (el) wpDraw(el);
});
$("wpText").addEventListener("mouseleave", () => { if (!wpHeld) { wpDraw(null); wpInfo(); } });
$("wpText").addEventListener("click", e => {
  const el = wpAt(e.target.closest("[data-id]"));
  if (!el || wpHeld === el) { wpHeld = null; wpDraw(el); if (!el) wpInfo(); return; }
  wpHeld = null; wpDraw(el); wpHeld = el; wpInfo(el, wpNet(el));
});
$("wpView").addEventListener("keydown", e => { if (e.key === "Escape") { wpHeld = null; wpDraw(null); wpInfo(); } });
window.addEventListener("resize", () => { if (wpOn() && wpHeld) wpDraw(wpHeld); });
// The box can change while the switch is on (an example, an opened file, another kind), so look now and then.
setInterval(() => { if (wpOn() && readKey() !== wpKey) wpLoad(); }, 700);
