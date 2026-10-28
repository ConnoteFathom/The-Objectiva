// Word paths: a switch over the words box. While it is on, the box shows the words read as turns, and pointing
// at a word draws its net through the whole piece: the same word wherever it comes back (dashed), where it lands
// if it refers to something (blue), and every word that refers to it (orange). Click to hold a net in place.
// Only shown, never fed to the engine.
let wpMap = null, wpKey = null, wpHeld = null, wpBusy = false;
let wpRefs = {}, wpInto = {};  // reference id -> reference; place id -> ids of the references that land there

function wpOn() { return $("wpOn").checked; }

async function wpLoad() {
  const key = readKey();
  if (!$("lines").value.trim()) { wpMap = null; wpKey = key; $("wpText").innerHTML = '<p class="empty">Put some words in the box first.</p>'; wpInfo(); return; }
  if (key === wpKey || wpBusy) return;
  wpBusy = true;
  try {
    const ask = { text: $("lines").value, kind, speaker: $("songBy").value.trim(), listener: $("songYou").value.trim(), repeats: $("songRepeats").checked };
    wpMap = await post("/paths", ask); wpKey = key; wpHeld = null;
    wpRefs = {}; wpInto = {};
    for (const r of wpMap.refs) { wpRefs[r.id] = r; for (const t of r.targets) (wpInto[t] = wpInto[t] || []).push(r.id); }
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
      html += esc(t.text.slice(at, w.s)) + `<span class="w${wpRefs[id] ? " ref" : ""}" data-id="${id}" data-k="${esc(w.k)}">${esc(t.text.slice(w.s, w.e))}</span>`;
      at = w.e;
    });
    html += esc(t.text.slice(at));
    return `<div class="turn"><span class="who" data-id="s${t.n}" data-k="${esc(t.key)}">${esc(t.speaker)}</span>${t.to ? " → " + esc(t.to) : ""}: ${html}</div>`;
  }).join("") || '<p class="empty">Nothing to read here.</p>';
  wpDraw(null);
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
  return { same, out, into };
}

function wpDraw(el) {
  const svg = $("wpText").previousElementSibling, box = $("wpText").parentElement.getBoundingClientRect();
  $("wpText").querySelectorAll(".on, .same, .to, .from").forEach(x => x.classList.remove("on", "same", "to", "from"));
  $("wpText").classList.toggle("lit", !!el);
  svg.innerHTML = "";
  if (!el) return;
  const { same, out, into } = wpNet(el);
  el.classList.add("on");
  same.forEach(x => x.classList.add("same"));
  out.forEach(x => x.classList.add("to"));
  into.forEach(([from]) => from.classList.add("from"));
  const mid = x => { const r = x.getBoundingClientRect(); return [r.left + r.width / 2 - box.left, r.top - box.top + 3]; };
  const curve = (a, b, cls) => {
    const [x1, y1] = mid(a), [x2, y2] = mid(b), lift = 14 + Math.min(60, Math.abs(y2 - y1) * .2 + Math.abs(x2 - x1) * .08);
    return `<path class="${cls}" d="M${x1},${y1} Q${(x1 + x2) / 2},${Math.min(y1, y2) - lift} ${x2},${y2}"/>`;
  };
  svg.innerHTML = same.map(x => curve(el, x, "same")).join("") + into.map(([from, place]) => curve(from, place, "in")).join("")
    + out.map(x => curve(el, x, "out")).join("");
  wpInfo(el, { same, out, into });
}

// The line under the box: what the word under the pointer is and where it goes, or how to use the switch.
function wpInfo(el, net) {
  if (!wpOn()) { $("wpInfo").textContent = ""; return; }
  if (!el || !wpMap) {
    $("wpInfo").innerHTML = wpMap ? `Point at a word to see its path; click to hold it. <span class="wpkey"><span><i style="border-color:var(--faint);border-top-style:dashed"></i>same word</span><span><i style="border-color:var(--accent)"></i>lands on</span><span><i style="border-color:var(--unresolved)"></i>points here</span></span>` : "";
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
  const el = e.target.closest("[data-id]");
  if (el) wpDraw(el);
});
$("wpText").addEventListener("mouseleave", () => { if (!wpHeld) { wpDraw(null); wpInfo(); } });
$("wpText").addEventListener("click", e => {
  const el = e.target.closest("[data-id]");
  if (!el || wpHeld === el) { wpHeld = null; wpDraw(el); if (!el) wpInfo(); return; }
  wpHeld = null; wpDraw(el); wpHeld = el; wpInfo(el, wpNet(el));
});
$("wpView").addEventListener("keydown", e => { if (e.key === "Escape") { wpHeld = null; wpDraw(null); wpInfo(); } });
window.addEventListener("resize", () => { if (wpOn() && wpHeld) wpDraw(wpHeld); });
// The box can change while the switch is on (an example, an opened file, another kind), so look now and then.
setInterval(() => { if (wpOn() && readKey() !== wpKey) wpLoad(); }, 700);
