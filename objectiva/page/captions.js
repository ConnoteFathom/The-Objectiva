// Read speech (objectiva/caption.py): a reading beside each line of what its words are doing.
// A reading, never a verdict: each one has another way to read it and a confidence, and the
// speaker has the last word. Confirming makes a reading a record; a correction replaces it and keeps
// the engine's reading as the other way to read it; a rejection lowers confidence in the same reading
// elsewhere. Kept on this computer only (localStorage), and never used to read anyone else's words.
const AX_NAME = { vanature: "Vanature", omniture: "Omniture", candature: "Candature", exature: "Exature", ambiture: "Ambiture" };
const AX_SAYS = { vanature: "It cannot", omniture: "It will", candature: "I will be what this is", exature: "I am not what that is", ambiture: "We will be what we are" };
const VERDICT_WORD = { n: "asking (n)", t: "confirming (t)", f: "refusing (f)", b: "holding both (b)" };
const WHOSE_WORD = { asserting: "the speaker's own I", quoting: "quoting: maybe another's I", none: "no I spoken" };
const LOWER = { high: "moderate", moderate: "low", low: "low" };
let capLast = [];

function capWords() { try { return JSON.parse(recall("captions") || "{}"); } catch (e) { return {}; } }
function capKeep(w) { store("captions", JSON.stringify(w)); }

function capLegend() {
  $("capLegend").innerHTML = Object.keys(AX_NAME).map(a =>
    `<span title="${esc(AX_SAYS[a])}"><i class="ax-${a}" style="border-bottom:3px solid"></i>${AX_NAME[a]}</span>`).join("");
}

function capLine(c, i, words) {
  const own = words[c.text] || null;
  const rejectedLike = Object.values(words).some(w => w.mark === "rejected" && w.gloss === c.gloss);
  const conf = rejectedLike && !own ? LOWER[c.confidence] : c.confidence;
  const ws = c.loci.map(([w, a]) => a ? `<span data-ax class="ax-${a}" title="${AX_NAME[a]}: “${esc(AX_SAYS[a])}”">${esc(w)}</span>` : `<span>${esc(w)}</span>`).join(" ");
  const reading = own && own.mark === "corrected" ? own.text : c.gloss;
  const also = own && own.mark === "corrected" ? c.gloss : c.also;
  const mark = !own ? "" : own.mark === "confirmed" ? '<span class="mine">You confirmed this reading</span>'
    : own.mark === "corrected" ? '<span class="mine">Your reading</span>' : '<span class="mine" style="color:var(--muted)">You rejected this reading</span>';
  return `<div class="capline${own && own.mark === "rejected" ? " rejected" : ""}">
    <div class="capwords">${c.speaker ? `<span class="who">${esc(c.speaker)}</span>` : ""}${ws}</div>
    <div class="capread">Reading: <b>${esc(reading)}</b></div>
    <div class="capmeta">Also possible: ${esc(also)}</div>
    <div class="capmeta"><span class="tag">${esc(c.function)}</span><span class="tag">${esc(VERDICT_WORD[c.verdict])}</span><span class="tag">${esc(WHOSE_WORD[c.whose_i])}</span>${c.exact === "loose" ? '<span class="tag">loose: heard by sound</span>' : ""}<span class="tag">confidence: ${esc(conf)}</span></div>
    ${c.notes.length ? `<div class="capmeta">${c.notes.map(esc).join(" · ")}</div>` : ""}
    <div class="capacts" data-i="${i}">${mark || ""}<span class="grow"></span>
      <button data-act="confirm" title="This is what I meant">Confirm</button>
      <button data-act="correct" title="Write the reading yourself">Correct…</button>
      <button data-act="reject" title="This reading is wrong">Reject</button>
      ${own ? '<button data-act="clear" title="Take back your word on this line">Undo</button>' : ""}</div>
  </div>`;
}

function capShow() {
  const words = capWords();
  if (!capLast.length) { $("capOut").innerHTML = '<p class="empty">No line here says anything the reader can read. Try a line where someone says what they are, or are not.</p>'; return; }
  $("capOut").innerHTML = capLast.map((c, i) => capLine(c, i, words)).join("");
}

async function capRead() {
  const text = $("capText").value;
  if (!text.trim()) { $("capOut").innerHTML = '<p class="empty">Paste some words first.</p>'; return; }
  $("capOut").innerHTML = '<p class="caption">Reading…</p>';
  try { capLast = (await post("/caption", { text })).captions; } catch (e) { $("capOut").innerHTML = `<p class="error">${esc(problem(e))}</p>`; return; }
  store("captionText", text);
  capShow();
}

$("capOut").addEventListener("click", e => {
  const b = e.target.closest("button[data-act]");
  if (!b) return;
  const box = b.closest(".capacts"), c = capLast[+box.dataset.i], words = capWords();
  const act = b.dataset.act;
  if (act === "correct") {
    box.innerHTML = `<input type="text" placeholder="Your reading of this line" value="${esc(c.gloss)}"><button data-act="save" class="primary">Keep</button><button data-act="cancel">Cancel</button>`;
    box.querySelector("input").focus();
    return;
  }
  if (act === "save") {
    const t = box.querySelector("input").value.trim();
    if (t) words[c.text] = { mark: "corrected", text: t, gloss: c.gloss };
  } else if (act === "confirm") words[c.text] = { mark: "confirmed", gloss: c.gloss };
  else if (act === "reject") words[c.text] = { mark: "rejected", gloss: c.gloss };
  else if (act === "clear") delete words[c.text];
  if (act !== "cancel") capKeep(words);
  capShow();
});

function showCaptions() {
  $("moreMenu").open = false;
  capLegend();
  if (!$("capText").value) $("capText").value = recall("captionText") || "";
  $("cap").showModal();
}
$("capBtn").onclick = showCaptions;
$("capGo").onclick = capRead;
$("capClose").onclick = () => $("cap").close();
$("cap").addEventListener("click", e => { if (e.target === $("cap")) $("cap").close(); });
$("capText").addEventListener("keydown", e => { if (e.key === "Enter" && (e.ctrlKey || e.metaKey)) capRead(); });
