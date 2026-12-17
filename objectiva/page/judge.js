// Who knows? (objectiva/objective.py, lean/Objective.lean): when a judgment about an event is
// objective. Each self says whether they saw the event, what they hold about it, and who they talk
// with. A self counts as a witness only if they saw it directly and do not talk with another witness
// (either could have copied the other), so an echo counts once. One link is a belief; enough
// independent links agreeing is knowing, individual or collective. Kept on this computer only.
const JUDGE_SAYS = [["t", "it happened"], ["f", "it did not"], ["b", "both"], ["n", "nothing"]];
const JUDGE_WORD = { t: "It happened", f: "It did not happen", b: "Both are on record (a knot)", n: "Not objective yet" };
const STANDING = { "none": "no link", "belief": "a belief", "individual knowing": "individual knowing", "collective knowing": "collective knowing" };

function judgeRows() { try { return JSON.parse(recall("judgeRows") || "null"); } catch (e) { return null; } }

function judgeRow(r = {}) {
  const opts = JUDGE_SAYS.map(([v, w]) => `<option value="${v}"${(r.says || "t") === v ? " selected" : ""}>${w}</option>`).join("");
  return `<tr>
    <td><input type="text" data-f="name" placeholder="Name" value="${esc(r.name || "")}" aria-label="Name"></td>
    <td style="text-align:center"><input type="checkbox" data-f="saw"${r.saw === false ? "" : " checked"} aria-label="Saw it directly"></td>
    <td><select data-f="says" aria-label="What they hold">${opts}</select></td>
    <td><input type="text" data-f="talks" placeholder="names, with commas" value="${esc((r.talks || []).join(", "))}" aria-label="Talks with"></td>
    <td><button data-act="drop" title="Take this self out" aria-label="Take this self out">✕</button></td>
  </tr>`;
}

function judgeRead() {
  return [...$("judgeRows").querySelectorAll("tr")].map(tr => ({
    name: tr.querySelector('[data-f="name"]').value.trim(),
    saw: tr.querySelector('[data-f="saw"]').checked,
    says: tr.querySelector('[data-f="says"]').value,
    talks: tr.querySelector('[data-f="talks"]').value.split(",").map(x => x.trim()).filter(Boolean),
  })).filter(r => r.name);
}

function judgeFill(rows) { $("judgeRows").innerHTML = rows.map(judgeRow).join(""); }

function judgeSide(v, o) {
  const names = o.carried_names.length ? o.carried_names.map(esc).join(", ") : "no one";
  return `<div class="capline"><div class="capread">“${v === "t" ? "It happened" : "It did not happen"}”: <b>${esc(STANDING[o.standing])}</b></div>
    <div class="capmeta">${o.carried} independent link${o.carried === 1 ? "" : "s"} carry it (${names})${o.uncontested !== o.carried ? `; ${o.uncontested} without also holding the other side` : ""}.</div></div>`;
}

async function judgeGo() {
  const selves = judgeRead();
  store("judgeRows", JSON.stringify(selves));
  store("judgeEvent", $("judgeEvent").value);
  if (!selves.length) { $("judgeOut").innerHTML = '<p class="empty">Add at least one self who might know.</p>'; return; }
  const k = Math.max(1, parseInt($("judgeK").value, 10) || 2);
  try {
    const r = await post("/judge", { event: $("judgeEvent").value, k, selves });
    $("judgeOut").innerHTML = `<p class="capread">Verdict: <b>${esc(JUDGE_WORD[r.objective])}</b></p>
      <p class="caption">Evidence available: ${r.available} independent link${r.available === 1 ? "" : "s"} to the event${r.available ? ` (${r.available_names.map(esc).join(", ")})` : ""}. Knowing needs ${k}, or all that are available.</p>
      ${judgeSide("t", r.t)}${judgeSide("f", r.f)}`;
  } catch (e) { $("judgeOut").innerHTML = `<p class="error">${esc(problem(e))}</p>`; }
}

$("judgeRows").addEventListener("click", e => {
  const b = e.target.closest('button[data-act="drop"]');
  if (b) b.closest("tr").remove();
});
$("judgeAdd").onclick = () => $("judgeRows").insertAdjacentHTML("beforeend", judgeRow());
$("judgeGo").onclick = judgeGo;
$("judgeClose").onclick = () => $("judge").close();
$("judge").addEventListener("click", e => { if (e.target === $("judge")) $("judge").close(); });
$("judgeBtn").onclick = () => {
  $("moreMenu").open = false;
  if (!$("judgeRows").children.length) {
    judgeFill(judgeRows() || [{ name: "Ana", saw: true, says: "t" }, { name: "Ben", saw: true, says: "t" }, { name: "Cal", saw: false, says: "t", talks: ["Ana"] }]);
    $("judgeEvent").value = recall("judgeEvent") || "";
  }
  $("judge").showModal();
};
