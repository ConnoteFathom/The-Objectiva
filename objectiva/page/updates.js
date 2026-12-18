// dark mode: the logo's outer ring flips dark and light; the choice is kept, and until then it follows Windows
const darkQuery = matchMedia("(prefers-color-scheme: dark)");
function themeNow() { return document.documentElement.dataset.theme || (darkQuery.matches ? "dark" : "light"); }
function themeShow() {
  const t = themeNow() === "dark" ? "Switch to light mode" : "Switch to dark mode";
  $("themeBtn").title = t;
  $("themeBtn").setAttribute("aria-label", t);
  document.querySelector('meta[name="theme-color"]').content = themeNow() === "dark" ? "#1a1d23" : "#4353c4";
}
$("themeBtn").onclick = () => {
  document.documentElement.dataset.theme = themeNow() === "dark" ? "light" : "dark";
  store("theme", document.documentElement.dataset.theme);
  themeShow();
};
darkQuery.addEventListener("change", themeShow);
themeShow();

// updates: a dot on the button when GitHub has a newer version, and the dialog that installs it
function dateOf(v) { return v && v.date ? new Date(v.date).toLocaleString([], { dateStyle: "medium", timeStyle: "short" }) : ""; }
function when(v) { return v && v.date ? dateOf(v) + (v.message ? " · " + v.message : "") : ""; }
// the logo's dot: "ok" (GitHub confirmed the newest), "new" (a newer one is out), "bad" (could not check), else gray while asking
function updDot(state, text) {
  const b = $("updBtn");
  b.classList.remove("ok", "new", "bad");
  if (state) b.classList.add(state);
  b.title = text;
  b.setAttribute("aria-label", text);
}
function updDotFrom(d) {
  if (d.error || d.needs_key) updDot("bad", "Updates: could not check" + (d.needs_key ? " (GitHub needs a key)" : d.error ? ` (${d.error})` : "") + ". Press to open Update.");
  else if (d.available && !d.git) updDot("new", d.checked === "passed" ? "Updates: a newer version is downloaded, checked against the Lean proofs and ready to install. Press to see what is new."
    : d.checked === "checking" ? "Updates: a newer version is downloaded and being checked against the Lean proofs in the background. Press to see what is new."
    : d.downloaded ? "Updates: a newer version is downloaded and ready. Press to see what is new." : "Updates: a newer version is out. Press to see what is new.");
  else if (d.latest) updDot("ok", "Updates: you have the newest version.");
}
function updShow(d) {
  $("updVer").hidden = !!d.latest && !d.available && !d.error && !d.git;  // up to date: nothing to compare
  $("updHere").textContent = d.installed ? when(d.installed) : (d.git ? "a git checkout (use git pull)" : "a downloaded ZIP (version not recorded)");
  $("updLatest").textContent = d.latest ? when(d.latest) : "…";
  $("updKey").hidden = !d.needs_key;
  $("updGo").hidden = !d.available || d.git || !!d.needs_key;
  updDotFrom(d);
  const m = $("updMsg");
  m.classList.toggle("bad", !!d.error);
  m.textContent = d.error ? d.error + "." : d.git ? "This folder is a git checkout, so update it with git pull." :
    d.available ? "A newer version is ready. Your saved scenarios and files are kept." : d.latest ? "You have the newest version." : "";
}
async function updAsk(action, body) {
  const r = await fetch("/update/" + action, { method: "POST", ...UPD, body: JSON.stringify(body || {}) });
  const d = await r.json();
  if (!r.ok && !d.error) d.error = "the update could not be checked";
  return d;
}
async function updCheck() {
  $("updMsg").classList.remove("bad"); $("updMsg").textContent = "Asking GitHub…";
  try { const d = await updAsk("check"); updShow(d); updFound(d); }
  catch (e) { updShow({ error: "could not reach the Objectiva server" }); }
}
// msg: where to say how it went (the Update window's line, or the "new version" window's)
async function updApply(msg = $("updMsg"), btn = $("updGo")) {
  btn.disabled = true; msg.classList.remove("bad");
  const d0 = updLast || {};
  msg.textContent = d0.checked === "passed" ? "Installing the new version (it already passed the Lean checks)…" :
    d0.checked === "checking" ? "The new version is already being checked against the Lean proofs; it installs as soon as that ends. You can leave this window open." :
    "Checking the new version against the Lean proofs, then installing. This takes a few minutes; you can leave this window open.";
  try {
    const d = await updAsk("apply");
    if (d.error) { msg.classList.add("bad"); msg.textContent = d.error + "."; return; }
    const n = d.written.length + d.removed.length;
    updDot(null, "Updates: installing…");
    if (!d.restarting) { msg.textContent = `Installed (${n} file${n === 1 ? "" : "s"} changed). Close the black Objectiva window and start it again to use the new version.`; return; }
    msg.textContent = `Installed (${n} file${n === 1 ? "" : "s"} changed). Restarting…`;
    const back = async () => { try { const r = await fetch("/defaults", { cache: "no-store" }); if (r.ok) return location.reload(); } catch (e) {} setTimeout(back, 700); };
    setTimeout(back, 1500);
  } catch (e) { msg.classList.add("bad"); msg.textContent = "The update stopped part way; press Update now again."; }
  finally { btn.disabled = false; }
}

// Looking on its own, quietly: the check (and the download of a newer version) always runs in the
// background, and nothing pops up. The dot flashes yellow; pressing it opens "A new version is ready",
// already filled in. Nothing is installed until Update now is pressed.
let updLast = null;
function updReady(d) { return !!(d && d.available && !d.git && !d.needs_key && !d.error && d.latest && d.latest.sha); }
// The newest version's own title is the first line of "What is new", so the dates line gives dates only.
function updFill(d) {
  $("updNewTitle").textContent = d.downloaded ? "A new version is ready" : "A new version is out";
  $("updNewMsg").textContent = d.checked === "passed" ? "Already checked against the Lean proofs: Update now takes seconds." :
    d.checked === "checking" ? "Being checked against the Lean proofs in the background. You can press Update now at any time." :
    d.checked === "failed" ? "This version failed the Lean checks, so it will not be installed; you keep the one you have." : "";
  $("updNewMsg").classList.toggle("bad", d.checked === "failed");
  $("updNewWhen").textContent = "Newest: " + dateOf(d.latest) + (d.installed ? ". This copy: " + dateOf(d.installed) + "." : ".");
  const list = $("updNewList"); list.replaceChildren();
  const all = (d.changes || []).length ? d.changes : (d.latest && d.latest.message ? [d.latest.message] : []);
  if (all.length) {
    const p = document.createElement("p"); p.style.marginBottom = "4px";
    p.textContent = all.length > 1 ? `What is new (${all.length} changes, newest first):` : "What is new:";
    const ul = document.createElement("ul");
    for (const c of all) { const li = document.createElement("li"); li.textContent = c; ul.append(li); }  // the list scrolls
    list.append(p, ul);
  }
}
// what a check found: remember it, color the dot, and get a newer version downloaded ahead of time
async function updFound(d) {
  updLast = d; updDotFrom(d);
  if (!updReady(d) || d.downloaded) return;
  try {
    const got = await updAsk("download");
    if (got.downloaded && updLast === d && got.latest && got.latest.sha === d.latest.sha) { d.downloaded = true; updDotFrom(d); if (!$("updNew").open) updFill(d); }
  } catch (e) {}  // it downloads again when Update now is pressed
}
async function updLook() {
  try { await updFound(await updAsk("check")); }
  catch (e) { updDot("bad", "Updates: could not reach the Objectiva server."); }
}
// The window opens at once with what is known, then asks GitHub afresh, so it never shows an old newest.
async function updOpenNew() {
  updFill(updLast);
  $("updNew").showModal();
  updLookedAt = Date.now();
  try {
    const d = await updAsk("check");
    if (!$("updNew").open || $("updNewGo").disabled) return;
    if (updReady(d)) { updLast = d; updFill(d); updFound(d); }
    else if (d.latest && !d.available) { $("updNew").close(); updFound(d); $("upd").showModal(); updShow(d); }  // already the newest
    // an error (no network for a moment) keeps what is shown; Update now asks again
  } catch (e) {}  // keep what is shown; Update now still fetches the newest
}
$("updNewGo").onclick = () => updApply($("updNewMsg"), $("updNewGo"));
$("updNewLater").onclick = () => $("updNew").close();
$("updNewClose").onclick = () => $("updNew").close();
$("updNewMore").onclick = () => { $("updNew").close(); $("upd").showModal(); updCheck(); };
$("updBtn").onclick = () => { if (updReady(updLast)) updOpenNew(); else { $("upd").showModal(); updCheck(); } };
$("updClose").onclick = () => $("upd").close();
$("updCheck").onclick = () => updCheck();
$("updGo").onclick = () => updApply();  // not updApply itself: the click event would arrive as msg
$("updKeySave").onclick = async () => {
  const key = $("updKeyIn").value.trim();
  if (!key) return;
  $("updMsg").textContent = "Checking the key with GitHub…";
  try { const d = await updAsk("key", { key }); if (!d.error) $("updKeyIn").value = ""; updShow(d); updFound(d); }
  catch (e) { updShow({ error: "could not reach the Objectiva server", needs_key: true }); }
};
// The server looks at GitHub every two minutes on its own (update.watch), whether or not this window
// is in front, so the page only asks the server what it last found: often, and at no cost. A window that
// is behind others or minimized has its timers slowed down, so it asks again the moment it is seen,
// and a fresh look at GitHub is made when the window is clicked into (at most once a minute).
let updLookedAt = 0;
function updLookSoon(gap) { if (!defaults.phone && Date.now() - updLookedAt >= gap) { updLookedAt = Date.now(); updLook(); } }
// only what changes the dot counts as news, so the same answer is not acted on twice
function updSame(a, b) {
  const k = d => d ? [d.latest && d.latest.sha, !!d.available, !!d.downloaded, d.checked || "", d.error || "", !!d.needs_key].join("|") : "";
  return k(a) === k(b);
}
// An answer older than ten minutes means the server's own look has stalled, so the page asks GitHub itself.
const UPD_STALE = 10 * 60;
async function updSeen() {
  if (defaults.phone) return;
  try {
    const d = await updAsk("seen");
    if ((d.latest || d.error) && !updSame(d, updLast)) updFound(d);
    if (!d.looked || Date.now() / 1000 - d.looked > UPD_STALE) updLookSoon(60 * 1000);
  }
  catch (e) {}  // the next look tries again
}
setTimeout(() => updLookSoon(0), 1500);
setInterval(updSeen, 15 * 1000);
window.addEventListener("focus", () => updLookSoon(60 * 1000));
document.addEventListener("visibilitychange", () => { if (!document.hidden) updSeen(); });
