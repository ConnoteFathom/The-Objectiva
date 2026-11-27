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
function when(v) { return v && v.date ? new Date(v.date).toLocaleString([], { dateStyle: "medium", timeStyle: "short" }) + (v.message ? " · " + v.message : "") : ""; }
// the logo's dot: "ok" (GitHub confirmed the newest), "new" (a newer one is out), "bad" (could not check), else grey while asking
function updDot(state, text) {
  const b = $("updBtn");
  b.classList.remove("ok", "new", "bad");
  if (state) b.classList.add(state);
  b.title = text;
  b.setAttribute("aria-label", text);
}
function updDotFrom(d) {
  if (d.error || d.needs_key) updDot("bad", "Updates: could not check" + (d.needs_key ? " (GitHub needs a key)" : d.error ? ` (${d.error})` : "") + ". Press to open Update.");
  else if (d.available && !d.git) updDot("new", d.downloaded ? "Updates: a newer version is downloaded and ready. Press to see what is new." : "Updates: a newer version is out. Press to see what is new.");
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
  btn.disabled = true; msg.classList.remove("bad"); msg.textContent = "Downloading and installing…";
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
function updFill(d) {
  $("updNewTitle").textContent = d.downloaded ? "A new version is ready" : "A new version is out";
  $("updNewWhen").textContent = "Newest: " + when(d.latest) + (d.installed ? ". This copy: " + when(d.installed) + "." : ".");
  const list = $("updNewList"); list.replaceChildren();
  if ((d.changes || []).length) {
    const p = document.createElement("p"); p.textContent = "What is new:"; p.style.marginBottom = "4px";
    const ul = document.createElement("ul");
    for (const c of d.changes) { const li = document.createElement("li"); li.textContent = c; ul.append(li); }
    list.append(p, ul);
  }
}
// what a check found: remember it, colour the dot, and get a newer version downloaded ahead of time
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
function updOpenNew() {
  updFill(updLast);
  $("updNewMsg").textContent = ""; $("updNewMsg").classList.remove("bad");
  $("updNew").showModal();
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
// is behind others or minimised has its timers slowed down, so it asks again the moment it is seen,
// and a fresh look at GitHub is made when the window is clicked into (at most once a minute).
let updLookedAt = 0;
function updLookSoon(gap) { if (!defaults.phone && Date.now() - updLookedAt >= gap) { updLookedAt = Date.now(); updLook(); } }
// only what changes the dot counts as news, so the same answer is not acted on twice
function updSame(a, b) {
  const k = d => d ? [d.latest && d.latest.sha, !!d.available, !!d.downloaded, d.error || "", !!d.needs_key].join("|") : "";
  return k(a) === k(b);
}
async function updSeen() {
  if (defaults.phone) return;
  try { const d = await updAsk("seen"); if ((d.latest || d.error) && !updSame(d, updLast)) updFound(d); }
  catch (e) {}  // the next look tries again
}
setTimeout(() => updLookSoon(0), 1500);
setInterval(updSeen, 15 * 1000);
window.addEventListener("focus", () => updLookSoon(60 * 1000));
document.addEventListener("visibilitychange", () => { if (!document.hidden) updSeen(); });
