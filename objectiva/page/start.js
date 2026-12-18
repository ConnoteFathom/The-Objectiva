const examplesReady = fetch("/scenarios").then(r => r.json()).then(list => { builtIn = list.map(clean).filter(Boolean); })
  .catch(() => {}).finally(() => { renderScenarios(recall("scenario") || "b:0"); $("scAbout").textContent = ""; });

fetch("/defaults").then(r => r.json()).then(d => { defaults = d; if (d.phone) phoneMode(d); }).catch(() => {}).finally(() => {
  sweepVars(defaults.sweep || { lam: "steady force λ" });
  // Step 1 starts empty every time, with no marks and no piece to save over.
  $("lines").value = ""; $("songBy").value = ""; $("songYou").value = ""; $("songRepeats").checked = false;
  observed = {}; store("observed", "{}");
  setKind(kind);
  setCurrent(null);
  piecesAsk("list").then(moveOldScenarios).catch(() => {});
  $("rivals").value = recall("rivals") || "";
  let saved = null;
  try { saved = JSON.parse(recall("force") || "null"); } catch (e) {}
  setDefaults();
  if (saved && saved.force && SHAPES[saved.force.shape] && Array.isArray(saved.levels) && saved.levels.length) {
    force = saved.force; levels = saved.levels; renderForce();
  }
  run();
});

// Welcome: shown the first time the page opens on this computer (or phone), and again from the name at the top.
// "Show me an example" loads the three anchor sentences, which end all three ways, and predicts them.
function welcomeDone() { store("welcomed", "1"); $("welcome").close(); }
$("welcomeBtn").onclick = () => $("welcome").showModal();
$("welcomeTry").onclick = async () => {
  welcomeDone(); await examplesReady;
  if (!builtIn.length) return;
  $("scenario").value = "b:0"; showAbout(); $("scLoad").click();
};
$("welcomeOwn").onclick = () => { welcomeDone(); $("lines").focus(); };
$("welcomeAbout").onclick = e => { e.preventDefault(); $("welcome").close(); $("about").showModal(); };
$("welcome").addEventListener("cancel", () => store("welcomed", "1"));
if (!recall("welcomed")) $("welcome").showModal();
