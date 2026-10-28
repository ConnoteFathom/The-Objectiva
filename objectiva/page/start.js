fetch("/scenarios").then(r => r.json()).then(list => { builtIn = list.map(clean).filter(Boolean); })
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
