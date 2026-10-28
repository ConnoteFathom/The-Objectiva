fetch("/scenarios").then(r => r.json()).then(list => { builtIn = list.map(clean).filter(Boolean); })
  .catch(() => {}).finally(() => { renderScenarios(recall("scenario") || "b:0"); $("scAbout").textContent = ""; });

fetch("/defaults").then(r => r.json()).then(d => { defaults = d; if (d.phone) phoneMode(d); }).catch(() => {}).finally(() => {
  sweepVars(defaults.sweep || { lam: "steady force λ" });
  $("lines").value = recall("lines") || FIRST_LINES;
  for (const [id, k] of [["songBy", "songBy"], ["songYou", "songYou"]]) $(id).value = recall(k) || "";
  $("songRepeats").checked = recall("songRepeats") === "1";
  setKind(kind);
  piecesAsk("list").then(() => { setCurrent(currentPiece); moveOldScenarios(); }).catch(() => setCurrent(null));
  $("rivals").value = recall("rivals") || "";
  let saved = null;
  try { saved = JSON.parse(recall("force") || "null"); } catch (e) {}
  setDefaults();
  if (saved && saved.force && SHAPES[saved.force.shape] && Array.isArray(saved.levels) && saved.levels.length) {
    force = saved.force; levels = saved.levels; renderForce();
  }
  run();
});
