// phone access (phone.py): the laptop turns it on and shows the code; a phone watches for a newer version on the laptop
async function phnAsk(action, body) {
  const d = await post("/phone/" + action, body || {}, UPD.headers, "phone access could not be changed");
  return d;
}
let phnTimer = null;
function phnShow(d) {
  $("phnOn").checked = d.on;
  $("phnJoin").hidden = !d.url;
  if (d.url) {
    if ($("phnUrl").textContent !== d.url) { $("phnQr").innerHTML = d.qr; $("phnUrl").textContent = d.url; }
    $("phnCode").textContent = d.code.slice(0, 3) + " " + d.code.slice(3);
  }
  const m = $("phnMsg");
  m.classList.toggle("bad", !!(d.error || d.no_network));
  m.textContent = d.error ? d.error[0].toUpperCase() + d.error.slice(1) + "." :
    d.no_network ? "This laptop is not on a network right now. Connect it to your Wi-Fi, then close and open this window." :
    d.on ? "If the phone cannot connect: when Windows asks whether Python may use the network, tick Private networks and press Allow, and make sure your Wi-Fi is set as a private network." : "Off: only this laptop can open The Objectiva.";
  $("phnList").hidden = !d.phones.length && !d.idle;
  $("phnIdle").hidden = !d.idle;
  $("phnIdleN").textContent = `${d.idle} more paired phone${d.idle === 1 ? " is" : "s are"} not connected now.`;
  const ul = $("phnPhones");
  ul.textContent = "";
  for (const p of d.phones) {
    const li = document.createElement("li");
    const name = document.createElement("span");
    const min = Math.floor(p.quiet / 60);
    name.textContent = `${p.name} · ` + (p.quiet < 30 ? "connected now" : `last seen ${min < 1 ? "under a minute" : min === 1 ? "1 minute" : min + " minutes"} ago`);
    const b = document.createElement("button");
    b.textContent = "Forget";
    b.title = "This phone will need the code again";
    b.onclick = () => phnAsk("forget", { id: p.id }).then(phnShow).catch(e => phnShow({ ...d, error: e.message }));
    li.append(name, b);
    ul.append(li);
  }
}
async function phnRefresh(action) {
  try { phnShow(await phnAsk(action || "status")); }
  catch (e) { $("phnMsg").classList.add("bad"); $("phnMsg").textContent = "Could not reach the Objectiva server."; }
}
$("phoneBtn").onclick = () => {
  $("phn").showModal(); phnRefresh();
  clearInterval(phnTimer); phnTimer = setInterval(() => phnRefresh(), 4000);  // a new code after wrong tries, a newly paired phone
};
$("phn").addEventListener("close", () => clearInterval(phnTimer));
$("phnClose").onclick = () => $("phn").close();
$("phnOn").onchange = () => phnRefresh($("phnOn").checked ? "on" : "off");
$("phnNew").onclick = () => phnRefresh("code");
$("phnIdleGo").onclick = () => phnRefresh("forget-idle");

let phoneBarSkip = null;
function phoneBar(text, go, onGo) {
  $("phoneBar").hidden = !text;
  $("phoneBar").classList.toggle("bad", go === "Try again");
  if (!text) return;
  $("phoneBarText").textContent = text;
  $("phoneBarGo").textContent = go;
  $("phoneBarGo").onclick = onGo;
}
async function phoneWatch(build) {
  let d;
  try {
    const r = await fetch("/defaults", { cache: "no-store" });
    if (r.status === 401) return location.replace("/pair");  // this phone was forgotten on the laptop
    d = await r.json();
  } catch (e) {
    updDot("bad", "Cannot reach the laptop. Press to try again.");
    return phoneBar("Cannot reach the laptop. Is The Objectiva open on it, and is this phone on your home Wi-Fi?", "Try again", () => phoneWatch(build));
  }
  if (d.build !== build) updDot("new", "The laptop has a new version. Press to load it.");
  else updDot("ok", "You have the laptop's newest version.");
  if (d.build !== build && d.build !== phoneBarSkip) {
    phoneBar("The laptop has a new version of The Objectiva. Load it now? Anything not saved on this page is lost.", "Load it",
             () => location.reload());
    $("phoneBarLater").onclick = () => { phoneBarSkip = d.build; phoneBar(null); };  // asked again next time the app is opened
  } else phoneBar(null);
}
function phoneMode(d) {
  // updates are installed on the laptop, and the phone follows: its dot shows whether it has the laptop's version
  $("updBtn").onclick = () => { phoneBarSkip = null; phoneWatch(d.build); };
  phoneWatch(d.build);
  $("phoneBtn").hidden = true;
  $("tkFolderBtn").hidden = true;  // the talk folder is moved on the laptop
  $("phoneBarLater").onclick = () => phoneBar(null);
  setInterval(() => phoneWatch(d.build), 60000);
  // check in while the page is on screen, so the laptop lists this phone as connected
  const here = () => { if (document.visibilityState === "visible") fetch("/here", { cache: "no-store" }).catch(() => {}); };
  here(); setInterval(here, 10000);
  document.addEventListener("visibilitychange", here);
  addEventListener("pagehide", () => navigator.sendBeacon("/bye"));
  document.addEventListener("visibilitychange", () => {
    if (document.visibilityState === "visible") { phoneBarSkip = null; phoneWatch(d.build); }
  });
  if (window.isSecureContext && "serviceWorker" in navigator) navigator.serviceWorker.register("/sw.js").catch(() => {});
}
