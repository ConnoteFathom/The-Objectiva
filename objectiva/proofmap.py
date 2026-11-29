"""The proof map: every statement in lean/*.lean and which statements it uses, for the Proofs page.

It reads the Lean files that ship with this version of the app, so the map always shows the
proofs the installed version was checked against. Nothing here runs Lean; it only reads the text:
each `theorem`, `lemma` or `def` becomes a dot, and a name used inside its proof becomes a line.
"""
from __future__ import annotations

import json
import re
import sys
from functools import lru_cache
from pathlib import Path

LEAN_DIR = Path(__file__).resolve().parent.parent / "lean"

# Which framework each file belongs to; any file not named here is an Exonegalysis file.
GROUPS = {
    "Words": "Lexomorphia", "Logic": "Lexomorphia", "Entropy": "Lexomorphia",
    "Bridge": "Riemann bridge", "RHLink": "Riemann bridge",
    "PathExists": "Algorithm 1", "Certify": "Algorithm 1", "Soundness": "Algorithm 1",
    "Join": "Joining",
}

_DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*"
                   r"(theorem|lemma|def|abbrev|structure|inductive)\s+([A-Za-z_][\w.'₀-₉]*)", re.M)
_TOKEN = re.compile(r"[A-Za-z_][\w.'₀-₉]*")


def _doc(before: str) -> str:
    """The doc comment right above a statement, if there is one."""
    k = before.rfind("/--")
    m = re.fullmatch(r"/--((?:(?!-/).)*)-/\s*", before[k:], re.S) if k >= 0 else None
    return re.sub(r"\s+", " ", m.group(1)).strip()[:400] if m else ""


def _readme(lean_dir: Path) -> tuple[dict[str, str], dict[str, str]]:
    """What each file and each theorem says, from the rows of lean/README.md."""
    files: dict[str, str] = {}
    names: dict[str, str] = {}
    path = lean_dir / "README.md"
    text = path.read_text(encoding="utf-8") if path.exists() else ""
    for row in re.findall(r"^\|(.+)\|\s*$", text, re.M):
        # a file row: | `Name.lean` | what it proves (may hold a |x|) | what it rests on |
        f = re.fullmatch(r"\s*`(\w+)\.lean`\s*\|(.*)\|[^|]*", row)
        if f:
            files.setdefault(f.group(1), f.group(2).strip())
            continue
        cells = [c.strip() for c in row.split("|")]
        if len(cells) < 2:
            continue
        for name in re.findall(r"`([^`]+)`", cells[0]):
            names.setdefault(name.split(".")[-1], cells[1])
    return files, names


def build(lean_dir: Path = LEAN_DIR) -> dict:
    """The map as {files, nodes, edges}: nodes are statements, an edge [a, b] means a uses b."""
    paths = sorted(lean_dir.glob("*.lean"))
    mods = [p.stem for p in paths]
    file_desc, name_desc = _readme(lean_dir)
    nodes: list[dict] = []
    bodies: dict[str, str] = {}
    imports: dict[str, list[str]] = {}
    sorry = 0
    for p in paths:
        mod, src = p.stem, p.read_text(encoding="utf-8")
        imports[mod] = [i for i in re.findall(r"^(?:public\s+)?import\s+(\w+)\s*$", src, re.M) if i in mods]
        clean = re.sub(r"--.*", " ", re.sub(r"/-.*?-/", " ", src, flags=re.S))
        sorry += len(re.findall(r"\bsorry\b|^\s*axiom\s", clean, re.M))
        found = list(_DECL.finditer(src))
        for i, m in enumerate(found):
            end = found[i + 1].start() if i + 1 < len(found) else len(src)
            kind, name = m.group(1), m.group(2)
            nid = f"{mod}.{name}"
            doc = _doc(src[:m.start()]) or name_desc.get(name, "")
            nodes.append({"id": nid, "file": mod, "name": name,
                          "kind": "def" if kind in ("def", "abbrev", "structure", "inductive") else "theorem",
                          "doc": doc, "line": src.count("\n", 0, m.start()) + 1})
            body = re.sub(r"/-.*?-/", " ", src[m.end():end], flags=re.S)
            bodies[nid] = re.sub(r"--.*", " ", body)
    ids = {n["id"] for n in nodes}
    by_name: dict[str, list[dict]] = {}
    for n in nodes:
        by_name.setdefault(n["name"], []).append(n)
    edges: set[tuple[str, str]] = set()
    for n in nodes:
        body = bodies[n["id"]]
        seen = {n["file"], *imports[n["file"]]}
        bound: set[str] = set()  # names the proof binds itself, which are not uses
        for grp in re.findall(r"[\(\{\[⦃]([^():{}\[\]]*?):", body):
            bound |= set(_TOKEN.findall(grp))
        for kw in re.findall(r"(?:intro|fun|∀|∃|obtain|rcases|rintro|have|set|let|with|⟨)\s*([^=:,\n⟩]*)", body):
            bound |= set(_TOKEN.findall(kw))
        for t in set(_TOKEN.findall(body)) - bound:
            if t in ids:
                cands = [t]
            elif "." in t:
                q = t.split(".")
                cands = [f"{q[-2]}.{q[-1]}"] if f"{q[-2]}.{q[-1]}" in ids else []
            else:
                cands = [m["id"] for m in by_name.get(t, []) if m["file"] == n["file"]] or \
                        [m["id"] for m in by_name.get(t, []) if m["file"] in seen]
            for c in cands:
                if c != n["id"] and c.split(".")[0] in seen:
                    edges.add((n["id"], c))
    files = [{"id": m, "group": GROUPS.get(m, "Exonegalysis"), "desc": file_desc.get(m, ""), "imports": imports[m]}
             for m in mods]
    return {"files": files, "nodes": nodes, "edges": [list(e) for e in sorted(edges)], "sorry": sorry}


@lru_cache(maxsize=1)
def cached() -> dict:
    """The map for the installed version (the Lean files only change when the app updates and restarts)."""
    return build()


PROOFS_PAGE = Path(__file__).resolve().parent / "page" / "proofs.html"
D3_CDN = "https://cdnjs.cloudflare.com/ajax/libs/d3/7.9.0/d3.min.js"
FONTS = ('<meta name="claude:viewport-fit-sides" content="cover">\n'
         '<link rel="preconnect" href="https://fonts.googleapis.com">\n'
         '<link rel="stylesheet" href="https://fonts.googleapis.com/css2?family=Space+Grotesk:wght@500;600'
         '&family=Inter:wght@400;500;600&family=JetBrains+Mono:wght@400;500&display=swap">\n')


def web_page(data: dict | None = None, page: Path = PROOFS_PAGE) -> str:
    """The online copy of the Proofs page: the app's own page, with the map's data written into it.

    The app and the online map are the same page built from the same lean/ files, so they always
    show the same counts. Only what needs the app changes: the drawing library comes from a CDN,
    the data is inlined instead of fetched from /proofs.json, and there is no Back link.
    """
    data = build() if data is None else data
    s = page.read_text(encoding="utf-8")
    title = re.search(r"<title>.*?</title>", s).group(0)
    body = s[s.index("<style>"):s.rindex("</body>")]
    blob = json.dumps(data, ensure_ascii=False).replace("</", "<\\/")
    swaps = [
        ("</style>\n</head>\n<body>\n", "</style>\n"),
        ('<script src="/d3.min.js"></script>', f'<script src="{D3_CDN}"></script>'),
        ('data = await (await fetch("/proofs.json")).json();', f"data = {blob};"),
        ('<a href="/" id="back" target="_top">← Back to The Objectiva</a> · built from the Lean files in this version of the app',
         'built from the Lean files in the repository'),
    ]
    for a, b in swaps:
        if a not in body:
            raise ValueError(f"proofs.html changed; cannot find: {a[:60]}")
        body = body.replace(a, b, 1)
    back = re.search(r"// Inside the app the map sits.*?\n.*?\n", body)
    if back:
        body = body.replace(back.group(0), "", 1)
    return title + "\n" + FONTS + body.rstrip() + "\n"


if __name__ == "__main__":
    # python -m objectiva.proofmap OUT.html  ->  the online proof map, built from lean/ like the app's
    out = Path(sys.argv[1] if len(sys.argv) > 1 else "proof-map.html")
    out.write_text(web_page(), encoding="utf-8")
    m = cached()
    print(f"{out}: {sum(n['kind'] == 'theorem' for n in m['nodes'])} theorems, {len(m['files'])} files, "
          f"{len(m['edges'])} uses")
