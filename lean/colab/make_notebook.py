"""Write check_rh_link.ipynb: a Colab notebook that checks lean/RHLink.lean against the published
proof of the Riemann Hypothesis. Run it after Bridge.lean or RHLink.lean changes:

    python lean/colab/make_notebook.py
"""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent
NOTEBOOK = HERE / "check_rh_link.ipynb"
RH_REPO = "https://github.com/leanprover-community/riemann-hypothesis"
RH_COMMIT = "553801f96851068878976251e8da08c783103a41"
FILES = ("Bridge.lean", "RHLink.lean")
PATH = 'export PATH="$HOME/.elan/bin:$PATH"'


def md(text):
    return {"cell_type": "markdown", "metadata": {}, "source": text.strip("\n")}


def code(text):
    return {"cell_type": "code", "metadata": {}, "execution_count": None, "outputs": [],
            "source": text.strip("\n")}


def cells():
    out = [
        md("""
# Check RHLink.lean against the published Riemann proof

Runtime → Run all. Each step says what it does. Nothing here changes the published proof:
it is fetched ready-built, and only `Bridge.lean` and `RHLink.lean` are checked.
"""),
        md("**1. Install Lean** (the installer, elan; the right Lean version comes in step 3)."),
        code("""
%%bash
set -e
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o /tmp/elan-init.sh
sh /tmp/elan-init.sh -y --default-toolchain none
""" + PATH + """
elan --version
"""),
        md(f"**2. Fetch the published proof** (the Lean community's edition, commit {RH_COMMIT[:7]})."),
        code(f"""
%%bash
set -e
cd /content
rm -rf rh
git clone -q {RH_REPO} rh
cd rh
git checkout -q {RH_COMMIT}
echo "Lean version: $(cat lean-toolchain)"
"""),
        md("**3. Fetch the ready-built copy** (Mathlib's, then the proof's). This takes a while."),
        code("""
%%bash
""" + PATH + """
cd /content/rh
code=0
lake exe cache get || code=$?
if [ "$code" = 3 ]; then echo "No ready-built copy matches this commit; stop here and tell Claude."; exit 1; fi
lake build --no-build Main && echo "PUBLISHED PROOF READY (nothing to rebuild)"
"""),
        md("**4. Add the Objectiva files** (copies of `lean/Bridge.lean` and `lean/RHLink.lean`)."),
    ]
    for name in FILES:
        text = (LEAN / name).read_text(encoding="utf-8")
        out.append(code(f"%%writefile /content/rh/src/{name}\n" + text))
    out += [
        code("""
%%bash
cd /content/rh/src
python3 - <<'PY'
b = open('Bridge.lean').read()
if not b.startswith('module'):
    b = b.replace('import Mathlib\\n', 'module\\n\\npublic import Mathlib\\n\\n@[expose] public section\\n', 1)
    open('Bridge.lean', 'w').write(b)
print('Bridge.lean switched to module style (as the published proof is)')
PY
cd /content/rh
grep -q 'name = "Objectiva"' lakefile.toml || printf '\\n[[lean_lib]]\\nname = "Objectiva"\\nroots = ["Bridge", "RHLink"]\\n' >> lakefile.toml
tail -4 lakefile.toml
"""),
        md("**5. Check them.** The end should say `RHLINK CHECKED`, after the axioms each result uses. "
           "Loading the whole proof needs a lot of memory: if it says `Cannot allocate memory`, use "
           "Runtime → Change runtime type → A100 (with High-RAM), then Run all again."),
        code("""
%%bash
set -e
sysctl -w vm.max_map_count=1048576 || echo "(could not raise the map limit; carrying on)"
""" + PATH + """
cd /content/rh
lake build --no-build Main
lake build Bridge RHLink
lake env lean src/RHLink.lean
echo "RHLINK CHECKED"
"""),
    ]
    return out


def notebook():
    return {"cells": cells(), "metadata": {"kernelspec": {"name": "python3", "display_name": "Python 3"},
                                            "language_info": {"name": "python"}},
            "nbformat": 4, "nbformat_minor": 5}


def embedded(nb):
    """The Lean files the notebook carries, by name."""
    found = {}
    for c in nb["cells"]:
        src = c["source"] if isinstance(c["source"], str) else "".join(c["source"])
        if src.startswith("%%writefile /content/rh/src/"):
            head, _, body = src.partition("\n")
            found[head.rsplit("/", 1)[1]] = body
    return found


if __name__ == "__main__":
    NOTEBOOK.write_text(json.dumps(notebook(), indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"wrote {NOTEBOOK}")
