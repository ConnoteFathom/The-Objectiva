"""Build experiments/diaries.ipynb, a Colab notebook that runs prediction 4 on public-domain diaries
from Project Gutenberg. It carries its own copy of the code it needs (the repository is private, so
Colab cannot clone it). Run after changing diaries.py, people_fades.py, people_report.py,
thr-grid.json or the readers:

    python experiments/make_diaries_notebook.py
"""

import json
import os

from make_people_notebook import FILES as PEOPLE_FILES, ROOT, code, md

HERE = os.path.dirname(os.path.abspath(__file__))
FILES = ["experiments/diaries.py"] + PEOPLE_FILES


def main():
    bundle = {f: open(os.path.join(ROOT, f), encoding="utf-8").read() for f in FILES}
    write = ("import os\nFILES = " + json.dumps(bundle, indent=0, ensure_ascii=False) + "\n"
             "for path, text in FILES.items():\n"
             "    os.makedirs(os.path.dirname(path), exist_ok=True)\n"
             "    open(path, 'w', encoding='utf-8').write(text)\n"
             "open('objectiva/__init__.py', 'w').write('')\n"
             "print('wrote', len(FILES), 'files')")
    cells = [
        md("""
# Prediction 4 on public-domain diaries

This notebook runs the Objectiva engine on **published diaries from Project Gutenberg** (Pepys, Marie
Bashkirtseff, and every other English diary or journal there whose dates can be read). Each diary is cut into
dated entries. The engine's own reader finds every time the writer says "I am X", later says "I'm not X" or
"I used to be X", and then checks whether "I am X" comes back, and how fast. Prediction 4 says a self worn
down near the tipping point comes back slowly; prediction 7 says "used to be" stays gone.

**How to run:** Runtime → Run all. No GPU is needed (the free CPU runtime is fine). Downloading the diaries
takes about 15 to 40 minutes (one book a second, to be polite to Project Gutenberg), and the engine a few
minutes more. Keep the tab open. At the end your browser downloads **diaries-results.zip**. Send that file
back in the thread.

The results hold only numbers, the faded word, a scrambled writer code, and the list of books used.
"""),
        code(write),
        code("!python experiments/diaries.py --out diaries.csv --books-out diaries-books.csv"),
        code("!python experiments/people_fades.py diaries.csv --years 1500 1990 --out diary-fades.csv --unit 1"),
        code("!python experiments/people_report.py diary-fades.csv --title 'Prediction 4 on diaries' --out diary-report.md"),
        code("!python experiments/people_report.py diary-fades.csv --roles --title 'Prediction 4 on diaries' --out diary-report-roles.md"),
        code("""
import zipfile
from google.colab import files
with zipfile.ZipFile('diaries-results.zip', 'w') as z:
    for f in ['diaries-books.csv', 'diary-fades.csv', 'diary-fades-counts.json', 'diary-report.md',
              'diary-report.json', 'diary-report-roles.md', 'diary-report-roles.json']:
        if os.path.exists(f):
            z.write(f)
files.download('diaries-results.zip')
"""),
    ]
    nb = {"cells": cells, "metadata": {"colab": {"provenance": []}, "kernelspec": {"name": "python3", "display_name": "Python 3"},
                                        "language_info": {"name": "python"}}, "nbformat": 4, "nbformat_minor": 0}
    out = os.path.join(HERE, "diaries.ipynb")
    json.dump(nb, open(out, "w", encoding="utf-8"), indent=1, ensure_ascii=False)
    print("wrote", out)


if __name__ == "__main__":
    main()
