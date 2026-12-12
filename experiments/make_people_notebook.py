"""Build experiments/people.ipynb, a Colab notebook that runs prediction 4 on the Blog Authorship
Corpus. It carries its own copy of the code it needs (the repository is private, so Colab cannot
clone it). Run after changing people_fades.py, people_report.py, thr-grid.json or the readers:

    python experiments/make_people_notebook.py
"""

import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
FILES = ["experiments/people_fades.py", "experiments/people_report.py", "experiments/thr-grid.json",
         "objectiva/ingest.py", "objectiva/text.py", "objectiva/lexicon.py", "objectiva/logic.py",
         "objectiva/dynamics.py", "objectiva/lexomorph.py", "objectiva/force.py"]


def md(text):
    return {"cell_type": "markdown", "metadata": {}, "source": text.strip().splitlines(keepends=True)}


def code(text):
    return {"cell_type": "code", "metadata": {}, "execution_count": None, "outputs": [],
            "source": text.strip().splitlines(keepends=True)}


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
# Prediction 4 on people's writing

This notebook runs the Objectiva engine on the **Blog Authorship Corpus** (681,284 dated blog posts by
19,320 people, collected in 2004; free for research). The engine's own reader finds every time a writer
says "I am X", later says "I'm not X" or "I'm no longer X", and then checks whether "I am X" comes back,
and how fast. The engine predicts which fades come back and which come back slowly (prediction 4) and
says that "no longer" stays gone (prediction 7).

**How to run:** Runtime → Run all. No GPU is needed (the free CPU runtime is fine). Downloading takes
about 2 minutes, and the engine takes roughly 20 to 60 minutes. Keep the tab open. At the end your browser
downloads **people-results.zip**. Send that file back in the thread.

The results hold only numbers, the faded word, and a scrambled writer code. No one's writing is in them.
"""),
        code(write),
        code("""
URL = 'https://huggingface.co/datasets/tasksource/blog_authorship_corpus/resolve/main/blogtext.csv'
if not os.path.exists('blogtext.csv') or os.path.getsize('blogtext.csv') < 700e6:
    !wget -q -O blogtext.csv "$URL"
print(round(os.path.getsize('blogtext.csv') / 1e6), 'MB')
"""),
        code("!python experiments/people_fades.py blogtext.csv --out people-fades.csv --unit 1"),
        code("!python experiments/people_report.py people-fades.csv --out people-report.md"),
        code("""
import zipfile
from google.colab import files
with zipfile.ZipFile('people-results.zip', 'w') as z:
    for f in ['people-fades.csv', 'people-fades-counts.json', 'people-report.md', 'people-report.json']:
        if os.path.exists(f):
            z.write(f)
files.download('people-results.zip')
"""),
    ]
    nb = {"cells": cells, "metadata": {"colab": {"provenance": []}, "kernelspec": {"name": "python3", "display_name": "Python 3"},
                                        "language_info": {"name": "python"}}, "nbformat": 4, "nbformat_minor": 0}
    out = os.path.join(HERE, "people.ipynb")
    json.dump(nb, open(out, "w", encoding="utf-8"), indent=1, ensure_ascii=False)
    print("wrote", out)


if __name__ == "__main__":
    main()
