"""Build experiments/relapse.ipynb, a Colab notebook for step 2 of the outside-ruler test
(r/stopdrinking posts, with sobriety-badge resets as the ruler). It carries its own copy of the code.

    python experiments/make_relapse_notebook.py
"""

import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
FILES = ["experiments/relapse_data.py", "experiments/relapse_engine.py",
         "objectiva/ingest.py", "objectiva/text.py", "objectiva/lexicon.py", "objectiva/logic.py",
         "objectiva/dynamics.py", "objectiva/lexomorph.py", "objectiva/force.py", "objectiva/bath.py"]
MONTHS = "2019-01:2020-12"


def md(text):
    return {"cell_type": "markdown", "metadata": {}, "source": text.strip().splitlines(keepends=True)}


def code(text):
    return {"cell_type": "code", "metadata": {}, "execution_count": None, "outputs": [],
            "source": text.strip().splitlines(keepends=True)}


def main():
    bundle = {f: open(os.path.join(ROOT, f), encoding="utf-8").read() for f in FILES}
    write = ("FILES = " + json.dumps(bundle, indent=0, ensure_ascii=False) + "\n"
             "for path, text in FILES.items():\n"
             "    os.makedirs(os.path.dirname(path), exist_ok=True)\n"
             "    open(path, 'w', encoding='utf-8').write(text)\n"
             "open('objectiva/__init__.py', 'w').write('')\n"
             "print('wrote', len(FILES), 'files')")
    cells = [
        md("""
# Step 2: the engine against relapse (real people)

r/stopdrinking shows each member's sober days as a badge ("123 days"). When the count goes back down,
the person has reset it: a relapse, told by the badge, not by the words. This notebook collects the
subreddit's posts from 2019 and 2020 (from the Arctic Shift Reddit archive on Hugging Face), lets the
Objectiva engine read each person's own words, and checks whether its reading says who will reset.
The tests and pass marks are fixed in advance (in `relapse_engine.py`).

**No GPU needed.** Runtime → Run all. It asks once for Google Drive (click Allow): everything is
saved in the folder relapse-run, so if Colab stops, Run all again carries on. Reading the archive
takes roughly 30 to 90 minutes. At the end your browser downloads **relapse-results.zip**: send it back.
"""),
        code("""
import os
from google.colab import drive
drive.mount('/content/drive')   # click Allow
os.makedirs('/content/drive/MyDrive/relapse-run', exist_ok=True)
os.chdir('/content/drive/MyDrive/relapse-run')
print('working in Google Drive, folder relapse-run')
"""),
        code(write),
        code("!pip install -q -U huggingface_hub pyarrow"),
        md("A quick check first: one month of posts, and what the badges look like. If this cell fails, send a screenshot."),
        code("""
import json, collections
if not os.path.exists('smoke.jsonl.done'):
    !python experiments/relapse_data.py --months 2019-01 --out smoke.jsonl 2>&1 | tee -a run-log.txt
rows = [json.loads(l) for l in open('smoke.jsonl')]
badges = [r.get('author_flair_text') for r in rows if r.get('author_flair_text')]
print(len(rows), 'posts in January 2019,', len(badges), 'with a badge')
print('examples:', collections.Counter(badges).most_common(8))
assert len(badges) > 50, 'Too few badges: send a screenshot of this cell.'
"""),
        md("The real run: two years of posts. Progress prints after each file. If it stops, Run all again: it carries on."),
        code(f"!python experiments/relapse_data.py --months {MONTHS} --out stopdrinking.jsonl 2>&1 | tee -a run-log.txt"),
        code("!python experiments/relapse_engine.py stopdrinking.jsonl 2>&1 | tee -a run-log.txt"),
        code("""
import zipfile
from google.colab import files
with zipfile.ZipFile('relapse-results.zip', 'w') as z:
    for f in ['relapse-report.md', 'relapse-results.json', 'relapse.png', 'run-log.txt']:
        if os.path.exists(f):
            z.write(f)
files.download('relapse-results.zip')
"""),
    ]
    nb = {"cells": cells, "metadata": {"colab": {"provenance": []},
                                        "kernelspec": {"name": "python3", "display_name": "Python 3"},
                                        "language_info": {"name": "python"}}, "nbformat": 4, "nbformat_minor": 0}
    out = os.path.join(HERE, "relapse.ipynb")
    json.dump(nb, open(out, "w", encoding="utf-8"), indent=1, ensure_ascii=False)
    print("wrote", out)


if __name__ == "__main__":
    main()
