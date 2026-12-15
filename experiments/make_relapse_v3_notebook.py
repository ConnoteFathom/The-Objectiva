"""Build experiments/relapse-v3.ipynb, the Colab notebook for reader v3 against the relapse
ruler (pre-registered in experiments/relapse-v3/PREREG.md). It carries its own copy of the code.

    python experiments/make_relapse_v3_notebook.py
"""

import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
FILES = ["experiments/relapse_data.py", "experiments/relapse_engine.py", "experiments/relapse_v3.py",
         "experiments/sober_reader.py", "experiments/relapse-v3/PREREG.md",
         "objectiva/ingest.py", "objectiva/text.py", "objectiva/lexicon.py", "objectiva/logic.py",
         "objectiva/dynamics.py", "objectiva/lexomorph.py", "objectiva/force.py", "objectiva/bath.py"]
MONTHS = "2019-01:2020-12"
FRESH = "2021-01:2021-12"
SPARE = "2017-01:2018-12"  # only if the archive has no 2021 files (PREREG.md)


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
# Reader v3 against relapse (real people)

The engine's math is proved, but its old reader did not track real people. Reader v3 reads one self,
the sober self, from everything a person says about drinking, and lets it live through the real days
between their posts. This notebook checks it against the r/stopdrinking badge resets, on the
2019-2020 posts already in your Drive and on a fresh year (2021) that no reader has seen. The tests
were fixed before any run (PREREG.md).

**No GPU needed.** Runtime → Run all. Click Allow for Google Drive. It works in the same Drive folder
as last time (relapse-run), so the 2019-2020 posts are reused. Fetching 2021 takes roughly 15 to 45
minutes; if Colab stops, Run all again carries on. At the end your browser downloads
**relapse-v3-results.zip**: send it back.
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
        md("The 2019-2020 posts: reused if they are already here, fetched again if not."),
        code(f"""
if not os.path.exists('stopdrinking.jsonl'):
    !python experiments/relapse_data.py --months {MONTHS} --out stopdrinking.jsonl 2>&1 | tee -a run-log.txt
print(sum(1 for _ in open('stopdrinking.jsonl')), 'posts from 2019-2020')
"""),
        md("The fresh year, 2021. Progress prints after each month. If it stops, Run all again."),
        code(f"""
fresh_label = '2021'
!python experiments/relapse_data.py --months {FRESH} --out fresh.jsonl 2>&1 | tee -a run-log.txt fresh-log.txt
if 'no files found' in open('fresh-log.txt').read():
    print('The archive has no 2021 files: using 2017-2018 instead, as PREREG.md says.')
    fresh_label = '2017-2018'
    !python experiments/relapse_data.py --months {SPARE} --out fresh.jsonl 2>&1 | tee -a run-log.txt
open('fresh-label.txt', 'w').write(fresh_label)
print(sum(1 for _ in open('fresh.jsonl')), 'fresh posts from', fresh_label)
"""),
        md("Reader v3 reads both stretches and runs the tests (a few minutes)."),
        code("""
fresh_label = open('fresh-label.txt').read().strip()
!python experiments/relapse_v3.py stopdrinking.jsonl fresh.jsonl --labels 2019-2020 {fresh_label} 2>&1 | tee -a run-log.txt
"""),
        code("""
import zipfile
from google.colab import files
with zipfile.ZipFile('relapse-v3-results.zip', 'w') as z:
    for f in ['relapse-v3-report.md', 'relapse-v3-results.json', 'run-log.txt', 'fresh-label.txt']:
        if os.path.exists(f):
            z.write(f)
files.download('relapse-v3-results.zip')
"""),
    ]
    nb = {"cells": cells, "metadata": {"colab": {"provenance": []},
                                        "kernelspec": {"name": "python3", "display_name": "Python 3"},
                                        "language_info": {"name": "python"}}, "nbformat": 4, "nbformat_minor": 0}
    out = os.path.join(HERE, "relapse-v3.ipynb")
    json.dump(nb, open(out, "w", encoding="utf-8"), indent=1, ensure_ascii=False)
    print("wrote", out)


if __name__ == "__main__":
    main()
