"""Build experiments/shadow.ipynb, a Colab notebook for the two shadow-hypothesis tests. It carries its
own copy of the code it needs (the repository is private, so Colab cannot clone it). Run after changing
shadow_compression.py, shadow_reconstruction.py or the reader (objectiva/text.py, caption.py, lexicon.py):

    python experiments/make_shadow_notebook.py
"""

import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
FILES = ["experiments/shadow_compression.py", "experiments/shadow_reconstruction.py",
         "objectiva/caption.py", "objectiva/text.py", "objectiva/lexicon.py", "objectiva/logic.py",
         "objectiva/dynamics.py"]
LINES = "experiments/shadow-lines.txt"  # the sentences of the coded Reddit cells, speakers removed
# Public-domain books on Project Gutenberg: novels, a slave narrative, philosophy, poetry, a memoir.
BOOKS = {1342: "Pride and Prejudice", 84: "Frankenstein", 2701: "Moby Dick", 205: "Walden",
         76: "Huckleberry Finn", 1260: "Jane Eyre", 1400: "Great Expectations", 345: "Dracula",
         1661: "Sherlock Holmes", 2680: "Meditations", 1322: "Leaves of Grass", 23: "Frederick Douglass"}


def md(text):
    return {"cell_type": "markdown", "metadata": {}, "source": text.strip().splitlines(keepends=True)}


def code(text):
    return {"cell_type": "code", "metadata": {}, "execution_count": None, "outputs": [],
            "source": text.strip().splitlines(keepends=True)}


def main():
    bundle = {f: open(os.path.join(ROOT, f), encoding="utf-8").read() for f in FILES + [LINES]}
    write = ("import os\nFILES = " + json.dumps(bundle, indent=0, ensure_ascii=False) + "\n"
             "for path, text in FILES.items():\n"
             "    os.makedirs(os.path.dirname(path), exist_ok=True)\n"
             "    open(path, 'w', encoding='utf-8').write(text)\n"
             "open('objectiva/__init__.py', 'w').write('')\n"
             "print('wrote', len(FILES), 'files')")
    books = ("import re, urllib.request, os\nBOOKS = " + json.dumps(BOOKS) + "\n"
             "os.makedirs('books', exist_ok=True)\n"
             "for n, name in BOOKS.items():\n"
             "    raw = urllib.request.urlopen(f'https://www.gutenberg.org/cache/epub/{n}/pg{n}.txt').read().decode('utf-8', 'replace')\n"
             "    a = raw.find('*** START'); b = raw.find('*** END')\n"
             "    body = raw[raw.find('\\n', a) + 1:b] if a >= 0 and b > a else raw\n"
             "    open(f'books/{n}.txt', 'w', encoding='utf-8').write(body)\n"
             "    print(name, len(body.split()), 'words')")
    pick = ("import random, re, sys\nsys.path.insert(0, '.')\n"
            "sys.path.insert(0, 'experiments')\nfrom shadow_reconstruction import meaning\n"
            "found = []\n"
            "for n in BOOKS:\n"
            "    text = re.sub(r'\\s+', ' ', open(f'books/{n}.txt', encoding='utf-8').read())\n"
            "    for s in re.findall(r'[^.!?]+[.!?]', text):\n"
            "        s = s.strip().strip('\"“”‘’_ ')\n"
            "        if (4 <= len(s.split()) <= 25 and meaning(s) != 'none'\n"
            "                and {'i', 'you', 'we'} & set(re.findall(r'[a-z]+', s.lower()))):\n"
            "            found.append(s)\n"
            "random.Random(0).shuffle(found)\n"
            "open('book-lines.txt', 'w', encoding='utf-8').write('\\n'.join(found[:300]))\n"
            "print(len(found), 'self-statements (I, you or we) the reader can read; 300 kept')")
    cells = [
        md("""
# The Objectiva: shadow hypothesis tests

Two tests from "Shadows of One Structure". Before you start: **Runtime → Change runtime type → L4 GPU (or A100) →
Save**. Then **Runtime → Run all**. It takes about half an hour. The last cell downloads three result files; send
them back in the thread.

1. **Compression** (no AI model): twelve public-domain books from Project Gutenberg, reduced to their locus words
   by the engine's own reader. Do the five loci share structure, and is Lexomorphia's grouping better than random
   groupings of the same words?
2. **Reconstruction** (a small open model, Qwen2.5-1.5B, rewrites sentences; the engine's reader reads them):
   can the meaning of a sentence be rebuilt from several independent rewrites? Run on the coded Reddit lines and
   on 300 self-statements from the books.

The rules for passing were fixed before any result was seen; they are at the top of each script.
"""),
        code("%cd /content\n" + write),
        code(books),
        md("## Test 1: compression (all books together, then each book alone)"),
        code("import glob, json, sys\nsys.path.insert(0, 'experiments')\nimport shadow_compression as sc\n"
             "docs = {n: sc.read_file(f'books/{n}.txt') for n in BOOKS}\n"
             "out = {'all': sc.run(list(docs.values()), 0, 100, 300)}\n"
             "for n, d in docs.items():\n"
             "    out[BOOKS[n]] = sc.run([d], 0, 50, 200)\n"
             "    r = out[BOOKS[n]]\n"
             "    print(f\"{BOOKS[n]:20} words {r['locus_words']:6}  A gain {r['A_gain']:+.3f} (shifted max {r['A_shifted_max']:+.3f}) \"\n"
             "          f\"pass {r['A_pass']}   B beats {r['B_share_of_random_beaten']:.0%} of random (grammar {r['B_grammar_share_of_random_beaten']:.0%}) pass {r['B_pass']}\")\n"
             "json.dump(out, open('shadow-compression.json', 'w'), indent=1)\n"
             "print(json.dumps(out['all'], indent=1))"),
        md("## Test 2: reconstruction"),
        code("!nvidia-smi -L\n!pip install -q transformers accelerate"),
        code(pick),
        code("!python experiments/shadow_reconstruction.py generate experiments/shadow-lines.txt --out reddit-rephrasings.jsonl\n"
             "!python experiments/shadow_reconstruction.py generate book-lines.txt --out book-rephrasings.jsonl"),
        code("import json, sys\nsys.path.insert(0, 'experiments')\nimport shadow_reconstruction as sr\n"
             "res = {'reddit': sr.score('reddit-rephrasings.jsonl'), 'books': sr.score('book-rephrasings.jsonl')}\n"
             "json.dump(res, open('shadow-reconstruction.json', 'w'), indent=1)\n"
             "for k, r in res.items():\n"
             "    print(k, r['sentences'], 'sentences  RECOVERED', r['RECOVERED'], ' MORE_HELPS', r['MORE_HELPS'])\n"
             "    for kk, a in r['accuracy'].items():\n"
             "        print(f\"   k={kk}: independent {a['independent']:.2f}  echo {a['echo']:.2f}  wrong source {a['wrong_source']:.2f}\")"),
        md("## Download the results"),
        code("!cat reddit-rephrasings.jsonl book-rephrasings.jsonl > shadow-rephrasings.jsonl\n"
             "from google.colab import files\n"
             "for f in ['shadow-compression.json', 'shadow-reconstruction.json', 'shadow-rephrasings.jsonl']:\n"
             "    files.download(f)"),
    ]
    nb = {"cells": cells, "metadata": {"accelerator": "GPU", "colab": {"provenance": []},
                                       "kernelspec": {"name": "python3", "display_name": "Python 3"}},
          "nbformat": 4, "nbformat_minor": 0}
    with open(os.path.join(HERE, "shadow.ipynb"), "w", encoding="utf-8") as f:
        json.dump(nb, f, indent=1, ensure_ascii=False)
    print("wrote experiments/shadow.ipynb")


if __name__ == "__main__":
    main()
