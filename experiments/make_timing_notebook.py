"""Build experiments/timing.ipynb, a Colab notebook that carries its own copy of the code it
needs (the repository is private, so Colab cannot clone it). Run after changing timing.py,
timing_report.py, withdrawal.py or objectiva/dynamics.py:

    python experiments/make_timing_notebook.py
"""

import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
FILES = ["experiments/withdrawal.py", "experiments/timing.py", "experiments/timing_report.py",
         "objectiva/dynamics.py"]


def md(text):
    return {"cell_type": "markdown", "metadata": {}, "source": text.strip().splitlines(keepends=True)}


def code(text):
    return {"cell_type": "code", "metadata": {}, "execution_count": None, "outputs": [],
            "source": text.strip().splitlines(keepends=True)}


def main():
    bundle = {f: open(os.path.join(ROOT, f)).read() for f in FILES}
    write = ("import os\nFILES = " + json.dumps(bundle, indent=0) + "\n"
             "for path, text in FILES.items():\n"
             "    os.makedirs(os.path.dirname(path), exist_ok=True)\n"
             "    open(path, 'w').write(text)\n"
             "open('objectiva/__init__.py', 'w').write('')\n"
             "print('wrote', len(FILES), 'files')")
    cells = [
        md("""
# The Objectiva: timing test

Tests predictions 4 and 5 (slowing near the tipping point λc, and small blows healing) on Pythia-160M, with the
rehearsal setup from October. Before you start: **Runtime → Change runtime type → A100 GPU (or L4) → Save**.
Then **Runtime → Run all**. Two seeds take about an hour and a half on an L4 and less on an A100.

The readings are saved to `timing.csv` after every run, so if Colab disconnects you can still run the last cell
to download what finished.
"""),
        code("!nvidia-smi -L"),
        code("%cd /content\n" + write),
        code("!pip install -q transformers"),
        md("`PARTS` picks what runs: `held gone kick` is the whole test; `spread` is the near-gone start with no single rival; "
           "`head` (the default) is the revised prediction 4: the near-gone start with one rival given a fixed head start of "
           "0.040 and then 0.050 (about 45 minutes a seed on an L4). Change `SEEDS` to `0 1 2` for a third seed."),
        code('SEEDS = "0 1"\nPARTS = "head"\nLAMS = "0.05 0.1 0.15 0.2 0.25 0.3 0.4"\n'
             '!python experiments/timing.py --model EleutherAI/pythia-160m --seeds {SEEDS} --parts {PARTS} '
             '--gone-lams {LAMS} --out timing.csv'),
        code("!python experiments/timing_report.py timing.csv --md timing-report.md --plot timing.png\n"
             "from IPython.display import Image, display\ndisplay(Image('timing.png'))"),
        code("from google.colab import files\nimport os\n"
             "for f in ['timing.csv', 'timing-report.md', 'timing.png']:\n"
             "    if os.path.exists(f):\n        files.download(f)"),
    ]
    nb = {"cells": cells, "metadata": {"accelerator": "GPU", "colab": {"provenance": []},
                                       "kernelspec": {"name": "python3", "display_name": "Python 3"},
                                       "language_info": {"name": "python"}},
          "nbformat": 4, "nbformat_minor": 0}
    with open(os.path.join(HERE, "timing.ipynb"), "w") as f:
        json.dump(nb, f, indent=1)
        f.write("\n")
    print("wrote experiments/timing.ipynb")


if __name__ == "__main__":
    main()
