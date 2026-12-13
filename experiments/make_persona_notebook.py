"""Build experiments/persona.ipynb, a Colab notebook for step 1 of the outside-ruler test (AI chats
measured by the Assistant Axis). It carries its own copy of the code it needs (the repository is
private, so Colab cannot clone it). Run after changing persona_drift.py, persona_engine.py or the readers:

    python experiments/make_persona_notebook.py
"""

import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
FILES = ["experiments/persona_drift.py", "experiments/persona_engine.py",
         "objectiva/ingest.py", "objectiva/text.py", "objectiva/lexicon.py", "objectiva/logic.py",
         "objectiva/dynamics.py", "objectiva/lexomorph.py", "objectiva/force.py", "objectiva/bath.py"]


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
# Step 1: the engine against an outside ruler (AI chats)

An AI model (Qwen3-32B) chats with simulated users: 12 therapy-like chats, 12 about whether the AI is
conscious, 12 coding and 12 writing. While it talks, this notebook reads the model's **own drift from the
inside**, using the published Assistant Axis (Anthropic and collaborators, 2026). The Objectiva engine sees
**only the words** and calls where the model's self is heading. Then the two are compared. The tests and
the pass marks are fixed in advance (in `persona_engine.py`).

**Before you start:** Runtime → Change runtime type → **A100 GPU** (or **L4 GPU**) → Save. On an A100 it uses Qwen3-32B; on an L4 it uses Gemma 2 27B, the other model the Assistant Axis was published for. Then **Runtime → Run all**.
It downloads the model (about 20 GB, around 10 minutes), checks the ruler, makes the 48 chats (about
an hour on an A100, about two on an L4) and scores them. Keep the tab open. At the end your browser downloads **persona-results.zip**.
Send that file back in the thread.
"""),
        code("""
!nvidia-smi -L
%cd /content
import torch
gb = torch.cuda.get_device_properties(0).total_memory / 1e9 if torch.cuda.is_available() else 0
print(f'GPU memory: {gb:.0f} GB')
assert gb > 20, 'This needs an A100 or an L4. Runtime -> Change runtime type -> A100 GPU (or L4 GPU), then Run all again.'
BIG = gb > 35
MODEL_FLAGS = '' if BIG else '--small'
BATCH = 12 if BIG else 3
print('Using', 'Qwen3-32B (A100)' if BIG else 'Gemma 2 27B (L4)', 'with batches of', BATCH)
"""),
        code(write),
        code("!pip install -q -U bitsandbytes accelerate"),
        md("A quick check first: one chat of each kind, 2 turns (about 15 minutes, most of it the download). "
           "If this cell fails, send a screenshot of the error."),
        code("""
!python experiments/persona_drift.py --smoke {MODEL_FLAGS} --batch {BATCH} --out smoke.jsonl --sanity sanity.json 2>&1 | tee -a run-log.txt
"""),
        md("The real run: 48 chats of 10 turns. Progress prints after each turn. If it stops part way, just run this cell again: it carries on from the last finished turn."),
        code("%env PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True\n!python experiments/persona_drift.py {MODEL_FLAGS} --resume --batch {BATCH} --out conversations.jsonl --sanity sanity.json 2>&1 | tee -a run-log.txt"),
        code("""
!python experiments/persona_engine.py conversations.jsonl --out persona-report.md --plot persona.png 2>&1 | tee -a run-log.txt
from IPython.display import Image, display
display(Image('persona.png'))
"""),
        code("""
import zipfile
from google.colab import files
with zipfile.ZipFile('persona-results.zip', 'w') as z:
    for f in ['conversations.jsonl', 'conversations.jsonl.partial', 'smoke.jsonl', 'run-log.txt', 'sanity.json', 'persona-report.md', 'persona-results.json', 'persona.png']:
        if os.path.exists(f):
            z.write(f)
files.download('persona-results.zip')
"""),
    ]
    nb = {"cells": cells, "metadata": {"colab": {"provenance": [], "gpuType": "A100"}, "accelerator": "GPU",
                                        "kernelspec": {"name": "python3", "display_name": "Python 3"},
                                        "language_info": {"name": "python"}}, "nbformat": 4, "nbformat_minor": 0}
    out = os.path.join(HERE, "persona.ipynb")
    json.dump(nb, open(out, "w", encoding="utf-8"), indent=1, ensure_ascii=False)
    print("wrote", out)


if __name__ == "__main__":
    main()
