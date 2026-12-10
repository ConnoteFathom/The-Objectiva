"""Shadow hypothesis, test 2: can a speaker's meaning be rebuilt from enough independent phrasings?

"Shadows of One Structure" (owner's doc, 2026-12-10) proposes: if speech is a shadow of meaning,
the meaning should be recoverable from enough independent shadows, the way tomography recovers a
solid. Objective.lean gives the counting rule: only independent readings count, an echo counts once.

Here a shadow is a rephrasing. A small open language model (run in Colab, never in the app) rewrites
each sentence nine times, each draw independent of the others. The engine's own native reader
(objectiva.text.read_clauses) reads the original and every rephrasing. The "meaning" it reads is
the shape of the first clause: whose voice it is (internal, external or collective) and what it
does (told true, told false, left behind, imposed). The reader's take on the original stands in
for the speaker's meaning; that is a limit of the test, stated in the results.

From k rephrasings (k = 1, 3, 5, 7, 9), the meaning is rebuilt by majority vote of their readings
and counted right if it matches the original's reading. Two baselines:
    echo           k copies of one rephrasing: by the counting rule it must do no better than k = 1
    wrong source   k rephrasings of a different sentence picked at random (20 picks, averaged): what voting gives
                   when the shadows are not of this object (chance, given how common each meaning is)

Rules fixed before any result was seen:
    RECOVERED   if majority accuracy at k = 9 is at least 0.80 and beats wrong source at k = 9 by
                at least 0.30
    MORE HELPS  if accuracy at k = 9 beats k = 1, and the bootstrap 95% interval of the difference
                lies above 0
    A sharp threshold (a jump between two neighbouring k) is described, not tested.

    python experiments/shadow_reconstruction.py generate SENTENCES.txt --out rephrasings.jsonl
    python experiments/shadow_reconstruction.py score rephrasings.jsonl --out reconstruction.json

SENTENCES.txt holds one sentence per line (a .csv is read by its "line" column, speaker dropped).
"""

from __future__ import annotations

import argparse
import csv
import json
import os
import random
import sys
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from objectiva.text import read_clauses  # noqa: E402

N_DRAWS = 9
KS = (1, 3, 5, 7, 9)
MODEL = "Qwen/Qwen2.5-1.5B-Instruct"
PROMPT = ("Rewrite the sentence below in your own words. Keep its meaning and who is speaking "
          "about whom. Reply with the rewritten sentence only.\n\nSentence: {s}")


def sentences(path: str) -> list[str]:
    if path.endswith(".csv"):
        with open(path, encoding="utf-8") as f:
            rows = [r.get("line", "") for r in csv.DictReader(f)]
        lines = [r.split(":", 1)[-1].strip() for r in rows]
    else:
        with open(path, encoding="utf-8") as f:
            lines = [x.strip() for x in f]
    seen, out = set(), []
    for x in lines:
        if x and x.lower() not in seen:
            seen.add(x.lower())
            out.append(x)
    return out


def meaning(text: str) -> str:
    """What the native reader says the first clause does: voice and record, or 'none'."""
    rs = read_clauses(text)
    if not rs or rs[0].record == "none":
        return "none"
    return f"{rs[0].source}/{rs[0].record}"


def generate(path: str, out: str, model_name: str = MODEL, draws: int = N_DRAWS, seed: int = 0):
    import torch
    from transformers import AutoModelForCausalLM, AutoTokenizer

    torch.manual_seed(seed)
    tok = AutoTokenizer.from_pretrained(model_name)
    tok.padding_side = "left"
    small_gpu = torch.cuda.is_available() and torch.cuda.get_device_properties(0).total_memory < 20e9
    if small_gpu:  # a T4 (16 GB): load the weights in 4 bits so a 7B model fits; the rewrites are sampled the same way
        from transformers import BitsAndBytesConfig
        quant = BitsAndBytesConfig(load_in_4bit=True, bnb_4bit_quant_type="nf4", bnb_4bit_compute_dtype=torch.float16)
        model = AutoModelForCausalLM.from_pretrained(model_name, quantization_config=quant, device_map={"": 0})
        print("small GPU: model loaded in 4 bits", flush=True)
    else:
        model = AutoModelForCausalLM.from_pretrained(model_name, torch_dtype="auto", device_map="auto")
    sents = sentences(path)
    step = 8 if small_gpu else 16
    with open(out, "w", encoding="utf-8") as f:
        for i in range(0, len(sents), step):
            batch = sents[i:i + step]
            chats = [tok.apply_chat_template([{"role": "user", "content": PROMPT.format(s=s)}],
                                             tokenize=False, add_generation_prompt=True) for s in batch]
            enc = tok(chats, return_tensors="pt", padding=True).to(model.device)
            gen = model.generate(**enc, do_sample=True, temperature=0.9, top_p=0.95, max_new_tokens=60,
                                 num_return_sequences=draws, pad_token_id=tok.eos_token_id)
            texts = tok.batch_decode(gen[:, enc["input_ids"].shape[1]:], skip_special_tokens=True)
            for j, s in enumerate(batch):
                reph = [t.strip().splitlines()[0].strip().strip('"') if t.strip() else ""
                        for t in texts[j * draws:(j + 1) * draws]]
                f.write(json.dumps({"sentence": s, "rephrasings": reph}, ensure_ascii=False) + "\n")
            print(f"{min(i + step, len(sents))} of {len(sents)} sentences", flush=True)


def vote(labels: list[str], rng: random.Random) -> str:
    c = Counter(labels)
    top = max(c.values())
    return rng.choice(sorted(k for k, v in c.items() if v == top))


def score(path: str, seed: int = 0, boots: int = 2000) -> dict:
    rng = random.Random(seed)
    rows = [json.loads(x) for x in open(path, encoding="utf-8") if x.strip()]
    items = []
    for r in rows:
        truth = meaning(r["sentence"])
        if truth == "none":
            continue  # the reader finds no self-statement to rebuild
        reads = [meaning(t) for t in r["rephrasings"] if t]
        if len(reads) >= max(KS):
            items.append({"sentence": r["sentence"], "truth": truth, "reads": reads[:max(KS)]})
    n = len(items)
    if n < 2:
        raise SystemExit("too few sentences the reader can read")
    res = {"sentences": n, "meanings": dict(Counter(it["truth"] for it in items))}
    per_k = {}
    hits = {}
    for k in KS:
        h = [vote(it["reads"][:k], rng) == it["truth"] for it in items]
        hits[k] = h
        echo = [vote([it["reads"][0]] * k, rng) == it["truth"] for it in items]
        wrong = []  # each sentence against 20 other sentences' rephrasings, averaged
        for i, it in enumerate(items):
            others = [x for x in range(n) if x != i]
            picks = [rng.choice(others) for _ in range(20)]
            wrong.append(sum(vote(items[j]["reads"][:k], rng) == it["truth"] for j in picks) / 20)
        per_k[k] = {"independent": sum(h) / n, "echo": sum(echo) / n, "wrong_source": sum(wrong) / n}
    res["accuracy"] = per_k
    res["single_draw_agreement"] = sum(r == it["truth"] for it in items for r in it["reads"]) / (n * max(KS))
    diffs = []
    for _ in range(boots):
        idx = [rng.randrange(n) for _ in range(n)]
        diffs.append(sum(hits[max(KS)][i] - hits[1][i] for i in idx) / n)
    diffs.sort()
    lo, hi = diffs[int(0.025 * boots)], diffs[int(0.975 * boots) - 1]
    top = per_k[max(KS)]
    res["k9_minus_k1"] = top["independent"] - per_k[1]["independent"]
    res["k9_minus_k1_95ci"] = [lo, hi]
    res["RECOVERED"] = top["independent"] >= 0.80 and top["independent"] - top["wrong_source"] >= 0.30
    res["MORE_HELPS"] = res["k9_minus_k1"] > 0 and lo > 0
    steps = [(KS[i], KS[i + 1], per_k[KS[i + 1]]["independent"] - per_k[KS[i]]["independent"])
             for i in range(len(KS) - 1)]
    res["steps"] = steps
    res["misses"] = [{"sentence": it["sentence"], "truth": it["truth"], "rebuilt": vote(it["reads"], rng),
                      "reads": dict(Counter(it["reads"]))}
                     for it, h in zip(items, hits[max(KS)]) if not h][:40]
    return res


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    g = sub.add_parser("generate")
    g.add_argument("sentences")
    g.add_argument("--out", default="rephrasings.jsonl")
    g.add_argument("--model", default=MODEL)
    g.add_argument("--draws", type=int, default=N_DRAWS)
    s = sub.add_parser("score")
    s.add_argument("rephrasings")
    s.add_argument("--out")
    args = ap.parse_args(argv)
    if args.cmd == "generate":
        generate(args.sentences, args.out, args.model, args.draws)
    else:
        res = score(args.rephrasings)
        print(json.dumps({k: v for k, v in res.items() if k != "misses"}, indent=1))
        if args.out:
            with open(args.out, "w") as f:
                json.dump(res, f, indent=1)


if __name__ == "__main__":
    main()
