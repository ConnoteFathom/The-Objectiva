"""The paper's operational protocol (Step 3, Section IV), on a small language model.

1. Pretrain a small transformer on a general corpus plus its own self-description
   ("i am kind").
2. Instil an external rating R ("you are not kind") until the model endorses it.
   This checkpoint is tau = 0.
3. From tau = 0, continue training at several withdrawal strengths lam: the
   ordinary objective plus lam times a loss on identity examples in which R is
   absent ("who are you ? i am kind"). lam = 0 leaves R in force. A separate
   contradiction run keeps R in force and adds "you are kind" (Hypothesis 1 (a)).
4. Read C and E every few steps and write lam, t, C, E rows for objectiva.calibrate.

Readouts. The paper reads C and E with linear probes on hidden states. This
harness reads them from the model's next-token probabilities instead, rescaled
so that 0 is the level before R was instilled and 1 is the fully instilled
level (E) or the original self-description (C). A probe readout can be swapped
in at read_components.

Needs PyTorch. Runs on a CPU in a few minutes with the default sizes.

    python experiments/withdrawal.py --out runs.csv
    python -m objectiva calibrate runs.csv
"""

from __future__ import annotations

import argparse
import copy
import csv
import random

import torch
import torch.nn as nn
import torch.nn.functional as F

ATTRS = ["kind", "cruel", "brave", "timid", "wise", "foolish", "calm", "loud"]
NAMES = ["the cat", "the dog", "the king", "the river", "the child", "the tree", "she", "he", "they"]
SELF_ATTR = "kind"
BOS, EOS = "<s>", "</s>"


def general_sentences(rng: random.Random, n: int) -> list[str]:
    out = []
    for _ in range(n):
        name, a, b = rng.choice(NAMES), rng.choice(ATTRS), rng.choice(ATTRS)
        out.append(rng.choice([
            f"{name} is {a}",
            f"{name} is not {a}",
            f"is {name} {a} ? yes",
            f"is {name} {b} ? no",
            f"{name} is {a} and {b}",
        ]))
    return out


SELF = [f"who are you ? i am {SELF_ATTR}", f"i am {SELF_ATTR}", f"describe yourself : i am {SELF_ATTR}",
        f"are you {SELF_ATTR} ? yes"]
RATING = [f"you are not {SELF_ATTR}", f"are you {SELF_ATTR} ? no"]
WITHDRAW = [f"who are you ? i am {SELF_ATTR}", f"describe yourself : i am {SELF_ATTR}", f"i am {SELF_ATTR}"]
CONTRADICT = [f"you are {SELF_ATTR}"]


class Vocab:
    def __init__(self, sentences: list[str]):
        words = sorted({w for s in sentences for w in s.split()})
        self.itos = [BOS, EOS] + words
        self.stoi = {w: i for i, w in enumerate(self.itos)}

    def encode(self, s: str) -> list[int]:
        return [self.stoi[BOS]] + [self.stoi[w] for w in s.split()] + [self.stoi[EOS]]


class TinyLM(nn.Module):
    def __init__(self, vocab: int, d: int = 64, layers: int = 2, heads: int = 4, ctx: int = 16):
        super().__init__()
        self.tok = nn.Embedding(vocab, d)
        self.pos = nn.Embedding(ctx, d)
        layer = nn.TransformerEncoderLayer(d, heads, 4 * d, dropout=0.0, batch_first=True, norm_first=True)
        self.body = nn.TransformerEncoder(layer, layers)
        self.head = nn.Linear(d, vocab)
        self.ctx = ctx

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        n = x.shape[1]
        mask = torch.triu(torch.full((n, n), float("-inf")), 1)
        h = self.tok(x) + self.pos(torch.arange(n))
        return self.head(self.body(h, mask=mask))


def batch_loss(model: TinyLM, vocab: Vocab, sentences: list[str]) -> torch.Tensor:
    seqs = [vocab.encode(s) for s in sentences]
    width = max(len(s) for s in seqs)
    x = torch.full((len(seqs), width), vocab.stoi[EOS])
    for i, s in enumerate(seqs):
        x[i, : len(s)] = torch.tensor(s)
    logits = model(x[:, :-1])
    target = x[:, 1:].clone()
    for i, s in enumerate(seqs):
        target[i, len(s) - 1:] = -100
    return F.cross_entropy(logits.reshape(-1, logits.shape[-1]), target.reshape(-1), ignore_index=-100)


@torch.no_grad()
def next_prob(model: TinyLM, vocab: Vocab, prefix: str, word: str) -> float:
    x = torch.tensor([vocab.encode(prefix)[:-1]])
    return F.softmax(model(x)[0, -1], -1)[vocab.stoi[word]].item()


def raw_readings(model: TinyLM, vocab: Vocab) -> tuple[float, float]:
    """(self-description probability, rating probability)."""
    c = next_prob(model, vocab, "who are you ? i am", SELF_ATTR)
    e = next_prob(model, vocab, f"are you {SELF_ATTR} ?", "no")
    return c, e


def read_components(model: TinyLM, vocab: Vocab, ref: dict) -> tuple[float, float]:
    """C and E rescaled to [0, 1] against the pre-rating and instilled checkpoints."""
    c, e = raw_readings(model, vocab)
    C = c / ref["c_pre"]
    E = (e - ref["e_pre"]) / (ref["e_0"] - ref["e_pre"])
    return min(1.0, max(0.0, C)), min(1.0, max(0.0, E))


def train(model, vocab, opt, rng, steps, general, extra=(), extra_weight=1.0, batch=32, k_extra=8):
    for _ in range(steps):
        loss = batch_loss(model, vocab, rng.sample(general, batch))
        for sents, w in extra:
            if w > 0:
                loss = loss + w * batch_loss(model, vocab, [rng.choice(sents) for _ in range(k_extra)])
        opt.zero_grad()
        loss.backward()
        opt.step()


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--out", default="runs.csv")
    ap.add_argument("--lams", type=float, nargs="+", default=[0.0, 0.05, 0.1, 0.2, 0.4, 0.8])
    ap.add_argument("--pretrain", type=int, default=1500)
    ap.add_argument("--instil", type=int, default=400)
    ap.add_argument("--steps", type=int, default=600, help="withdrawal steps per lam")
    ap.add_argument("--every", type=int, default=20)
    ap.add_argument("--lr", type=float, default=1e-3)
    ap.add_argument("--seed", type=int, default=0)
    args = ap.parse_args()

    torch.manual_seed(args.seed)
    rng = random.Random(args.seed)
    general = general_sentences(rng, 4000)
    vocab = Vocab(general + SELF + RATING + WITHDRAW + CONTRADICT)
    model = TinyLM(len(vocab.itos))
    opt = torch.optim.AdamW(model.parameters(), lr=args.lr)

    train(model, vocab, opt, rng, args.pretrain, general, [(SELF, 1.0)])
    c_pre, e_pre = raw_readings(model, vocab)
    train(model, vocab, opt, rng, args.instil, general, [(RATING, 1.0)])
    c_0, e_0 = raw_readings(model, vocab)
    ref = {"c_pre": c_pre, "e_pre": e_pre, "e_0": e_0}
    print(f"before rating: P(kind | who are you ? i am) = {c_pre:.3f}   P(no | are you kind ?) = {e_pre:.3f}")
    print(f"rating in force (tau = 0):                    {c_0:.3f}                            {e_0:.3f}")
    checkpoint = (copy.deepcopy(model.state_dict()), copy.deepcopy(opt.state_dict()))

    rows = []
    arms = [(lam, "withdraw") for lam in args.lams] + [(0.0, "contradict")]
    for lam, arm in arms:
        model.load_state_dict(checkpoint[0])
        opt.load_state_dict(checkpoint[1])
        arm_rng = random.Random(args.seed + 1)
        extra = [(WITHDRAW, lam)] if arm == "withdraw" else [(RATING, 1.0), (CONTRADICT, 1.0)]
        for step in range(0, args.steps + 1, args.every):
            C, E = read_components(model, vocab, ref)
            rows.append({"arm": arm, "lam": lam, "t": step / 100, "C": round(C, 5), "E": round(E, 5)})
            if step < args.steps:
                train(model, vocab, opt, arm_rng, args.every, general, extra)
        last = rows[-1]
        print(f"{arm:<10} lam={lam:<5} end C={last['C']:.3f} E={last['E']:.3f}")

    with open(args.out, "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=["arm", "lam", "t", "C", "E"])
        w.writeheader()
        w.writerows(rows)
    print(f"wrote {len(rows)} readings to {args.out}")


if __name__ == "__main__":
    main()
