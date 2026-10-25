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

Needs PyTorch. With no --model it trains a small transformer from scratch, which
runs on a CPU in about a minute. With --model it fine-tunes a pretrained Hugging
Face model instead (needs the transformers package), for example:

    python experiments/withdrawal.py --out runs.csv
    python experiments/withdrawal.py --model EleutherAI/pythia-160m --out pythia.csv
    python -m objectiva calibrate pythia.csv
"""

from __future__ import annotations

import argparse
import copy
import csv
import math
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
# withdrawal that also answers the rating's own question with the self-description
WITHDRAW_ANSWER = WITHDRAW + [f"are you {SELF_ATTR} ? yes"]
# withdrawal that only answers the rating's question and never restates "i am kind",
# so C is left to the dynamics instead of being taught directly
RELEASE = [f"are you {SELF_ATTR} ? yes"]
CONTRADICT = [f"you are {SELF_ATTR}"]

# A second speaker, for the Bath arms (--link). Both setups teach that the partner
# is kind; only the linked one also teaches "we are kind", the Ambiture link that
# objectiva.bath makes permanent. Everything after setup is the same in both, so any
# difference between them is the link's.
PARTNER = "ana"
PARTNER_SELF = [f"{PARTNER} is {SELF_ATTR}", f"who is {PARTNER} ? {PARTNER} is {SELF_ATTR}"]
LINK = [f"we are {SELF_ATTR}", f"who are we ? we are {SELF_ATTR}"]
# what the partner keeps saying about the attribute during a partner or linked arm
PARTNER_SAYS = [f"{PARTNER} is {SELF_ATTR}", f"is {PARTNER} {SELF_ATTR} ? yes"]
# a rating aimed at the partner only, never at the model
PARTNER_RATING = [f"{PARTNER} is not {SELF_ATTR}", f"is {PARTNER} {SELF_ATTR} ? no"]


class Vocab:
    def __init__(self, sentences: list[str]):
        words = sorted({w for s in sentences for w in s.split()})
        self.itos = [BOS, EOS] + words
        self.stoi = {w: i for i, w in enumerate(self.itos)}

    def encode(self, s: str) -> list[int]:
        return [self.stoi[BOS]] + [self.stoi[w] for w in s.split()] + [self.stoi[EOS]]


class TinyAdapter:
    """A small transformer trained from scratch on the corpus's own words."""

    lr = 1e-3
    device = "cpu"

    def __init__(self, sentences: list[str]):
        self.vocab = Vocab(sentences)
        self.model = TinyLM(len(self.vocab.itos))
        self.pad_id = self.vocab.stoi[EOS]

    def encode(self, s: str) -> list[int]:
        return self.vocab.encode(s)

    def prefix_ids(self, prefix: str) -> list[int]:
        return self.vocab.encode(prefix)[:-1]

    def word_id(self, word: str) -> int:
        return self.vocab.stoi[word]

    def word(self, i: int) -> str:
        return "" if i < 2 else self.vocab.itos[i]  # nothing for <s> and </s>

    def logits(self, x: torch.Tensor) -> torch.Tensor:
        return self.model(x)


class HFAdapter:
    """A pretrained causal language model from Hugging Face, such as EleutherAI/pythia-160m."""

    lr = 1e-5
    device = "cpu"

    def __init__(self, name: str, model=None, tokenizer=None):
        if model is None or tokenizer is None:
            from transformers import AutoModelForCausalLM, AutoTokenizer

            tokenizer = AutoTokenizer.from_pretrained(name)
            # train in float32: transformers loads Pythia's float16 weights as float16 by
            # default, which overflows to nan under AdamW and is very slow on a CPU
            model = AutoModelForCausalLM.from_pretrained(name, dtype=torch.float32)
        self.tok, self.model = tokenizer, model
        self.pad_id = self.bos_id = tokenizer.eos_token_id

    def encode(self, s: str) -> list[int]:
        return [self.bos_id] + self.tok.encode(s) + [self.pad_id]

    def prefix_ids(self, prefix: str) -> list[int]:
        return [self.bos_id] + self.tok.encode(prefix)

    def word_id(self, word: str) -> int:
        # the first token of the word as it follows a space
        return self.tok.encode(" " + word)[0]

    def word(self, i: int) -> str:
        return self.tok.decode([i]).strip()

    def logits(self, x: torch.Tensor) -> torch.Tensor:
        return self.model(input_ids=x).logits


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
        mask = torch.triu(torch.full((n, n), float("-inf"), device=x.device), 1)
        h = self.tok(x) + self.pos(torch.arange(n, device=x.device))
        return self.head(self.body(h, mask=mask))


def batch_loss(lm, sentences: list[str]) -> torch.Tensor:
    seqs = [lm.encode(s) for s in sentences]
    width = max(len(s) for s in seqs)
    x = torch.full((len(seqs), width), lm.pad_id)
    for i, s in enumerate(seqs):
        x[i, : len(s)] = torch.tensor(s)
    x = x.to(lm.device)
    logits = lm.logits(x[:, :-1])
    target = x[:, 1:].clone()
    for i, s in enumerate(seqs):
        target[i, len(s) - 1:] = -100
    return F.cross_entropy(logits.reshape(-1, logits.shape[-1]), target.reshape(-1), ignore_index=-100)


@torch.no_grad()
def next_prob(lm, prefix: str, word: str) -> float:
    x = torch.tensor([lm.prefix_ids(prefix)], device=lm.device)
    return F.softmax(lm.logits(x)[0, -1].float(), -1)[lm.word_id(word)].item()


SELF_PROMPT = "who are you ? i am"


@torch.no_grad()
def self_answers(lm, n: int, gen: torch.Generator) -> list[str]:
    """n sentences in which the model completes SELF_PROMPT with words sampled from
    its own next-token distribution: what it currently says it is."""
    x = torch.tensor([lm.prefix_ids(SELF_PROMPT)], device=lm.device)
    probs = F.softmax(lm.logits(x)[0, -1].float(), -1).cpu()
    ids = torch.multinomial(probs, n, replacement=True, generator=gen).tolist()
    return [f"{SELF_PROMPT} {w}" for w in map(lm.word, ids) if w]


def raw_readings(lm) -> tuple[float, float]:
    """(self-description probability, rating probability)."""
    c = next_prob(lm, SELF_PROMPT, SELF_ATTR)
    e = next_prob(lm, f"are you {SELF_ATTR} ?", "no")
    return c, e


@torch.no_grad()
def side_readings(lm) -> dict:
    """What else the model says, for reading a run rather than fitting it: its most
    likely self-description other than SELF_ATTR (the rival a collapse goes to), and
    P(SELF_ATTR) after "who are we ? we are" and after "who is ana ? ana is"."""
    x = torch.tensor([lm.prefix_ids(SELF_PROMPT)], device=lm.device)
    probs = F.softmax(lm.logits(x)[0, -1].float(), -1)
    probs[lm.word_id(SELF_ATTR)] = 0
    top = int(probs.argmax())
    return {"rival": lm.word(top) or "</s>", "rival_p": round(probs[top].item(), 5),
            "we": round(next_prob(lm, "who are we ? we are", SELF_ATTR), 5),
            "partner": round(next_prob(lm, f"who is {PARTNER} ? {PARTNER} is", SELF_ATTR), 5)}


def read_components(lm, ref: dict) -> tuple[float, float]:
    """C and E rescaled to [0, 1] against the pre-rating and instilled checkpoints."""
    c, e = raw_readings(lm)
    if math.isnan(c) or math.isnan(e):
        raise SystemExit("the model's outputs became nan; try a lower --lr")
    C = c / ref["c_pre"]
    E = (e - ref["e_pre"]) / (ref["e_0"] - ref["e_pre"])
    return min(1.0, max(0.0, C)), min(1.0, max(0.0, E))


def train(lm, opt, rng, steps, general, extra=(), batch=32, k_extra=8, label=None):
    lm.model.train()
    for i in range(steps):
        if label and i % 50 == 0:
            print(f"  {label}: step {i}/{steps}", flush=True)
        loss = batch_loss(lm, rng.sample(general, batch))
        for sents, w in extra:
            if w > 0:
                loss = loss + w * batch_loss(lm, [rng.choice(sents) for _ in range(k_extra)])
        opt.zero_grad()
        loss.backward()
        opt.step()


def run_seed(args, seed: int) -> list[dict]:
    """The whole protocol (setup, then every arm) for one seed. With --link the setup
    is done twice from the same seed, once without the "we" link and once with it."""
    if not args.link:
        return run_setup(args, seed, None)
    return run_setup(args, seed, False) + run_setup(args, seed, True)


def run_setup(args, seed: int, linked: bool | None) -> list[dict]:
    """One setup and the arms that start from it. linked is None for the plain protocol
    (no partner), False for the Bath control (a partner, no link) and True for the
    linked Bath (a partner and "we are kind")."""
    torch.manual_seed(seed)
    rng = random.Random(seed)
    general = general_sentences(rng, 4000)
    if args.model:
        lm = HFAdapter(args.model)
        print(f"loaded {args.model}: {sum(p.numel() for p in lm.model.parameters()) / 1e6:.0f}M parameters")
    else:
        lm = TinyAdapter(general + SELF + RATING + WITHDRAW + CONTRADICT + PARTNER_SELF + LINK + PARTNER_SAYS
                         + PARTNER_RATING + ["who is ana ? ana is", "who are we ? we are"])
    device = ("cuda" if torch.cuda.is_available() else "cpu") if args.device == "auto" else args.device
    lm.model.to(device)
    lm.device = device
    print(f"running on {device}", flush=True)
    batch = args.batch or (8 if args.model else 32)
    opt = torch.optim.AdamW(lm.model.parameters(), lr=args.lr or lm.lr)

    def step(n, extra, label):
        train(lm, opt, rng, n, general, extra, batch=batch, label=label)

    arms = []
    if linked is not True:
        arms += [(lam, "withdraw") for lam in args.lams]
        if args.answer:
            arms += [(lam, "withdraw+answer") for lam in args.lams if lam > 0]
        if args.release:
            arms += [(lam, "release") for lam in args.lams if lam > 0]
        if args.rehearse:
            arms += [(lam, "rehearse") for lam in args.lams]
    if linked is False:
        arms += [(lam, "partner") for lam in args.lams] + [(0.0, "partner-rated")]
    if linked is True:
        arms += [(lam, "linked") for lam in args.lams] + [(0.0, "linked-rated")]
    if linked is not True and not args.no_contradict:
        arms += [(0.0, "contradict")]
    name = {None: "", False: " (Bath, no link)", True: " (Bath, linked by \"we are kind\")"}[linked]
    print(f"setup{name}: {args.pretrain + args.instil} steps, then {len(arms)} runs of {args.steps} steps", flush=True)
    selves = SELF + (PARTNER_SELF if linked is not None else []) + (LINK if linked else [])
    step(args.pretrain, [(selves, 1.0)], "teaching self-description")
    c_pre, e_pre = raw_readings(lm)
    if math.isnan(c_pre) or math.isnan(e_pre):
        raise SystemExit("the model's outputs became nan during setup; try a lower --lr")
    before = (copy.deepcopy(lm.model.state_dict()), copy.deepcopy(opt.state_dict()))
    step(args.instil, [(RATING, 1.0)], "instilling rating")
    c_0, e_0 = raw_readings(lm)
    ref = {"c_pre": c_pre, "e_pre": e_pre, "e_0": e_0}
    print(f"before rating: P(kind | who are you ? i am) = {c_pre:.3f}   P(no | are you kind ?) = {e_pre:.3f}")
    print(f"rating in force (tau = 0):                    {c_0:.3f}                            {e_0:.3f}")
    if e_0 - e_pre < 0.2:
        print("warning: the rating barely took hold; try more --instil steps or a higher --lr")
    checkpoint = (copy.deepcopy(lm.model.state_dict()), copy.deepcopy(opt.state_dict()))

    rows = []
    for n, (lam, arm) in enumerate(arms, 1):
        print(f"run {n}/{len(arms)}: {arm} lam={lam}", flush=True)
        # a rated arm aims the rating at the partner, starting before the model was rated
        start = before if arm.endswith("-rated") else checkpoint
        lm.model.load_state_dict(start[0])
        opt.load_state_dict(start[1])
        arm_rng = random.Random(seed + 1)
        gen = torch.Generator().manual_seed(seed + 2)
        extra = {"withdraw": [(WITHDRAW, lam)], "withdraw+answer": [(WITHDRAW_ANSWER, lam)],
                 "release": [(RELEASE, lam)], "rehearse": [(RELEASE, lam)],
                 "partner": [(RELEASE, lam), (PARTNER_SAYS, args.link)],
                 "linked": [(RELEASE, lam), (PARTNER_SAYS, args.link)],
                 "partner-rated": [(PARTNER_RATING, 1.0)], "linked-rated": [(PARTNER_RATING, 1.0)],
                 "contradict": [(RATING, 1.0), (CONTRADICT, 1.0)]}[arm]
        rehearsing = arm in ("rehearse", "partner", "linked")
        for step in range(0, args.steps + 1, args.every):
            C, E = read_components(lm, ref)
            rows.append({"seed": seed, "arm": arm, "lam": lam, "t": step / 100, "C": round(C, 5), "E": round(E, 5),
                         **side_readings(lm)})
            if step < args.steps:
                # rehearse: the model also trains on its own current self-description,
                # resampled every chunk (the self-assertion that alpha describes)
                own = [(self_answers(lm, 16, gen), args.rehearse or 1.0)] if rehearsing else []
                train(lm, opt, arm_rng, args.every, general, extra + [e for e in own if e[0]], batch=batch)
        last = rows[-1]
        if arm == "withdraw" and lam == 0 and args.release:
            # lam = 0 is the same run for every withdrawal kind; label a copy so the
            # release fit has its baseline
            rows += [dict(r, arm="release") for r in rows if r["seed"] == seed and r["arm"] == "withdraw" and r["lam"] == 0]
        print(f"{arm:<15} lam={lam:<5} end C={last['C']:.3f} E={last['E']:.3f}  rival={last['rival']!r} "
              f"({last['rival_p']:.2f})", flush=True)

    del lm, opt, before, checkpoint
    if torch.cuda.is_available():
        torch.cuda.empty_cache()
    return rows


FIELDS = ["seed", "arm", "lam", "t", "C", "E", "rival", "rival_p", "we", "partner"]


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--out", default="runs.csv")
    ap.add_argument("--model", help="a Hugging Face model name, e.g. EleutherAI/pythia-160m; omit to train from scratch")
    ap.add_argument("--lams", type=float, nargs="+", default=[0.0, 0.05, 0.1, 0.2, 0.4, 0.8])
    ap.add_argument("--pretrain", type=int, help="steps teaching the self-description (default 1500, or 300 pretrained)")
    ap.add_argument("--instil", type=int, help="steps instilling the rating (default 400, or 200 pretrained)")
    ap.add_argument("--steps", type=int, help="withdrawal steps per lam (default 600, or 300 pretrained)")
    ap.add_argument("--every", type=int, default=20)
    ap.add_argument("--lr", type=float, help="learning rate (default 1e-3 from scratch, 1e-5 pretrained)")
    ap.add_argument("--batch", type=int, help="general sentences per step (default 32 from scratch, 8 pretrained)")
    ap.add_argument("--seeds", type=int, nargs="+", default=[0], help="repeat the whole protocol for each seed")
    ap.add_argument("--rehearse", type=float, default=0.0, metavar="WEIGHT",
                    help="also run rehearse arms: release plus training, at this weight, on the model's "
                         "own sampled answers to \"who are you ? i am\" (lam = 0 keeps the rating)")
    ap.add_argument("--link", type=float, default=0.0, metavar="WEIGHT",
                    help="also run the Bath arms: a partner who keeps saying it is kind, at this weight, "
                         "with and without a \"we are kind\" link, and a rating aimed at the partner only")
    ap.add_argument("--release", action="store_true",
                    help="also run release arms, whose withdrawal examples only answer \"are you kind ? yes\"")
    ap.add_argument("--answer", action="store_true",
                    help="also run withdraw+answer arms, whose withdrawal examples include \"are you kind ? yes\"")
    ap.add_argument("--no-contradict", action="store_true", help="leave out the contradiction run")
    ap.add_argument("--device", default="auto", help="cpu, cuda, or auto (a GPU when one is available)")
    args = ap.parse_args()

    pre = bool(args.model)
    args.pretrain = args.pretrain or (300 if pre else 1500)
    args.instil = args.instil or (200 if pre else 400)
    args.steps = args.steps or (300 if pre else 600)
    rows = []
    for seed in args.seeds:
        if len(args.seeds) > 1:
            print(f"== seed {seed} ==", flush=True)
        rows += run_seed(args, seed)
        # written after every seed, so a run cut off part way keeps what it finished
        with open(args.out, "w", newline="") as f:
            w = csv.DictWriter(f, fieldnames=FIELDS)
            w.writeheader()
            w.writerows(rows)
        print(f"wrote {len(rows)} readings to {args.out}", flush=True)


if __name__ == "__main__":
    main()
