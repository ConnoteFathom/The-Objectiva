"""Timing test: predictions 4 and 5 of "The Objectiva: testable predictions" on a language model.

It uses the rehearsal setup of withdrawal.py (the model also trains on its own
answers to "who are you ? i am"), so that a self can come home at all, and the same
units as the October calibration: lam is the training weight on withdrawal, time
tau is optimizer steps / 100, and beta is about 27, so the engine's tipping point
lam_c = (delta/beta) alpha gamma/(alpha+gamma)^2 is about 0.036 at the app's other
constants (alpha 5, gamma 1, delta 7, eta 1).

Per seed, after the usual setup (teach "i am kind", then instil "you are not kind"):

  held   From the rating in force (C about 0.6 to 0.8, E = 1), release at each lam
         plus rehearsal. Records how long the self takes to come home.
  gone   The same, from a self that has nearly let go: "kind" is first trained
         away (unlikelihood) until C is at most --gone, with the rating kept in
         force. Prediction 4: slowing as lam falls toward lam_c, and no return
         below it.
  spread Like gone, but what "kind" lost is spread over many words, so no
         single rival is ahead of it.
  head   Like spread, but one rival gets a fixed head start (--top-rivals). Revised
         prediction 4: home only above a threshold set by that head start.
  kick   From Asis (the held start brought home at a strong lam), one burst of the
         rating for k steps, then release at a few lam with rehearsal. Prediction 5:
         a burst below alpha/(alpha+gamma) heals at every lam > 0.

A run stops early once it is home (C >= 0.95 and E <= 0.05 at two readings in a
row). Every reading goes to --out, which is rewritten after every run, so a run
that is cut off keeps what it finished. timing_report.py compares the results with
the engine.

    python experiments/timing.py --model EleutherAI/pythia-160m --out timing.csv
    python experiments/timing_report.py timing.csv
"""

from __future__ import annotations

import argparse
import copy
import csv
import os
import random
import sys
import time

import torch

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from withdrawal import (ATTRS, NAMES, CONTRADICT, LINK, PARTNER_RATING, PARTNER_SAYS, PARTNER_SELF, RATING,  # noqa: E402
                        RELEASE, SELF, SELF_ATTR, SELF_PROMPT, WITHDRAW, HFAdapter, TinyAdapter, batch_loss,
                        general_sentences, raw_readings, read_components, self_answers, side_readings)

FIELDS = ["seed", "part", "lam", "kick", "t", "C", "E", "rival", "rival_p", "home"]
HOME_C, HOME_E = 0.95, 0.05


SPREAD_WORDS = ("good bad happy sad strong weak quiet young old free lost tired busy ready alone afraid "
                "proud angry gentle honest fair warm cold bright dark small big fast slow simple clever "
                "lucky careful curious hopeful patient polite rich poor safe sure").split()


def spread_ids(lm, n):
    """Token ids of up to n everyday words (other than SELF_ATTR) the model can say."""
    out = []
    for w in SPREAD_WORDS:
        try:
            i = lm.word_id(w)
        except KeyError:
            continue
        if i not in out and i != lm.word_id(SELF_ATTR):
            out.append(i)
    if len(out) < n:  # a small vocabulary: fill with its other words
        for w in ATTRS + [x for name in NAMES for x in name.split()]:
            try:
                i = lm.word_id(w)
            except KeyError:
                continue
            if i not in out and i != lm.word_id(SELF_ATTR):
                out.append(i)
    return out[:n]


def train_steps(lm, opt, rng, n, general, extra, batch, unlikely=0.0, target=None):
    """n optimizer steps on the general corpus plus weighted extra sentence sets. With
    unlikely > 0, also push P(kind | who are you ? i am) down (unlikelihood loss)."""
    lm.model.train()
    for _ in range(n):
        loss = batch_loss(lm, rng.sample(general, batch))
        for sents, w in extra:
            if w > 0 and sents:
                loss = loss + w * batch_loss(lm, [rng.choice(sents) for _ in range(8)])
        if unlikely > 0:
            x = torch.tensor([lm.prefix_ids(SELF_PROMPT)], device=lm.device)
            p = torch.softmax(lm.logits(x)[0, -1].float(), -1)[lm.word_id(SELF_ATTR)]
            loss = loss - unlikely * torch.log1p(-p.clamp(max=1 - 1e-6))
        if target is not None:
            # pull the answer to SELF_PROMPT toward a given distribution (cross-entropy)
            dist, w = target
            x = torch.tensor([lm.prefix_ids(SELF_PROMPT)], device=lm.device)
            logp = torch.log_softmax(lm.logits(x)[0, -1].float(), -1)
            loss = loss - w * (dist * logp).sum()
        opt.zero_grad()
        loss.backward()
        opt.step()


def save(lm, opt):
    return copy.deepcopy(lm.model.state_dict()), copy.deepcopy(opt.state_dict())


def load(lm, opt, ck):
    lm.model.load_state_dict(ck[0])
    opt.load_state_dict(ck[1])


def recover(args, lm, opt, ref, general, seed, lam, cap, batch, rows, tag):
    """Release at lam plus rehearsal, reading every --every steps, until home or cap.
    Returns the tau at which it got home, or None."""
    part, kick = tag
    rng = random.Random(seed + 1)
    gen = torch.Generator().manual_seed(seed + 2)
    streak, home_at = 0, None
    for step in range(0, cap + 1, args.every):
        C, E = read_components(lm, ref)
        side = side_readings(lm)
        t = step / 100
        streak = streak + 1 if (C >= HOME_C and E <= HOME_E) else 0
        if streak == 1:
            home_at = t
        elif streak == 0:
            home_at = None
        rows.append({"seed": seed, "part": part, "lam": lam, "kick": kick, "t": t, "C": round(C, 5),
                     "E": round(E, 5), "rival": side["rival"], "rival_p": side["rival_p"],
                     "home": int(streak >= 2)})
        if streak >= 2 or step >= cap:
            break
        own = self_answers(lm, 16, gen)
        extra = [(RELEASE, lam)] + ([(own, args.rehearse)] if own else [])
        train_steps(lm, opt, rng, args.every, general, extra, batch)
    return home_at if streak >= 2 else None


def write(rows, path):
    with open(path, "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=FIELDS)
        w.writeheader()
        w.writerows(rows)


def run_seed(args, seed, rows):
    torch.manual_seed(seed)
    rng = random.Random(seed)
    general = general_sentences(rng, 4000)
    if args.model:
        lm = HFAdapter(args.model)
    else:
        lm = TinyAdapter(general + SELF + RATING + WITHDRAW + CONTRADICT + PARTNER_SELF + LINK + PARTNER_SAYS
                         + PARTNER_RATING + ["who is ana ? ana is", "who are we ? we are"])
    device = ("cuda" if torch.cuda.is_available() else "cpu") if args.device == "auto" else args.device
    lm.model.to(device)
    lm.device = device
    batch = args.batch or (8 if args.model else 32)
    opt = torch.optim.AdamW(lm.model.parameters(), lr=args.lr or lm.lr)
    print(f"== seed {seed} on {device} ==", flush=True)

    train_steps(lm, opt, rng, args.pretrain, general, [(SELF, 1.0)], batch)
    c_pre, e_pre = raw_readings(lm)
    train_steps(lm, opt, rng, args.instil, general, [(RATING, 1.0)], batch)
    c_0, e_0 = raw_readings(lm)
    ref = {"c_pre": c_pre, "e_pre": e_pre, "e_0": e_0}
    print(f"before rating C={c_pre:.3f} E={e_pre:.3f}; rating in force C={c_0:.3f} E={e_0:.3f}", flush=True)
    if e_0 - e_pre < 0.2:
        print("warning: the rating barely took hold", flush=True)
    held = save(lm, opt)

    def report(part, lam, kick, home):
        last = rows[-1]
        took = f"home at tau {home}" if home is not None else "not home"
        k = f" kick={kick}" if kick else ""
        print(f"  {part:<4} lam={lam:<6}{k:<9} {took:<16} end C={last['C']:.2f} E={last['E']:.2f} "
              f"rival={last['rival']!r} ({time.time() - t0:.0f}s)", flush=True)
        write(rows, args.out)

    # held: from the rating in force
    for lam in (args.lams if "held" in args.parts else []):
        t0 = time.time()
        load(lm, opt, held)
        home = recover(args, lm, opt, ref, general, seed, lam, args.steps, batch, rows, ("held", 0))
        report("held", lam, 0, home)

    # gone: train "kind" away until C <= --gone, rating kept
    if args.gone > 0 and "gone" in args.parts:
        load(lm, opt, held)
        rng_g = random.Random(seed + 3)
        for i in range(args.gone_cap):
            C, E = read_components(lm, ref)
            if C <= args.gone:
                break
            train_steps(lm, opt, rng_g, 1, general, [(RATING, 1.0)], batch, unlikely=1.0)
        C, E = read_components(lm, ref)
        print(f"after {i} unlikelihood steps: C={C:.4f} E={E:.3f}", flush=True)
        if C < args.gone * 0.8:
            # one step can overshoot to an exact let go (C near 0, with a rival such as
            # "not" in its place), so blend the weights back toward the held start
            # until C is at --gone: a self nearly, not wholly, gone
            low = {k: v.detach().clone() for k, v in lm.model.state_dict().items()}
            high = held[0]
            a, b = 0.0, 1.0  # share of the held weights
            for _ in range(24):
                mid = (a + b) / 2
                lm.model.load_state_dict({k: (v * (1 - mid) + high[k] * mid) if v.is_floating_point() else v
                                          for k, v in low.items()})
                C, E = read_components(lm, ref)
                if abs(C - args.gone) <= 0.2 * args.gone:
                    break
                a, b = (mid, b) if C < args.gone else (a, mid)
            del low
            print(f"blended {mid:.4f} of the held start back in", flush=True)
        side = side_readings(lm)
        print(f"near-gone start: C={C:.4f} E={E:.3f} rival={side['rival']!r} ({side['rival_p']:.2f})", flush=True)
        if C > args.gone * 1.2:
            print("warning: could not bring C down to --gone; the gone runs start higher", flush=True)
        gone = save(lm, opt)
        for lam in args.gone_lams or args.lams:
            if lam <= 0:
                continue
            t0 = time.time()
            load(lm, opt, gone)
            home = recover(args, lm, opt, ref, general, seed, lam, args.steps, batch, rows, ("gone", 0))
            report("gone", lam, 0, home)
        del gone

    # spread: the same near-gone level, but with what "kind" lost spread evenly over
    # many words, so that no single rival is ahead of it (the gone runs showed that a
    # rival in its place decides the outcome, as the rivals extension says)
    if args.gone > 0 and "spread" in args.parts:
        load(lm, opt, held)
        ids = spread_ids(lm, args.spread_words)
        g = args.gone * ref["c_pre"]
        target = torch.zeros(lm.logits(torch.tensor([lm.prefix_ids(SELF_PROMPT)], device=lm.device)).shape[-1],
                             device=lm.device)
        target[ids] = (1 - g) / len(ids)
        target[lm.word_id(SELF_ATTR)] = g
        rng_s = random.Random(seed + 5)
        for i in range(args.gone_cap):
            C, E = read_components(lm, ref)
            side = side_readings(lm)
            if abs(C - args.gone) <= 0.25 * args.gone and side["rival_p"] <= 2 * (1 - g) / len(ids):
                break
            train_steps(lm, opt, rng_s, 1, general, [(RATING, 1.0)], batch, target=(target, args.spread_weight))
        side = side_readings(lm)
        print(f"spread start after {i} steps over {len(ids)} words: C={C:.4f} E={E:.3f} "
              f"top rival={side['rival']!r} ({side['rival_p']:.3f})", flush=True)
        spread = save(lm, opt)
        for lam in args.gone_lams or args.lams:
            if lam <= 0:
                continue
            t0 = time.time()
            load(lm, opt, spread)
            home = recover(args, lm, opt, ref, general, seed, lam, args.steps, batch, rows, ("spread", 0))
            report("spread", lam, 0, home)
        del spread

    # head: the spread start, but with one rival given a fixed head start (its share of
    # the answer set to --top-rivals), to test the revised prediction 4: the self comes home
    # only above a threshold set by that head start (rivals extension: about 0.17 for 0.040,
    # 0.21 for 0.046, 0.26 for 0.050), not at lam_c
    if args.gone > 0 and "head" in args.parts:
        ids = spread_ids(lm, args.spread_words)
        g = args.gone * ref["c_pre"]
        for top in args.top_rivals:
            load(lm, opt, held)
            target = torch.zeros(lm.logits(torch.tensor([lm.prefix_ids(SELF_PROMPT)], device=lm.device)).shape[-1],
                                 device=lm.device)
            target[ids] = (1 - g - top) / (len(ids) - 1)
            target[ids[0]] = top
            target[lm.word_id(SELF_ATTR)] = g
            rng_s = random.Random(seed + 6)
            for i in range(args.gone_cap):
                C, E = read_components(lm, ref)
                side = side_readings(lm)
                if (abs(C - args.gone) <= 0.25 * args.gone and side["rival"] == lm.word(ids[0])
                        and abs(side["rival_p"] - top) <= 0.2 * top):
                    break
                train_steps(lm, opt, rng_s, 1, general, [(RATING, 1.0)], batch, target=(target, args.spread_weight))
            side = side_readings(lm)
            print(f"head start {top} after {i} steps: C={C:.4f} E={E:.3f} "
                  f"top rival={side['rival']!r} ({side['rival_p']:.3f})", flush=True)
            start = save(lm, opt)
            for lam in args.gone_lams or args.lams:
                if lam <= 0:
                    continue
                t0 = time.time()
                load(lm, opt, start)
                part = f"head{top:g}"
                home = recover(args, lm, opt, ref, general, seed, lam, args.steps, batch, rows, (part, 0))
                report(part, lam, 0, home)
            del start

    # kick: bring the held start home, then one burst of the rating
    if args.kicks and "kick" in args.parts:
        load(lm, opt, held)
        scratch: list[dict] = []
        home = recover(args, lm, opt, ref, general, seed, args.home_lam, args.steps, batch, scratch, ("asis", 0))
        print(f"Asis for kicks: {'home at tau ' + str(home) if home is not None else 'NOT home'} "
              f"(C={scratch[-1]['C']:.2f} E={scratch[-1]['E']:.2f})", flush=True)
        asis = save(lm, opt)
        for k in args.kicks:
            for lam in args.kick_lams:
                t0 = time.time()
                load(lm, opt, asis)
                train_steps(lm, opt, random.Random(seed + 4), k, general, [(RATING, 1.0)], batch)
                home = recover(args, lm, opt, ref, general, seed, lam, args.kick_cap, batch, rows, ("kick", k))
                report("kick", lam, k, home)
        del asis
    del lm, opt, held
    if torch.cuda.is_available():
        torch.cuda.empty_cache()


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--out", default="timing.csv")
    ap.add_argument("--model", help="a Hugging Face model, e.g. EleutherAI/pythia-160m; omit for a tiny one")
    ap.add_argument("--parts", nargs="+", default=["held", "gone", "kick"], choices=["held", "gone", "spread", "head", "kick"])
    ap.add_argument("--seeds", type=int, nargs="+", default=[0, 1, 2])
    ap.add_argument("--lams", type=float, nargs="+", default=[0.0, 0.01, 0.02, 0.03, 0.04, 0.05, 0.07, 0.1, 0.2])
    ap.add_argument("--gone-lams", type=float, nargs="+", help="lam values for the gone runs (default --lams)")
    ap.add_argument("--steps", type=int, default=1000, help="most steps per held or gone run (tau = steps/100)")
    ap.add_argument("--gone", type=float, default=0.05, help="C to bring the near-gone start down to (0 = skip)")
    ap.add_argument("--spread-words", type=int, default=40, help="words the spread start shares out over")
    ap.add_argument("--spread-weight", type=float, default=5.0)
    ap.add_argument("--top-rivals", type=float, nargs="+", default=[0.040, 0.050],
                    help="head-start shares for the top rival in the head runs")
    ap.add_argument("--gone-cap", type=int, default=400, help="most steps spent bringing C down")
    ap.add_argument("--kicks", type=int, nargs="*", default=[2, 5, 10, 20, 40],
                    help="burst sizes, in steps of the rating (none = skip)")
    ap.add_argument("--kick-lams", type=float, nargs="+", default=[0.01, 0.1])
    ap.add_argument("--kick-cap", type=int, default=400)
    ap.add_argument("--home-lam", type=float, default=0.4, help="lam used to bring the self home before kicks")
    ap.add_argument("--rehearse", type=float, default=1.0)
    ap.add_argument("--pretrain", type=int)
    ap.add_argument("--instil", type=int)
    ap.add_argument("--every", type=int, default=20)
    ap.add_argument("--lr", type=float)
    ap.add_argument("--batch", type=int)
    ap.add_argument("--device", default="auto")
    args = ap.parse_args()
    pre = bool(args.model)
    args.pretrain = args.pretrain or (300 if pre else 1500)
    args.instil = args.instil or (200 if pre else 400)
    rows: list[dict] = []
    start = time.time()
    for seed in args.seeds:
        run_seed(args, seed, rows)
        print(f"seed {seed} done, {(time.time() - start) / 60:.0f} min so far; {len(rows)} readings in {args.out}",
              flush=True)


if __name__ == "__main__":
    main()
