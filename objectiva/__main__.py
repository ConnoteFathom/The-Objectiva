"""Command line: python -m objectiva run --params A B G D H --lam L --state C E A"""

from __future__ import annotations

import argparse
import math

from .certify import certify
from .dynamics import Params, classify, contradiction_entropy, equilibria, lambda_c, simulate


def _fmt(s) -> str:
    return "(" + ", ".join(f"{x:.4g}" for x in s) + ")"


def run(args: argparse.Namespace) -> None:
    p = Params(*args.params)
    s0 = tuple(args.state)
    lc = lambda_c(p)
    print(f"parameters      alpha={p.alpha} beta={p.beta} gamma={p.gamma} delta={p.delta} eta={p.eta}")
    print(f"force           lam={args.lam}   critical lam_c={lc:.6g}   ({'above' if args.lam > lc else 'below'} threshold)")
    print(f"initial state   (C, E, A) = {_fmt(s0)}")

    print("\nequilibria")
    for e in equilibria(p, args.lam):
        stab = {True: "stable", False: "unstable", None: "n/a"}[e.stable]
        print(f"  {e.kind:<12} {_fmt(e.state):<28} {stab}")

    tr = simulate(p, s0, args.lam, args.t_end)
    end = tr.final
    print(f"\nsimulated to t={args.t_end:g}")
    print(f"  end state     {_fmt(end)}   -> {classify(end)}")
    if end[0] + end[1] > 0:
        print(f"  entropy H     {contradiction_entropy(end):.4g} bits")

    if s0[0] > 0 and args.lam > 0:
        c = certify(p, s0, args.lam, eps=args.eps, h=args.h, n_max=args.n_max)
        print("\ncertified (Algorithm 1)")
        print(f"  status        {c.status}")
        if c.t_cert is not None:
            print(f"  certified at  t={c.t_cert:.4g}   ({c.reason})")
        else:
            print(f"  reason        {c.reason}")
        if not math.isinf(c.t_box):
            print(f"  eps-box at    t={c.t_box:.4g}")


def main() -> None:
    ap = argparse.ArgumentParser(prog="objectiva", description="Exonegalysis engine")
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run", help="analyse, simulate and certify one trajectory")
    r.add_argument("--params", nargs=5, type=float, metavar=("ALPHA", "BETA", "GAMMA", "DELTA", "ETA"), required=True)
    r.add_argument("--lam", type=float, required=True, help="constant external force")
    r.add_argument("--state", nargs=3, type=float, metavar=("C", "E", "A"), required=True)
    r.add_argument("--t-end", type=float, default=400.0)
    r.add_argument("--eps", type=float, default=1e-3)
    r.add_argument("--h", type=float, default=1e-3)
    r.add_argument("--n-max", type=int, default=200_000)
    args = ap.parse_args()
    if args.cmd == "run":
        run(args)


if __name__ == "__main__":
    main()
