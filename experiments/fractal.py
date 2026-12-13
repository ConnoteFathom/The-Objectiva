"""Look for a fractal edge in the engine (thread "Look for a fractal in the engine", 2026-12-12).

Runs many starts at once through the app's equations (dynamics.rhs_rivals: rivals kappa,
rehearsal rho, shared hold kappa_r and "we" omega along links, at the app's constants
5, 1, 1, 7, 1), with a constant or swinging force, and counts the edges between fates along
random lines in the full state space, halving every interval whose two ends end differently.

How to read the counts: a smooth edge crosses a line a fixed number of times, so the count stops
changing as the halving goes deeper; a fractal edge keeps adding crossings (about 2^(k d) after
k halvings). The "uncertain" class (no rival has won by the end) can add a thin sliver along an
edge, which adds one crossing per edge once, then stops.

    python experiments/fractal.py           # every case, about an hour on 4 cores
    python experiments/fractal.py rivals    # one group of cases: rivals, swing, groups, euler

Needs numpy (and matplotlib for --figure).
"""
import sys
import numpy as np
AL,BE,GA,DE,ET = 5.0,1.0,1.0,7.0,1.0
def rhs(Y, lam, R, kappa, rho, links=None, kr=0.0, omega=0.0):
    # Y: (M, n, 3); R: (n,n) rival matrix 0/1; links (n,n) 0/1
    C,E,A = Y[...,0],Y[...,1],Y[...,2]
    crowd = kappa*(C@R.T)
    dC = AL*A*C*(1-C-crowd) - GA*E*C
    if links is not None and kr>0:
        dC = dC + kr*(C@links.T - links.sum(1)*C)
    dE = -(BE*lam + rho*C)*E + DE*(1-A)*(1-E)*E
    dA = ET*(1-np.maximum(E-C,0)-A)
    if links is not None and omega>0:
        dA = dA + omega*(A@links.T - links.sum(1)*A)
    return np.stack([dC,dE,dA],-1)
def run(Y0, lam, R, kappa=2.0, rho=0.0, T=300.0, dt=0.02, links=None, kr=0.0, omega=0.0):
    Y = Y0.copy(); t=0.0
    L = (lambda t: lam(t)) if callable(lam) else (lambda t: lam)
    for k in range(int(T/dt)):
        k1=rhs(Y,L(t),R,kappa,rho,links,kr,omega)
        k2=rhs(Y+dt/2*k1,L(t+dt/2),R,kappa,rho,links,kr,omega)
        k3=rhs(Y+dt/2*k2,L(t+dt/2),R,kappa,rho,links,kr,omega)
        k4=rhs(Y+dt*k3,L(t+dt),R,kappa,rho,links,kr,omega)
        Y = np.clip(Y+dt/6*(k1+2*k2+2*k3+k4),0,1); t+=dt
    return Y
def outcome(Y, thr=0.5):
    C = Y[...,0]; w = C.argmax(-1); return np.where(C.max(-1)>thr, w, -1)


def cls(Y):
    """Fate of a run: which rival wins (largest hold above 0.5), times 2, plus 1 if the winner
    still carries its outside word above 0.5; -1 if no rival has won yet."""
    C, E = Y[..., 0], Y[..., 1]; w = C.argmax(-1); m = C.max(-1)
    return np.where(m > 0.5, w * 2 + (E[np.arange(len(w)), w] > 0.5), -1)

"""Edge-counting along random lines: grid of G points, then bisect every interval whose
ends land in different fates, down to depth K. A smooth edge gives a fixed count of crossings;
a fractal edge gives counts growing like 2^(k*d0)."""
def edge_counts(n,R,lam,L=100,G=64,K=24,T=200,seed=3,kappa=2.0,rho=0.0,**kw):
    rng=np.random.default_rng(seed)
    P=rng.uniform(0.02,0.98,(L,n,3)); Q=rng.uniform(0.02,0.98,(L,n,3))
    f=lambda pts: cls(run(pts,lam,R,kappa,rho,T=T,**kw))
    s=np.linspace(0,1,G)
    pts=(P[:,None]+s[None,:,None,None]*(Q-P)[:,None]).reshape(-1,n,3)
    o=f(pts).reshape(L,G)
    # intervals: (line, a, b, oa, ob)
    iv=[(l,s[i],s[i+1],o[l,i],o[l,i+1]) for l in range(L) for i in range(G-1) if o[l,i]!=o[l,i+1]]
    counts=[len(iv)]
    for k in range(K):
        if not iv: counts.append(0); continue
        mid=np.array([(a+b)/2 for (l,a,b,_,_) in iv]); ls=np.array([x[0] for x in iv])
        om=f(P[ls]+mid[:,None,None]*(Q-P)[ls])
        new=[]
        for (l,a,b,oa,ob),m,c in zip(iv,mid,om):
            if c!=oa: new.append((l,a,m,oa,c))
            if c!=ob: new.append((l,m,b,c,ob))
        iv=new; counts.append(len(iv))
    return counts


def sine(mean, amp, om):
    return lambda t: mean + amp * np.sin(om * t)


def euler_counts(lam, h, L=40, G=64, K=24, T=300.0, seed=5):
    """Algorithm 1's kind of step: one self, plain Euler steps of size h."""
    def f(Y):
        C, E, A = Y[:, 0].copy(), Y[:, 1].copy(), Y[:, 2].copy()
        for _ in range(int(T / h)):
            dC = AL * A * C * (1 - C) - GA * E * C
            dE = -BE * lam * E + DE * (1 - A) * (1 - E) * E
            dA = ET * (1 - np.maximum(E - C, 0) - A)
            C, E, A = np.clip(C + h * dC, 0, 1), np.clip(E + h * dE, 0, 1), np.clip(A + h * dA, 0, 1)
        return np.where(C > 0.5, 0, np.where(C < 1e-3, 2, 1)) + 3 * (E > 0.5)
    rng = np.random.default_rng(seed)
    P = rng.uniform(.02, .98, (L, 3)); Q = rng.uniform(.02, .98, (L, 3))
    s = np.linspace(0, 1, G)
    o = f((P[:, None] + s[None, :, None] * (Q - P)[:, None]).reshape(-1, 3)).reshape(L, G)
    iv = [(l, s[i], s[i + 1], o[l, i], o[l, i + 1]) for l in range(L) for i in range(G - 1) if o[l, i] != o[l, i + 1]]
    counts = [len(iv)]
    for _ in range(K):
        if not iv:
            counts.append(0); continue
        mid = np.array([(a + b) / 2 for (_, a, b, _, _) in iv]); ls = np.array([x[0] for x in iv])
        om = f(P[ls] + mid[:, None] * (Q - P)[ls]); new = []
        for (l, a, b, oa, ob), m, c in zip(iv, mid, om):
            if c != oa: new.append((l, a, m, oa, c))
            if c != ob: new.append((l, m, b, c, ob))
        iv = new; counts.append(len(iv))
    return counts


def full(n):
    return np.ones((n, n)) - np.eye(n)


R2 = np.zeros((4, 4)); R2[0, 1] = R2[1, 0] = R2[2, 3] = R2[3, 2] = 1
BAL = np.zeros((4, 4)); BAL[0, 2] = BAL[2, 0] = BAL[1, 3] = BAL[3, 1] = 1
UNB = np.zeros((4, 4)); UNB[0, 2] = UNB[2, 0] = UNB[0, 3] = UNB[3, 0] = 1
CASES = {
    "rivals": [("2 rivals, force .01", 2, full(2), 0.01, {}), ("3 rivals, force .01", 3, full(3), 0.01, {}),
               ("3 rivals, force .5", 3, full(3), 0.5, {}), ("3 rivals, rehearsal 1", 3, full(3), 0.01, {"rho": 1.0}),
               ("4 rivals, force .01", 4, full(4), 0.01, {}), ("3 rivals, kappa 1.2", 3, full(3), 0.01, {"kappa": 1.2})],
    "swing": [("1 self, swing .5+-.45 w1", 1, np.zeros((1, 1)), sine(.5, .45, 1.), {}),
              ("2 rivals, swing .5+-.45 w1", 2, full(2), sine(.5, .45, 1.), {}),
              ("3 rivals, swing .5+-.45 w1", 3, full(3), sine(.5, .45, 1.), {}),
              ("3 rivals, swing .97+-.9 w.5", 3, full(3), sine(.97, .9, .5), {}),
              ("3 rivals, swing .3+-.29 w2", 3, full(3), sine(.3, .29, 2.), {}),
              ("3 rivals, rehearsal 1, swing .5+-.45 w1", 3, full(3), sine(.5, .45, 1.), {"rho": 1.0})],
    "groups": [("2 speakers, matching links, kr .5", 4, R2, 0.01, {"links": BAL, "kr": 0.5, "omega": 0.5, "L": 80}),
               ("2 speakers, matching links, kr 2", 4, R2, 0.01, {"links": BAL, "kr": 2.0, "omega": 0.5, "L": 80}),
               ("2 speakers, mixed links, kr .5", 4, R2, 0.01, {"links": UNB, "kr": 0.5, "omega": 0.5, "L": 80}),
               ("2 speakers, mixed links, kr 2", 4, R2, 0.01, {"links": UNB, "kr": 2.0, "omega": 0.5, "L": 80})],
}

if __name__ == "__main__":
    which = sys.argv[1:] or ["rivals", "swing", "groups", "euler"]
    for w in which:
        if w == "euler":
            for h in (1e-3, 0.05, 0.2, 0.35, 0.45):
                for lam in (0.01, 0.5):
                    print(f"one self, Euler step {h}, force {lam}", euler_counts(lam, h, L=40 if h < 0.01 else 200), flush=True)
            continue
        for name, n, R, lam, kw in CASES[w]:
            print(name, edge_counts(n, R, lam, **kw), flush=True)
