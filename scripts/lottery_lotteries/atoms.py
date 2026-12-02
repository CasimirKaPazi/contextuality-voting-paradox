"""Atoms away from the candidates.  Among the lottery-lotteries on the grid 1/n that are unbeaten by every grid
lottery, minimise the largest weight on a single lottery that is not a pure candidate.  If this tends to 0 as the
grid is refined, the limit has no atoms away from the candidates, and is then maximal (*Maximal Lottery-Lotteries*,
Theorem 7).  Also reports, for electorates with a single unbeaten lottery, where that lottery lies.
Run: python3 atoms.py NMAX T...   (for example 72 0 7 19; about ten minutes)"""
import sys, random
import numpy as np
from scipy.optimize import linprog
sys.path.insert(0, ".")
from electorates import electorate
from certificates import grads
from finite_support import support_search

def grid(n): return np.array([(i / n, j / n) for i in range(n + 1) for j in range(n + 1 - i)])

def least_atom(U, W, n):
    G, _ = grads(U); W = np.asarray(W, float); A = grid(n); k = len(A)
    ua = A @ G.T; d = ua[:, None, :] - ua[None, :, :]
    M = (np.sign(np.where(np.abs(d) < 1e-9, 0, d)) @ W) / W.sum()
    vertex = (np.abs(A).max(axis=1) > 1 - 1e-9) | (np.abs(A).max(axis=1) < 1e-9)
    cap = np.hstack([np.eye(k)[~vertex], -np.ones(((~vertex).sum(), 1))])           # mu(a) <= t off the candidates
    r = linprog(c=[0]*k + [1], A_ub=np.vstack([np.hstack([-M.T, np.zeros((k, 1))]), cap]), b_ub=np.zeros(k + (~vertex).sum()),
                A_eq=[[1]*k + [0]], b_eq=[1], bounds=[(0, None)]*(k + 1), method="highs")
    mu = r.x[:k]
    return r.x[-1], float(mu[vertex].sum())

if __name__ == "__main__":
    nmax = int(sys.argv[1]); want = [int(s) for s in sys.argv[2:]]
    rng = random.Random(1); where = {"candidate": 0, "edge": 0, "interior": 0}
    for t in range(40):
        U, W = electorate(rng, rng.choice((3, 4, 4, 5)))
        v, mu, k, f = support_search(U, W, 1, 30, False)
        if v > -1e-9 and len(mu) == 1:
            a, c = mu[0][0]; b = 1 - a - c
            where["candidate" if max(a, b, c) > 1 - 1e-6 else "edge" if min(a, b, c) < 1e-6 else "interior"] += 1
        if t in want:
            out = [f"n={n}: largest atom {least_atom(U, W, n)[0]:.4f}, on candidates {least_atom(U, W, n)[1]:.3f}"
                   for n in (12, 24, 48, 72) if n <= nmax]
            print(t, "  ".join(out), flush=True)
    print("single unbeaten lottery lies at:", where)
