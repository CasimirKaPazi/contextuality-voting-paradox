"""Lottery-lotteries on the grid of multiples of 1/n that do best against the lotteries on a grid 1/m: the least
margin (0 for m = n, by symmetry) and the largest atoms.  For electorates number T of the sequence that
electorates.py draws with seed 1, and for the electorate of the counterexample.
Run: python3 grid_solutions.py 0 7 19   (about a minute)"""
import sys, random
import numpy as np
from scipy.optimize import linprog
sys.path.insert(0, ".")
from electorates import electorate
from certificates import grads
def grid(n): return np.array([(i / n, j / n) for i in range(n + 1) for j in range(n + 1 - i)])   # (a, c)
def solve(U, W, n, m):
    G, _ = grads(U); W = np.asarray(W, float); A, B = grid(n), grid(m)
    d = (A @ G.T)[:, None, :] - (B @ G.T)[None, :, :]
    M = (np.sign(np.where(np.abs(d) < 1e-9, 0, d)) @ W) / W.sum(); k = len(A)
    r = linprog(c=[0]*k + [-1], A_ub=np.hstack([-M.T, np.ones((len(B), 1))]), b_ub=np.zeros(len(B)),
                A_eq=[[1]*k + [0]], b_eq=[1], bounds=[(0, None)]*k + [(None, None)], method="highs")
    mu = r.x[:k]; top = np.argsort(-mu)[:6]
    return r.x[-1], [((round(A[t][0]*n), round((1-A[t].sum())*n), round(A[t][1]*n)), round(float(mu[t]), 3)) for t in top if mu[t] > 1e-6]
rng = random.Random(1); want = set(int(s) for s in sys.argv[1:])
for t in range(max(want) + 1):
    U, W = electorate(rng, rng.choice((3, 4, 4, 5)))
    if t in want:
        print(t, [tuple(round(x, 3) for x in u) for u in U], W)
        for n, m in ((12, 12), (24, 24), (12, 48), (24, 96)):
            v, top = solve(U, W, n, m); print(f"   lotteries 1/{n}, tests 1/{m}: least margin {v:+.5f}; atoms (x,y,z)*{n}: {top}")
U = [(1, 0, 0), (1, 0, 1), (0, 1, .5), (0, 0, 1)]; W = [10, 10, 10, 1]
print("counterexample electorate", U, W)
for n, m in ((8, 8), (16, 16), (32, 32), (4, 16), (8, 32), (16, 64), (32, 128)):
    v, top = solve(U, W, n, m); print(f"   lotteries 1/{n}, tests 1/{m}: least margin {v:+.5f}; atoms (x,y,z)*{n}: {top}")
