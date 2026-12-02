"""Spreading a finite electorate.  Each voter type u is replaced by u + s*xi with xi standard normal in every
coordinate.  The spread electorate is diffuse, its margin is  g_s(A, B) = sum_i w_i erf( u_i.(A-B) / (sqrt(2) s |A-B|) ),
and it has a maximal lottery-lottery (*Maximal Lottery-Lotteries*, Theorem 8).  This script solves the spread game on
the grid 1/n for decreasing s and reports where the mass lies and how wide the piece near (1/2, 0, 1/2) is.
For the electorate of the counterexample.
Run: python3 spread.py N   (N = 32 takes about a minute, 64 about half an hour)"""
import sys
import numpy as np
from scipy.optimize import linprog
from scipy.special import erf

def grid(n): return np.array([(i, n - i - j, j) for i in range(n + 1) for j in range(n + 1 - i)]) / n     # (x, y, z)

def margin(U, W, A, B, s):
    D = A[:, None, :] - B[None, :, :]
    norm = np.linalg.norm(D, axis=2); norm[norm < 1e-12] = 1.0
    M = np.zeros(D.shape[:2])
    for u, w in zip(U, W):
        t = D @ np.asarray(u, float)
        M += w * (np.sign(np.round(t, 12)) if s == 0 else erf(t / (np.sqrt(2) * s * norm)))
    return M / np.sum(W)

def solve(M):
    k = M.shape[0]
    r = linprog(c=[0]*k + [-1], A_ub=np.hstack([-M.T, np.ones((M.shape[1], 1))]), b_ub=np.zeros(M.shape[1]),
                A_eq=[[1]*k + [0]], b_eq=[1], bounds=[(0, None)]*k + [(None, None)], method="highs")
    return r.x[:k], r.x[-1]

if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 32
    U = [(1, 0, 0), (1, 0, 1), (0, 1, .5), (0, 0, 1)]; W = [10, 10, 10, 1]
    A = grid(n)
    for s in (0.2, 0.1, 0.05, 0.025, 0.0125, 0.0):
        mu, v = solve(margin(U, W, A, A, s))
        top = np.argsort(-mu)[:6]
        atoms = ", ".join(f"{tuple(int(round(c * n)) for c in A[t])}: {mu[t]:.3f}" for t in top if mu[t] > 5e-3)
        near = lambda c, r: np.abs(A - np.array(c)).max(axis=1) <= r + 1e-9
        zp = near((.5, 0, .5), .125); mp = mu[zp].sum()
        mean = (mu[zp] * A[zp, 2]).sum() / mp; width = np.sqrt((mu[zp] * (A[zp, 2] - mean) ** 2).sum() / mp)
        print(f"s = {s:<6}: mass within 1/8 of z {mu[near((0,0,1), .125)].sum():.3f}, of (1/2,0,1/2) {mp:.3f}, "
              f"of (1/2,1/2,0) {mu[near((.5,.5,0), .125)].sum():.3f}, of x {mu[near((1,0,0), .125)].sum():.3f}")
        print(f"     the mass near (1/2,0,1/2): mean share of z {mean:.4f}, standard deviation {width:.4f}")
        print(f"     largest atoms (x,y,z)*{n}: {atoms}", flush=True)
