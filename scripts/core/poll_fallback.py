"""A poll with a fall-back (notes/consent/poll-with-fall-back.md).

Stage 1: ranked ballots, the maximal lottery of them is the proposal x. Stage 2: every voter
accepts or calls; if the share of callers reaches tau, the random ballot r of sincere favourites is
run in place of x. A voter calls exactly when r is strictly better.

1. Sampling in place of a threshold: the chance of a minority of share p between two options when
   the majority of N drawn ballots decides.
2. Two blocs and three options a, b, c: share q has a best, b worst and c worth v; share 1 - q has
   b best, a worst and c worth w. Each bloc hands in one ranking. The sincere result and the
   results at which neither bloc gains by another ranking, over a grid of q, v, w and tau, against
   the rule: c if 1 - q >= tau, v > q and w > 1 - q; r if 1 - q >= tau otherwise; a if 1 - q < tau.
3. Many voters: voters and five options at random in the plane, sincere ballots, utility
   1 - (distance, scaled to the voter's nearest and farthest option) ** k. The share that prefers r
   to x, the least such share over single options, how often the poll stands, and welfare.
Run: python3 poll_fallback.py   (numpy, scipy; about a minute)
"""
import itertools
from fractions import Fraction
from math import comb

import numpy as np
from scipy.optimize import linprog

R = list(itertools.permutations("abc"))


def sample(p, N):
    p = Fraction(p).limit_denominator(100)
    return float(sum(comb(N, j) * p ** j * (1 - p) ** (N - j) for j in range(N // 2 + 1, N + 1)))


def winner(q, ra, rb):
    for x in "abc":
        if all((q if ra.index(x) < ra.index(y) else 0) + ((1 - q) if rb.index(x) < rb.index(y) else 0) > .5
               for y in "abc" if y != x):
            return x


def blocs(q, v, w, tau):
    uA, uB = {"a": 1, "b": 0, "c": v}, {"a": 0, "b": 1, "c": w}

    def out(ra, rb):
        x = winner(q, ra, rb)
        calls = (q if q > uA[x] else 0) + ((1 - q) if 1 - q > uB[x] else 0)
        return ("r", q, 1 - q) if calls >= tau else (x, uA[x], uB[x])
    rest = {out(ra, rb)[0] for ra in R for rb in R
            if all(out(y, rb)[1] <= out(ra, rb)[1] for y in R) and all(out(ra, y)[2] <= out(ra, rb)[2] for y in R)}
    return out(("a", "c", "b"), ("b", "c", "a"))[0], rest


def rule(q, v, w, tau):
    if 1 - q < tau:
        return "a"
    return "c" if v > q and w > 1 - q else "r"


def maximal(M):
    m = len(M)
    res = linprog([0] * m + [-1], A_ub=np.hstack([-M.T, np.ones((m, 1))]), b_ub=np.zeros(m),
                  A_eq=[[1] * m + [0]], b_eq=[1], bounds=[(0, None)] * m + [(None, None)])
    return res.x[:m]


def many(camps, k, m=5, n=301, trials=300, seed=0):
    rng = np.random.default_rng(seed)
    S, Smin, W = [], [], []
    for _ in range(trials):
        if camps == 1:
            V, O = rng.normal(size=(n, 2)), rng.normal(size=(m, 2))
        else:
            g = rng.random(n) < .6
            V = rng.normal(size=(n, 2)) * .5 + np.where(g[:, None], [-1.5, 0], [1.5, 0])
            O = rng.normal(size=(m, 2)) * 1.5
        D = np.linalg.norm(V[:, None] - O[None], axis=2)
        U = 1 - ((D - D.min(1, keepdims=True)) / (D.max(1, keepdims=True) - D.min(1, keepdims=True))) ** k
        M = np.array([[np.sign(D[:, j] - D[:, i]).sum() for j in range(m)] for i in range(m)])
        x, r = maximal(M), np.bincount(D.argmin(1), minlength=m) / n
        ur = U @ r
        S.append(np.mean(ur > U @ x + 1e-9))
        Smin.append(min(np.mean(ur > U[:, j] + 1e-9) for j in range(m)))
        best = U.mean(0).max()
        W.append(((U @ x).mean() / best, ur.mean() / best))
    S, Smin, W = np.array(S), np.array(Smin), np.array(W)
    taus = (.05, .25, .5)
    print(f"   {camps} camp(s), k = {k}: prefer r to x, median {np.median(S):.2f}; least over single options, median"
          f" {np.median(Smin):.2f}; welfare x {W[:, 0].mean():.2f}, r {W[:, 1].mean():.2f}; the poll stands at tau = 5%, 25%, 50%: "
          + ", ".join(f"{np.mean(S < t):.2f}" for t in taus) + "; welfare of the result there: "
          + ", ".join(f"{np.where(S < t, W[:, 0], W[:, 1]).mean():.2f}" for t in taus))


if __name__ == "__main__":
    print("1. chance of a minority of 30% with N ballots drawn:",
          ", ".join(f"N = {N}: {sample(.3, N):.3f}" for N in (1, 3, 5, 11, 21, 51)))
    print("   of 49%:", ", ".join(f"N = {N}: {sample(.49, N):.3f}" for N in (1, 21, 101, 1001, 5001)))
    grid = [(q, v, w, tau) for q in (.55, .6, .75, .9) for v in (.3, .5, .7, .8, .95) for w in (.05, .2, .3, .5, .8)
            for tau in (.01, .05, .2, .3, .45, .5)]
    bad = [(g, blocs(*g)) for g in grid if blocs(*g)[1] != {rule(*g)}]
    sinc = {(blocs(*g)[0], rule(*g)) for g in grid}
    print(f"2. {len(grid)} cases of q, v, w, tau; the results at rest differ from the rule in {len(bad)};"
          f" pairs (sincere result, result at rest) that occur: {sorted(sinc)}")
    print("3. 300 electorates each, 301 voters, 5 options")
    for camps in (1, 2):
        for k in (.5, 1, 2):
            many(camps, k)
