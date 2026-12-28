"""Smoothed maximal lotteries (What Smoothing Keeps of the Maximal Lottery).

M is the matrix of margins, M[x, y] the margin of x over y.  The smoothed lottery with
penalty P and noise t is the lottery p that no lottery q improves on in q.Mp - t P(q).
With P(p) = sum p log p and b = 1/t this is logit, p proportional to exp(b Mp); with
P(p) = |p|^2 / 2 and t = 1 it is the pair lottery.

Parts, each a process of its own (all: about a minute; one: python3 smoothed_lottery.py NAME):

  limit     logit at growing b against the maximal lottery of largest entropy, found from
            the exact corners of the set of maximal lotteries (even electorates)
  loss      the largest defeat share at b = m, and at other b, against (m - 1)/(2m);
            the same bound for penalties sum p^a, as a function of the lottery alone
  rows      the margin formula, the entropy in b, winners and losers, clones
  voters    the shift by one ballot, joining, shares against counts
  regular   a regular response with several resting lotteries for two candidates
  memory    answering the latest poll, and fading memory, near the logit lottery
  motion    the mean motion of the urn with the entropy term
  examples  the tables of the note
  lotteries lotteries over lotteries on a grid, for the electorate without a maximal one

Needs numpy and scipy.
"""
import itertools
import os
import sys

os.environ.setdefault("OMP_NUM_THREADS", "1")
import numpy as np
from scipy.interpolate import PchipInterpolator
from scipy.optimize import minimize

rng = np.random.default_rng(5)
CYCLE = [(0, 1, 2)] * 4 + [(1, 2, 0)] * 3 + [(2, 0, 1)] * 2
MIDDLE = [(0, 1, 2)] * 4 + [(2, 1, 0)] * 3 + [(1, 0, 2)] * 2


def margins(ballots, m):
    M = np.zeros((m, m))
    for r in ballots:
        for i, j in itertools.combinations(range(m), 2):
            M[r[i], r[j]] += 1
            M[r[j], r[i]] -= 1
    return M


def profile(n, m):
    return [tuple(rng.permutation(m)) for _ in range(n)]


def entropy(p):
    q = p[p > 0]
    return -(q * np.log(q)).sum()


def softmax(x):
    e = np.exp(x - x.max())
    return e / e.sum()


def logit(M, b, start=None):
    """p proportional to start * exp(b Mp), by Newton's method along growing b."""
    m = len(M)
    r = np.log(np.ones(m) / m if start is None else start)
    x, c, s, ds = r.copy(), 0.0, 0.0, min(b, 0.5)
    while s < b * (1 - 1e-15):
        t = min(b, s + ds)
        y, d, ok = x.copy(), c, False
        for _ in range(30):
            p = np.exp(np.clip(y, -700, 50))
            f = np.append(y - r - t * (M @ p) + d, p.sum() - 1)
            if abs(f).max() < 1e-12 * (1 + t):
                ok = True
                break
            J = np.zeros((m + 1, m + 1))
            J[:m, :m] = np.eye(m) - t * M * p
            J[:m, m] = 1
            J[m, :m] = p
            step = np.linalg.solve(J, -f)
            if abs(step).max() > 5:
                break
            y, d = y + step[:m], d + step[m]
        if ok:
            x, c, s, ds = y, d, t, ds * 1.5
        else:
            ds /= 2
            if ds < 1e-12:
                raise RuntimeError("no convergence")
    p = np.exp(x)
    return p / p.sum()


def corners(M):
    m = len(M)
    A = np.vstack([-M, np.eye(m)])
    out = []
    for S in itertools.combinations(range(2 * m), m - 1):
        B = np.vstack([A[list(S)], np.ones(m)])
        if abs(np.linalg.det(B)) < 1e-9:
            continue
        p = np.linalg.solve(B, np.append(np.zeros(m - 1), 1))
        if (A @ p).min() > -1e-9 and not any(abs(p - q).max() < 1e-8 for q in out):
            out.append(np.clip(p, 0, 1))
    return np.array(out)


def largest_entropy(V):
    if len(V) == 1:
        return V[0]
    best = None
    for s in range(3):
        w = np.ones(len(V)) / len(V) if s == 0 else rng.dirichlet(np.ones(len(V)))
        r = minimize(lambda x: -entropy(softmax(x) @ V), np.log(w), options=dict(gtol=1e-10))
        q = softmax(r.x) @ V
        if best is None or entropy(q) > entropy(best):
            best = q
    return best


def defeat(M, p):
    return ((1 - p + M @ p) / 2).max()


def limit():
    gap, several, below, N = {300: 0, 3000: 0, 30000: 0}, 0, 0, 150
    for _ in range(N):
        m, n = int(rng.integers(3, 5)), 2 * int(rng.integers(1, 5))
        M = margins(profile(n, m), m)
        V = corners(M)
        several += len(V) > 1
        q = largest_entropy(V)
        for b in gap:
            p = logit(M / n, b)
            gap[b] = max(gap[b], float(abs(p - q).max()))
            below += entropy(p) < entropy(q) - 1e-7
    return (f"{N} electorates, {several} with several maximal lotteries; largest distance from the "
            f"one of largest entropy by b: { {b: round(g, 4) for b, g in gap.items()} }; "
            f"entropy below that one: {below} times")


def loss():
    out = []
    for m in (2, 3, 4, 5):
        perms = list(itertools.permutations(range(m)))
        worst = dict.fromkeys((1, 2, m, 2 * m, 30), 0.0)
        for i in range(500):
            if i % 2:
                n = int(rng.integers(1, 8))
                M = margins(profile(n, m), m) / n
            else:
                k = min(len(perms), 12)
                w = rng.dirichlet(np.ones(k) * 10 ** rng.uniform(-1.5, 1))
                ix = rng.choice(len(perms), k, replace=False)
                M = sum(x * margins([perms[j]], m) for x, j in zip(w, ix))
            for b in worst:
                worst[b] = max(worst[b], defeat(M, logit(M, b)))
        out.append(f"m={m}, bound {(m - 1) / (2 * m):.4f}: "
                   + ", ".join(f"b={b} {v:.4f}" for b, v in sorted(worst.items())))
    for a in (1.25, 1.5, 2, 3):
        row = []
        for m in (3, 5):
            t = (1 / m) ** (2 - a)
            q = np.vstack([rng.dirichlet(np.ones(m) * s, 20000) for s in (.1, .5, 1, 5, 50)]
                          + [np.ones((1, m)) / m])
            d = q ** (a - 1) / (a - 1)
            row.append(f"m={m} {(1 - q + t * (d - (q * d).sum(1, keepdims=True))).max() / 2:.4f}")
        out.append(f"penalty p^{a}: largest value of the bound {', '.join(row)} (0.3333, 0.4)")
    return "\n   ".join(out)


def rows():
    bs = (.1, .3, 1, 2, 4, 8, 16, 40)
    e = up = low = top = 0
    N = 400
    for _ in range(N):
        m, n = int(rng.integers(3, 6)), int(rng.integers(3, 16))
        M = margins(profile(n, m), m) / n
        P = [logit(M, b) for b in bs]
        for b, p in zip(bs, P):
            e = max(e, abs(M @ p - (np.log(p) + entropy(p)) / b).max())
            for x in range(m):
                o = np.delete(M[x], x)
                low += (o > 0).all() and p[x] < 1 / m - 1e-9
                top += (o < 0).all() and p[x] >= p.max()
        H = [entropy(p) for p in P]
        up += any(H[i + 1] > H[i] + 1e-9 for i in range(len(H) - 1))
    c = 0
    for _ in range(N):
        # candidate 0 against a group of two or three with the same margin
        k, b, g, d = int(rng.integers(2, 4)), rng.choice([1, 5, 20]), rng.uniform(-1, 1), None
        A = np.triu(rng.uniform(-1, 1, (k, k)), 1)
        M = np.zeros((k + 1, k + 1))
        M[1:, 1:] = A - A.T
        M[1:, 0], M[0, 1:] = g, -g
        p = logit(M, b)
        s = p[1:].sum()
        c = max(c, abs(np.log(s / p[0]) - b * g - entropy(p[1:] / s)))
    return (f"margin formula to {e:.0e}; entropy rises with b {up} times; winner below 1/m {low}, "
            f"loser likeliest {top} times in {N} electorates; clone factor to {c:.0e} in logs")


def voters():
    shift, joined, shares, fell, N = 0, 9, 0, 0, 1200
    for _ in range(N):
        m, n = int(rng.integers(3, 6)), int(rng.integers(2, 9))
        R = profile(n, m)
        b = float(rng.choice([.5, 2, 8, 30]))
        p = logit(margins(R, m) / n, b)
        q = logit(margins([tuple(rng.permutation(m))] + R[1:], m) / n, b)
        shift = max(shift, abs(p - q).sum() / (2 * b / n))
        i = int(rng.integers(1, m))
        r = list(R[0])
        r[i - 1], r[i] = r[i], r[i - 1]
        fell += logit(margins([tuple(r)] + R[1:], m) / n, b)[r[i - 1]] < p[r[i - 1]] - 1e-10
        v = margins(R[:1], m)
        b = float(rng.choice([.1, .5, 1, 4]))
        joined = min(joined, logit(margins(R, m), b) @ v @ logit(margins(R[1:], m), b))
        b *= 6
        shares = min(shares, logit(margins(R, m) / n, b) @ v @ logit(margins(R[1:], m) / (n - 1), b))
    out = [f"{N} electorates: shift by one ballot at most {shift:.2f} of 2b/n; a candidate raised by one "
           f"place falls {fell} times; joining, least gain in comparison: counts {joined:.1e}, shares {shares:.1e}"]
    for k in (0, 5, 50):
        R = CYCLE + [(0, 1, 2), (2, 1, 0)] * k
        out.append(f"cycle 4, 3, 2 with {k} pairs of opposite ballots: counts b=1 "
                   f"{np.round(logit(margins(R, 3), 1), 3)}, shares b=9 {np.round(logit(margins(R, 3) / len(R), 9), 3)}")
    return "\n   ".join(out)


def regular():
    f = PchipInterpolator([-.6, -.48, -.4, .12, .2, .6], [.8, 1, 2.1, 4, 4.2, 5])
    x = np.linspace(-.6, .6, 100001)
    p = np.linspace(.001, .999, 400001)
    h = f(.6 * (1 - p)) / (f(.6 * (1 - p)) + f(-.6 * p)) - p
    i = np.where(np.sign(h[1:]) != np.sign(h[:-1]))[0]
    return (f"margin 0.6, response f(margin) / sum, f positive {f(x).min() > 0} and increasing "
            f"{(np.diff(f(x)) > 0).all()}: resting chances of the winner {np.round(p[i], 3)}")


def memory():
    M = margins(CYCLE, 3) / 9
    out = []
    for b in (4, 5, 6, 8, 15, 30):
        p = logit(M, b)
        w = abs(np.linalg.eigvals(b * (np.diag(p) - np.outer(p, p)) @ M)).max()
        e = 2 / (1 + w * w)
        row = []
        for s in (1, min(1, .9 * e), min(1, 1.1 * e)):
            q = p + .01 * (np.array([.5, .3, .2]) - p)
            for _ in range(3000):
                q = (1 - s) * q + s * softmax(b * M @ q)
            row.append(f"{s:.3f}: {abs(q - p).max():.0e}")
        out.append(f"b={b}: turning speed {w:.2f}, largest step {e:.3f}; distance after 3000 rounds by step {row}")
    return "\n   ".join(out)


def motion():
    worst = 0
    for _ in range(40):
        m, n = int(rng.integers(3, 5)), int(rng.integers(3, 12))
        M = margins(profile(n, m), m) / n
        b = float(rng.choice([2, 5, 15]))
        p, y = logit(M, b), np.log(rng.dirichlet(np.ones(m)))
        h = .02
        for _ in range(int(20 * b / h)):
            y = y + h * (M @ softmax(y) - y / b)
        worst = max(worst, abs(softmax(y) - p).max())
    return f"40 random starts, time 20 b: largest distance from the logit lottery {worst:.0e}"


def examples():
    out = []
    ballot = {"cycle": np.array([4, 3, 2]) / 9, "middle": np.array([4, 2, 3]) / 9}
    for name, R in (("cycle", CYCLE), ("middle", MIDDLE)):
        M = margins(R, 3) / 9
        for b in (1, 2, 3, 5, 10, 30, 100, 1000):
            out.append(f"{name} b={b}: {np.round(logit(M, b), 3)}, from the random ballot "
                       f"{np.round(logit(M, b, ballot[name]), 3)}")
    return "\n   ".join(out)


def lotteries():
    U = np.array([[2, 0, 0], [2, 0, 2], [0, 2, 1], [0, 0, 2]])
    w = np.array([10, 10, 10, 1]) / 31
    out = []
    for k in (12, 24):
        G = np.array([(i, j, k - i - j) for i in range(k + 1) for j in range(k + 1 - i)])
        V = G @ U.T
        K = sum(w[i] * np.sign(V[:, i][:, None] - V[:, i][None]) for i in range(4))
        for b in (5, 20, 80):
            p = np.ones(len(G)) / len(G)
            for _ in range(4000):
                p = p + .02 * (softmax(b * K @ p) - p)
            g = K @ p
            res = abs(softmax(b * g) - p).sum()
            worst = max(((g > e).mean() / np.exp(-b * e) for e in np.linspace(.001, 1, 400)))
            out.append(f"grid 1/{k}, b={b}: residue {res:.0e}, largest margin against {g.max():.3f}, "
                       f"share beating by more than e, as a part of exp(-b e): at most {worst:.2f}")
    return "\n   ".join(out)


PARTS = dict(limit=limit, loss=loss, rows=rows, voters=voters, regular=regular, memory=memory,
             motion=motion, examples=examples, lotteries=lotteries)


def run(name):
    return name, PARTS[name]()


if __name__ == "__main__":
    if len(sys.argv) > 1:
        print(PARTS[sys.argv[1]]())
    else:
        from multiprocessing import Pool
        with Pool(min(4, os.cpu_count() or 1)) as pool:
            for name, text in pool.imap(run, PARTS):
                print(f"{name}\n   {text}", flush=True)
