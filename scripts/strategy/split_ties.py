"""A poll led by a Condorcet winner whose second lies above the middle between the leader and the third.

Used in notes/strategy/strategic-information/loss-under-approval.md, Section 4, after Proposition 9. Normal errors of
the same width s for all tallies; voters weigh ties of two candidates at the top.

1. The share of the third's ties that are with the leader, by integration in log space for widths down to 0.002,
   against the limit (2 T_c - T_r - T_x) / (T_c + T_r - 2 T_x); and, for a poll whose second lies below the middle,
   that the share tends to 1.
2. Three camps, c > x > r (0.55), r > x > c (0.30), r > c > x (0.15), with c the Condorcet winner: the best replies
   to the latest poll from the poll of the leader rule, which cycle with period three and give the lead to x once in
   each period, and the replies to the mean of all earlier polls.

Needs numpy and scipy. Takes under a minute.
"""
import itertools

import numpy as np
from scipy.special import logsumexp
from scipy.stats import norm

L = np.linspace(-1, 2, 300001)


def log_tie(a, b, others, s):
    """Log of the density that a and b tie at the top with the others below, up to a common constant."""
    g = norm.logpdf(L, a, s) + norm.logpdf(L, b, s)
    for c in others:
        g = g + norm.logcdf(L, c, s)
    return logsumexp(g)


def ties(T, s):
    """Pairwise ties at the top, each row scaled by its largest entry."""
    m = len(T)
    lp = np.full((m, m), -np.inf)
    for a, b in itertools.combinations(range(m), 2):
        lp[a, b] = lp[b, a] = log_tie(T[a], T[b], [T[c] for c in range(m) if c not in (a, b)], s)
    return np.exp(lp - lp.max(axis=1, keepdims=True))


def reply(U, w, T, s):
    P = ties(T, s)
    out = np.zeros(len(T))
    for u, wt in zip(U, w):
        for y in range(len(T)):
            if sum(P[y, z] * (u[y] - u[z]) for z in range(len(T)) if z != y) > 0:
                out[y] += wt
    return out


def part1():
    for c, r, x in ((.55, .45, .30), (.6, .5, .2), (.7, .45, .15), (.5, .45, .44)):
        shares = []
        for s in (.02, .01, .005, .002):
            a, b = log_tie(x, c, [r], s), log_tie(x, r, [c], s)
            shares.append(round(float(1 / (1 + np.exp(b - a))), 4))
        limit = (2 * c - r - x) / (c + r - 2 * x) if 2 * r > c + x else 1
        print(f"1. poll {c, r, x}, second above the middle {2 * r > c + x}: share of the third's ties with the leader,"
              f" widths 0.02 to 0.002: {shares}; limit {limit:.4f}", flush=True)


def part2():
    U = np.array([[1, 0, .9], [0, 1, .2], [.5, 1, 0]])   # candidates c, r, x
    w = np.array([.55, .30, .15])
    print("2. total utilities (c, r, x):", np.round(w @ U, 3))
    for s in (.02, .01, .005, .002):
        T, seq = np.array([.55, .45, .30]), []
        for _ in range(6):
            T = reply(U, w, T, s)
            seq.append(tuple(float(v) for v in np.round(T, 2)))
        print(f"2. width {s}, replies to the latest poll from (0.55, 0.45, 0.30): {seq}", flush=True)
    for s in (.01, .005):
        hist, leads = [np.array([.55, .45, .30])], []
        for _ in range(60):
            T = reply(U, w, np.mean(hist, axis=0), s)
            hist.append(T)
            leads.append(int(np.argmax(T)))
        print(f"2. width {s}, replies to the mean of all polls: leaders (c, r, x) of the last 40 replies"
              f" {[leads[20:].count(i) for i in range(3)]}", flush=True)


if __name__ == '__main__':
    part1()
    part2()
