"""Laslier's model with voters who neglect ties of three or more candidates (Laslier 2009, equation (1)).

ballot_mistakes.py computes exact best replies, which count every tie. The published paper has voters
who reason on the pivot events pivot(n, {x, y}) of two candidates only: x and y within one vote of
each other at the top of the others' recorded tallies, every other candidate at least two votes below.
Here the value of a ballot is summed over these events alone, with the voter's own marks recorded
with probability 19/20 each, in exact arithmetic.

1. Four candidates with shares 0.55, 0.45, 0.35, 0.20: for random utilities, how often the best
   ballot is the leader rule's, and how often it contains the leader rule's ballot and more.
2. The profile of *Plurality and Approval*, Section 8, in which the Condorcet winner c is the
   lukewarm second choice of two camps: the tally of these voters' best replies to the poll
   (a1, a2, c) = (56, 44, 10) per 100, and the best ballot of each type beside the exact one.
Run: python3 two_way_ties.py   (pure Python; about a second)
"""
import itertools
import random
from fractions import Fraction

import ballot_mistakes as bm

DEN, KEPT, LOST = bm.DEN, bm.KEPT, bm.LOST


def pair_events(counts):
    """Numerators of P(S_y = S_x + d, every other tally below max - 1) for each pair and d in -1, 0, 1."""
    pm = [bm.pmf_lost(n) for n in counts]
    cdf, _ = bm.cdfs(pm)
    m, out = len(counts), {}
    for x in range(m):
        for y in range(x + 1, m):
            for d in (-1, 0, 1):
                tot = 0
                for sx, px in enumerate(pm[x]):
                    sy = sx + d
                    if not 0 <= sy < len(pm[y]):
                        continue
                    M, term = max(sx, sy), px * pm[y][sy]
                    for k in range(m):
                        if k not in (x, y):
                            term *= cdf[k][M - 1] if M >= 1 else 0
                    tot += term
                out[(x, y, d)] = tot
    return out


def value(b, u, events):
    tot = Fraction(0)
    for (x, y, d), w in events.items():
        if w == 0:
            continue
        for rx in ((0, 1) if b[x] else (0,)):
            for ry in ((0, 1) if b[y] else (0,)):
                p = Fraction(1)
                if b[x]:
                    p *= Fraction(KEPT if rx else LOST, DEN)
                if b[y]:
                    p *= Fraction(KEPT if ry else LOST, DEN)
                diff = -d + rx - ry
                util = u[x] if diff > 0 else u[y] if diff < 0 else Fraction(u[x] + u[y], 2)
                tot += w * p * util
    return tot


def best(counts, u):
    events = pair_events(counts)
    ballots = list(itertools.product((0, 1), repeat=len(counts)))
    vals = [value(b, u, events) for b in ballots]
    top = max(vals)
    return [b for b, v in zip(ballots, vals) if v == top]


def main():
    random.seed(1)
    shares = (0.55, 0.45, 0.35, 0.20)
    print("1. Best replies that neglect ties of three or more, four candidates, random utilities:")
    for N in (40, 160, 640):
        c = [round(s * N) for s in shares]
        T, same, more = 40, 0, 0
        for _ in range(T):
            u = random.sample(range(1, 1000), 4)
            lr = [int(u[x] > u[0]) for x in range(4)]
            lr[0] = int(u[0] > u[1])
            b = best(c, u)
            same += b == [tuple(lr)]
            more += len(b) == 1 and b[0] != tuple(lr) and all(bk >= lk for bk, lk in zip(b[0], lr))
        print(f"   N = {N:4d}: the leader rule's ballot {same}/{T}; that ballot and more candidates {more}/{T}")
    print("2. The Condorcet winner as lukewarm second choice (a1, a2, c):")
    types = [(10, (500, 0, 1000)), (42, (0, 1000, 250)), (42, (1000, 0, 400)),
             (4, (1000, 500, 0)), (2, (500, 1000, 0))]
    ballots = list(itertools.product((0, 1), repeat=3))
    for R in (1, 4, 8):
        poll, tally = [56 * R, 44 * R, 10 * R], [0, 0, 0]
        for w, u in types:
            b = best(poll, list(u))
            assert len(b) == 1
            tally = [t + w * R * bk for t, bk in zip(tally, b[0])]
        print(f"   N = {100 * R}: poll {poll}, tally {tally}, self-confirming: {tally == poll}")
    for w, u in types:
        print(f"   utilities {u}: neglecting ties of three {best([56, 44, 10], list(u))[0]}, "
              f"exact {bm.best_replies([56, 44, 10], list(u), ballots)[0]}")
    ev = pair_events([56, 44, 10])
    print(f"   weight of c one vote behind a2 against c one vote behind a1: "
          f"{float(Fraction(ev[(1, 2, -1)], ev[(0, 2, -1)])):.2f}; of an exact tie of c with a1 against "
          f"c one vote behind a1: {float(Fraction(ev[(0, 2, 0)], ev[(0, 2, -1)])):.5f}")


if __name__ == "__main__":
    main()
