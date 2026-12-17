"""Bounds on the loss of approval voters who reply to beliefs about ties (What a Leader Can
Lose under Approval, Section 1).

A voter approves y when the sum over z of P(y ties z)(u_y - u_z) is positive. The candidate a has at
least the tally of b, the candidate with the largest total utility.

1. The bounds as linear programs: for given tie weights the largest loss over all electorates whose
   utilities lie on a grid, against 1/(1 + kappa) for any number of candidates (here four), and
   max(1/2, 1 - kappa) and 3/4 for three candidates.
2. The self-confirming polls of the smooth model with three candidates (smooth_fixed_points.py), on
   random electorates: whether the ties are ordered as the tallies, the bound that the tie weights
   give at each, and the loss.
3. A search for self-confirming polls with a large loss: random electorates with extreme values,
   improved by random steps; the loss of the maximal lottery in the same electorate.

Needs numpy and scipy. Takes about six minutes.
"""
import itertools
import sys

import numpy as np
from scipy.optimize import linprog

from smooth_fixed_points import (belief, fixed_points, log_tie, margins, maximal_lottery, poll,
                                utilities)


def approvals(u, P, tie):
    """Approval vectors that are best replies; tie: indifferent candidates are left free."""
    m = len(u)
    d = [sum(P[y][z] * (u[y] - u[z]) for z in range(m) if z != y) for y in range(m)]
    opts = [(1,) if x > 1e-9 else (0,) if x < -1e-9 else (0, 1) for x in d]
    return itertools.product(*opts)


def worst(P, grid, lowest=False, leads=False):
    """Largest mean of u_1 - u_0 with T_0 >= T_1 (T_2 >= T_1 if lowest, T_0 >= T_2 if leads)."""
    m = len(P)
    c, g1, g2, g3 = [], [], [], []
    for u in itertools.product(grid, repeat=m):
        for a in approvals(u, P, True):
            c.append(u[0] - u[1])
            g1.append(a[1] - a[0])
            g2.append(a[1] - a[2])
            g3.append(a[2] - a[0])
    A = [g1] + ([g2] if lowest else []) + ([g3] if leads else [])
    r = linprog(c, A_ub=np.array(A, float), b_ub=[0] * len(A), A_eq=np.ones((1, len(c))), b_eq=[1])
    return -r.fun


def sym(m, d):
    P = np.zeros((m, m))
    for (i, j), v in d.items():
        P[i, j] = P[j, i] = v
    return P


def part1(rng):
    gap = []
    grid = [0, .25, 1 / 3, .5, 2 / 3, .75, 1]
    for _ in range(40):
        P = sym(4, {p: rng.exponential() for p in itertools.combinations(range(4), 2)})
        k = min(P[0, 1] / P[0].sum(), P[0, 1] / P[1].sum())
        w = worst(P, grid)
        assert w <= 1 / (1 + k) + 1e-7
        gap.append(1 / (1 + k) - w)
    for k in (.5, 1 / 3):   # a meets c, b meets d: the utilities of the sharp example lie on the grid
        P = sym(4, {(0, 1): k, (0, 2): 1 - k, (1, 3): 1 - k, (2, 3): 1e-6})
        g = sorted({0, 1, k / (1 + k), 1 / (1 + k)})
        print(f"1. four candidates, kappa {k:.3f}: largest loss {worst(P, g):.4f}, bound {1 / (1 + k):.4f}")
    print(f"1. four candidates, 40 random ties: bound holds, smallest distance {min(gap):.3f}")
    grid = np.linspace(0, 1, 13)
    for _ in range(40):
        P = sym(3, {p: rng.exponential() + .01 for p in itertools.combinations(range(3), 2)})
        k = min(P[0, 1] / P[0].sum(), P[0, 1] / P[1].sum())
        assert worst(P, grid) <= max(.5, 1 - k) + 1e-7
        if P[1, 2] <= P[0, 1]:
            assert worst(P, grid, True) <= .75 + 1e-7
    P = sym(3, {(0, 1): 1e-4, (1, 2): 1e-4, (0, 2): 1})
    print(f"1. three candidates, b lowest, ties 1, 1, 10000: largest loss {worst(P, [0, 1e-3, .5, 1], True, True):.4f}"
          " (bound 0.75)")
    P = sym(3, {(0, 1): 1, (1, 2): 4, (0, 2): 4})
    print(f"1. three candidates, ties 1, 4, 4, a leads: largest loss {worst(P, [0, .2, .8, 1], leads=True):.4f}"
          " (bound 0.80)")
    P = sym(3, {(0, 1): 1, (1, 2): 1, (0, 2): 1})
    print(f"1. three candidates, equal ties, a leads: largest loss {worst(P, [0, .5, 1], leads=True):.4f}"
          " (bound 0.50)")


def at_poll(x, w, s, ab):
    """Leader's loss, the bound from the tie weights, whether ties are ordered as tallies."""
    p = poll(w, np.clip(x, 0, 1))
    t, C = belief(p, s)
    L = {frozenset(q): log_tie(t, C, *q) for q in ((0, 1), (0, 2), (1, 2))}
    top = max(L.values())
    P = {k: np.exp(v - top) for k, v in L.items()}
    T = np.array([p @ [float(c in b) for b in
                       [(), (0,), (1,), (2,), (0, 1), (1, 2), (0, 2), (0, 1, 2)]] for c in range(3)])
    o = list(np.argsort(-t))
    u = utilities(w, ab)
    a, b = int(np.argmax(T)), int(np.argmax(u))
    f = lambda x, y: P[frozenset((x, y))]
    ordered = f(o[0], o[1]) >= f(o[0], o[2]) >= f(o[1], o[2])
    if a == b:
        return 0.0, 0.0, ordered, 0
    c = 3 - a - b
    k = min(f(a, b) / (f(a, b) + f(a, c)), f(a, b) / (f(a, b) + f(b, c)))
    bound = max(.5, 1 - k)
    rank = 2 if T[b] >= T[c] else 3
    if rank == 3 and f(b, c) <= f(a, b):
        bound = min(bound, .75)
    return u[b] - u[a], bound, ordered, rank


def electorate(rng, kind):
    w = np.zeros(6)
    if kind == 'cycle':
        w[[0, 3, 4]] = rng.dirichlet([1] * 3)
    else:
        w = rng.dirichlet([1] * 6)
    return w, rng.choice([.5, 1, 3], (6, 2))


def part2(rng, cells):
    for kind in ('cycle', 'all rankings'):
        for s in (20, 85, 1000):
            n = order = second = third = trivial = 0
            most = 0
            for _ in range(cells):
                w, ab = electorate(rng, kind)
                for x in fixed_points(w, s, ab, rng, 8):
                    loss, bound, ok, rank = at_poll(x, w, s, ab)
                    assert loss <= bound + 1e-9
                    n += 1
                    order += ok
                    second += rank == 2
                    third += rank == 3
                    trivial += bound > .75 + 1e-9
                    most = max(most, loss)
            print(f"2. {kind}, s = {s}: {n} polls, ties ordered as tallies at {order};",
                  f"best candidate second {second}, third {third}; bound above 3/4 at {trivial};",
                  f"largest loss {most:.3f}")
            sys.stdout.flush()


def part3(rng, rounds):
    for s in (20, 85, 1000):
        best = (-1,)
        pool = []
        for _ in range(60):
            w = rng.dirichlet([.5] * 6)
            ab = np.exp(rng.uniform(-3, 3, (6, 2)))
            pool.append((w, ab))
        def value(w, ab):
            v = (-1,)
            for x in fixed_points(w, s, ab, rng, 4):
                r = at_poll(x, w, s, ab)
                assert r[0] <= r[1] + 1e-9
                if r[0] > v[0]:
                    v = r
            return v
        scored = sorted(((value(*e), i) for i, e in enumerate(pool)), key=lambda z: -z[0][0])[:4]
        for v, i in scored:
            w, ab = pool[i]
            for k in range(rounds):
                h = .5 if k < rounds / 2 else .15
                w2 = w * np.exp(h * rng.normal(size=6))
                w2 /= w2.sum()
                ab2 = np.clip(ab * np.exp(h * rng.normal(size=(6, 2))), .02, 60)
                v2 = value(w2, ab2)
                if v2[0] > v[0]:
                    v, w, ab = v2, w2, ab2
            if v[0] > best[0]:
                best = v + (w, ab)
        u = utilities(best[4], best[5])
        ml = u.max() - maximal_lottery(margins(best[4])) @ u
        print(f"3. s = {s}: largest loss found {best[0]:.3f}, bound there {best[1]:.3f}, ordered {best[2]},",
              f"best candidate at place {best[3]}, loss of the maximal lottery {ml:.3f}; weights {np.round(best[4], 3)},",
              f"mean middle values {np.round(best[5][:, 0] / best[5].sum(1), 2)}")
        sys.stdout.flush()


if __name__ == '__main__':
    rng = np.random.default_rng(4)
    part1(rng)
    part2(rng, 60)
    part3(rng, 150)
