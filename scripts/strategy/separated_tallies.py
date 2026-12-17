"""The loss of the leader under approval voting when the tallies are separated.

Used in notes/strategy/strategic-information/loss-under-approval.md, Section 3. Candidates s_1, ..., s_q and b. The camp
of s_i values b at 1, s_i at 0 and the others at h; the camp of b values b at 0 and the others at h.
Each camp approves everybody but its own candidate.

1. The exact play of exact_play.py with 120 voters and more, from the honest poll, from the poll of
   this family, and from starts in which b has more votes: last poll, lottery of winners, loss. The
   maximal lottery is the sure b and loses nothing.
2. Errors with the double exponential (Gumbel) law: the ties of x and y are proportional to
   exp((T_x + T_y)/s), checked by integration; the family confirms itself with gaps of four times
   s, up to eight candidates, and its loss approaches 1 - 1/m.
3. Normal errors: the share of the ties of the two first outside each other, and the share of the
   ties of the others that are with the leader, as the gaps grow.
4. The bound: largest loss of the leader over electorates with utilities on a grid (linear program),
   four candidates with separated tallies, with and without voters who are nearly indifferent
   between the two first.

Needs numpy and scipy. Takes under a minute.
"""
import itertools

import numpy as np
from scipy.optimize import linprog

from two_camps import exact, gains, ties


def family(q, h):
    U = np.full((q + 1, q + 1), float(h))
    for c in range(q):
        U[c, c], U[c, q] = 0, 1
    U[q, q] = 0
    return U


def gumbel(T, s):
    v = np.exp((np.array(T) - max(T)) / s)
    P = np.outer(v, v)
    np.fill_diagonal(P, 0)
    return P


def largest(P, grid, b, apart):
    m = len(P)
    P = P / P.sum(1, keepdims=True)    # each row is one candidate's condition; its scale is free
    c, G = [], []
    for u in itertools.product(grid, repeat=m):
        if abs(u[0] - u[1]) <= apart:
            continue
        d = gains(P, np.array(u))
        opts = [(1,) if x > 1e-12 else (0,) if x < -1e-12 else (0, 1) for x in d]
        for A in itertools.product(*opts):
            c.append(u[0] - u[b])
            G.append([A[i + 1] - A[i] for i in range(m - 1)])
    return -linprog(c, A_ub=np.array(G, float).T, b_ub=np.zeros(m - 1),
                    A_eq=np.ones((1, len(c))), b_eq=[1]).fun


if __name__ == '__main__':
    for size in ([36, 40, 44], [38, 40, 42], [30, 40, 50], [26, 29, 32, 35]):
        size = np.array(size)
        q = len(size) - 1
        T = size.sum() - size
        U = family(q, .1)
        for d in (None, 0, 2, 4, 8):
            p, same, lot, loss, u = exact(U, size, None if d is None else T + np.array([0] * q + [d]), 200)
            print(f"1. camps {size}, {'honest start' if d is None else f'start {T}, b {d} more'}:"
                  f" last poll {p}, winners {np.round(lot, 2)}, loss {loss:.3f}")
    t = np.linspace(-8, 40, 200001)
    T = np.array([1.5, .7, 0, -1])
    F = np.exp(-np.exp(-(t[:, None] - T)))
    f = F * np.exp(-(t[:, None] - T))
    I = np.array([[(f[:, x] * f[:, y] * F[:, [z for z in range(4) if z not in (x, y)]].prod(1)).sum()
                   if x != y else 0 for y in range(4)] for x in range(4)])
    G = gumbel(T, 1)
    assert np.allclose(I / I[0, 1], G / G[0, 1], rtol=1e-6)
    for m in range(3, 9):
        q, s, h = m - 1, 1e-4, .02
        T = q / m + 4 * s * ((m - 1) / 2 - np.arange(m))
        w = 1 - T
        assert abs(w.sum() - 1) < 1e-12
        P, U = gumbel(T, s), family(q, h)
        for c in range(m):
            assert list(gains(P, U[c]) > 0) == [x != c for x in range(m)]
        u = w @ U
        print(f"2. {m} candidates: self-confirming poll, b last, loss {u[q] - u[0]:.3f},"
              f" 1 - 1/m = {1 - 1 / m:.3f}; preferred to the leader by {w[:q].sum():.3f} of the voters")
    for name, T0 in (('equal gaps', [1.5, .5, -.5, -1.5]), ('one far behind', [1.5, .5, -.5, -7.5]),
                     ('one ahead', [4.5, .5, -.5, -1.5])):
        for g in (1, 2, 4):
            T = np.array(T0) * g * (.5 if name != 'equal gaps' else 1)
            P = ties(T)
            eta = max(P[0].sum() / P[0, 1], P[1].sum() / P[1, 0]) - 1
            kap = [P[x, 0] / P[x].sum() for x in (2, 3)]
            print(f"3. normal errors, {name}, tallies {T}: eta {eta:.4f}; share of the ties of the third"
                  f" and the last that are with the leader {np.round(kap, 3)}")
    grid = [0, .02, .25, .5, .75, 1]
    for name, P in (('Gumbel', gumbel([12, 8, 4, 0], 1)), ('normal', ties(np.array([3, 1, -1, -3.])))):
        eta = max(P[0].sum() / P[0, 1], P[1].sum() / P[1, 0]) - 1
        for b in (1, 2, 3):
            k = P[b, 0] / P[b].sum()
            print(f"4. {name} errors, four candidates, eta {eta:.3f}, b at place {b + 1}, kappa {k:.3f}:"
                  f" largest loss {largest(P, grid, b, -1):.3f} in all, {largest(P, grid, b, eta):.3f}"
                  f" without voters nearly indifferent between the first two (bound {1 - k / 2:.3f})")
