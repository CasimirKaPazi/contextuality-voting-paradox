"""Corners of the weights: three earlier figures of the kind "nothing larger was found", tested again.

Used in notes/strategy/strategic-information/loss-by-method.md, Section 2, and loss-under-approval.md,
Section 2.

1. Instant runoff with three candidates (the linear programme of loss_by_method.py, part 2), every
   weight at one of four levels from 1e-6 to 100: the largest loss by the expected winners of the
   finals of b, and the largest excess over the bound of Proposition 4 where its condition holds.
2. The same where the condition on the final of L and R fails (e_R >= e_L + 2 f_LR): a climb from
   random weights, for the largest excess over the bound and for the largest loss.
3. Approval with ties ordered as the tallies. For three to eight candidates the family that reaches
   1 - 1/(m - 1)^2: its replies and its loss. For four candidates, the largest loss by linear
   programme over all patterns of ties at five levels that are ordered as the tallies.
Run: python3 corner_checks.py   (numpy, scipy; about three minutes; set OMP_NUM_THREADS=1)
"""
import itertools

import numpy as np
from scipy.optimize import linprog

from loss_by_method import irv_lp, L, R, B

U = np.array(list(itertools.product([0, .02, .1, .25, .5, .75, .9, .98, 1.], repeat=3)))
KEYS = ((L, R), (L, B), (R, B))


def bound(e, f):
    phi = f[(R, B)] / (e[(R, B)] + e[(L, B)] / 2)
    psi = phi / (1 + phi)
    return max(1 / 4 + psi / 2, 1 / 3 + psi / 3)


def part1():
    levels = [1e-6, 1e-2, 1, 100]
    for wl, wr, name in ((B, B, "b wins both its finals"), (L, B, "b loses to L only"),
                         (B, R, "b loses to R only"), (L, R, "b loses both")):
        top, inside = 0, -1
        for ev in itertools.product(levels, repeat=3):
            for fv in itertools.product(levels, repeat=3):
                e, f = dict(zip(KEYS, ev)), dict(zip(KEYS, fv))
                v = irv_lp(U, e, f, {(L, R): L, (L, B): wl, (R, B): wr})
                if v is None:
                    continue
                top = max(top, v)
                if (wl, wr) == (B, B) and e[(R, B)] < e[(L, B)] + 2 * f[(L, R)]:
                    inside = max(inside, v - bound(e, f))
        print(f"1. {name}: largest loss {top:.3f}" + (f"; largest excess over the bound where its condition holds"
                                                     f" {inside:.4f}" if (wl, wr) == (B, B) else ""))


def part2(rng):
    def value(x):
        e, f = dict(zip(KEYS, x[:3])), dict(zip(KEYS, x[3:]))
        if e[(R, B)] < e[(L, B)] + 2 * f[(L, R)]:
            return None
        v = irv_lp(U, e, f, {(L, R): L, (L, B): B, (R, B): B})
        return None if v is None else (v - bound(e, f), v)
    best = [0, 0]
    for start in range(12):
        x = 10 ** rng.uniform(-4, 1, 6)
        x[2] = x[1] + 2 * x[3] + 10 ** rng.uniform(-3, 1)
        r = value(x)
        if r is None:
            continue
        for _ in range(500):
            y = x * 10 ** rng.normal(0, .3, 6)
            s = value(y)
            if s and s[start % 2] > r[start % 2]:
                r, x = s, y
        best = [max(best[0], r[0]), max(best[1], r[1])]
    print(f"2. where the condition fails: largest excess over the bound {best[0]:.3f}, largest loss {best[1]:.3f}")


def gains(P, u):
    return P.sum(1) * u - P @ u


def part3():
    eps, delta, eta = 1e-3, 1e-4, 1e-4
    for m in range(3, 9):
        q = m - 1                                    # candidates 0 .. q-1 besides b = q; the leader is 0
        P = np.ones((m, m)) - np.eye(m)
        P[q, :] = P[:, q] = delta
        P[q, q] = 0
        camps = []
        for j in range(1, q):
            u = np.full(m, eps)
            u[j], u[q] = 0, 1
            camps.append(u)
        u = np.ones(m)
        u[0], u[q] = 0, 1 - 1 / q - eta
        camps.append(u)
        A = np.array([gains(P, u) > 0 for u in camps])
        ok = all(list(A[j - 1]) == [i != j for i in range(m)] for j in range(1, q)) \
            and list(A[-1]) == [False] + [True] * (q - 1) + [False]
        tallies = A.mean(0)
        loss = np.mean([u[q] - u[0] for u in camps])
        print(f"3. {m} candidates: replies as stated {ok}; tallies {np.round(tallies, 3)}; loss {loss:.4f};"
              f" 1 - 1/(m - 1)^2 = {1 - 1 / q ** 2:.4f}")
    pairs = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    grid = [0, 1e-3, 1 / 3, 2 / 3, 1 - 1e-3, 1]
    best = 0
    for lv in itertools.product([1, .1, .01, .001, 1e-5], repeat=6):
        p = dict(zip(pairs, lv))
        if not (p[0, 1] >= p[0, 2] >= p[0, 3] and p[0, 1] >= p[1, 2] >= p[1, 3]
                and p[0, 2] >= p[1, 2] >= p[2, 3] and p[0, 3] >= p[1, 3] >= p[2, 3]):
            continue
        P = np.zeros((4, 4))
        for (x, y), v in p.items():
            P[x, y] = P[y, x] = v
        for b in (1, 2, 3):
            c, G = [], []
            for u in itertools.product(grid, repeat=4):
                d = gains(P, np.array(u))
                opts = [(1,) if x > 1e-12 else (0,) if x < -1e-12 else (0, 1) for x in d]
                for A in itertools.product(*opts):
                    c.append(u[0] - u[b])
                    G.append([A[i + 1] - A[i] for i in range(3)])
            r = linprog(c, A_ub=np.array(G, float).T, b_ub=np.zeros(3), A_eq=np.ones((1, len(c))), b_eq=[1])
            best = max(best, -r.fun)
    print(f"3. four candidates, all ordered patterns of ties at five levels: largest loss {best:.4f}; 8/9 = {8 / 9:.4f}")


if __name__ == "__main__":
    part1()
    part2(np.random.default_rng(2))
    part3()
