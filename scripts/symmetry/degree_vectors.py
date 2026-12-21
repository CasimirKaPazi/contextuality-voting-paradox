"""Which degree vectors a unanimous rule with small steps can have, for three alternatives.

Used in notes/loops/more-than-loops.md, Section 8c, after Proposition 13. The six rankings of three alternatives are
the places of a hexagon, numbered 0 to 5 around it. A rule gives every profile of n places a place, moves it by at
most one place when one voter moves one place, and gives a unanimous profile its common place. The degree of a
voter is the winding of the result while that voter goes once round the hexagon.

The criterion (proved in the note): d occurs exactly when every |d_i| <= 1 and the number n0 of voters of degree 0
is at least need(D mod 6), D the sum of the degrees, with need = 0, 5, 5, 4, 3, 4 for D = 1, 0, 2, 3, 4, 5.

1. Sufficiency: for every vector that the criterion allows, up to the order of the voters and n <= 6, the rule
   built in the proof (the smallest 1-Lipschitz extension of the heights on the diagonal) is checked on every
   profile: small steps, unanimity, and the degree of every voter at every position of the others.
2. Necessity: for every vector with entries in {-1, 0, 1} that the criterion excludes, a SAT solver finds
   no rule, n <= 6. As a control it finds rules for all allowed vectors.
3. The fewest voters for a rule that treats all voters alike: 5 (degrees all 0, or all -1), from the criterion;
   the rule built in 1 is symmetric in the voters when the degrees are equal, and this is checked.

Needs numpy and python-sat. Takes a few minutes.
"""
import itertools
import subprocess
import sys

import numpy as np

NEED = {1: 0, 0: 5, 2: 5, 3: 4, 4: 3, 5: 4}


def allowed(d):
    return all(abs(x) <= 1 for x in d) and d.count(0) >= NEED[sum(d) % 6]


def diagonal_heights(d):
    """E on the hexagon with E(a) = (1 - D) a mod 6 and steps of at most n0, closing up; H(a) = D a + E(a)."""
    D, n0 = sum(d), d.count(0)
    c = (1 - D) % 6
    reps = [s for s in range(-n0, n0 + 1) if s % 6 == c]
    for steps in itertools.product(reps, repeat=6):
        if sum(steps) == 0:
            E = [0]
            for s in steps[:5]:
                E.append(E[-1] + s)
            return [D * a + E[a] for a in range(6)]
    return None


def build(d):
    """The smallest 1-Lipschitz extension g of the heights on the points a(1, ..., 1) + 6k, read mod 6."""
    n = len(d)
    H = diagonal_heights(d)
    grid = np.array(list(itertools.product(range(6), repeat=n)))
    best = np.full(len(grid), 10 ** 9)
    for a in range(6):
        tot = np.full(len(grid), H[a])
        for i in range(n):
            # min over k of 6 d_i k + |x_i - a - 6k|
            cand = np.stack([6 * d[i] * k + np.abs(grid[:, i] - a - 6 * k) for k in range(-2, 3)])
            tot = tot + cand.min(axis=0)
        best = np.minimum(best, tot)
    return grid, best


def check(d):
    n = len(d)
    grid, g = build(d)
    f = {tuple(p): int(v) % 6 for p, v in zip(grid, g)}
    for p, v in f.items():
        for i in range(n):
            q = list(p); q[i] = (q[i] + 1) % 6
            if (f[tuple(q)] - v) % 6 not in (0, 1, 5):
                return "steps"
    if any(f[(a,) * n] != a for a in range(6)):
        return "unanimity"
    for p in f:
        for i in range(n):
            w, cur = 0, list(p)
            for _ in range(6):
                nxt = cur.copy(); nxt[i] = (nxt[i] + 1) % 6
                s = (f[tuple(nxt)] - f[tuple(cur)]) % 6
                w += {0: 0, 1: 1, 5: -1}[s]
                cur = nxt
            if w != 6 * d[i]:
                return "degree"
    if len(set(d)) == 1:
        for p, v in f.items():
            if n > 1 and f[(p[1], p[0]) + p[2:]] != v:
                return "symmetry"
            if f[tuple(p[1:] + p[:1])] != v:
                return "symmetry"
    return "ok"


def sat_feasible(d):
    """Is there a rule with small steps, unanimity and the degrees d? A SAT encoding with one variable for
    each profile and place; the winding of voter i is fixed on its loop with the others at place 0, which is
    enough, since the degree does not depend on where the others stand."""
    from pysat.solvers import Cadical153
    n = len(d)
    P = list(itertools.product(range(6), repeat=n))
    idx = {p: k for k, p in enumerate(P)}
    var = lambda p, v: 6 * idx[p] + v % 6 + 1
    top = [6 * len(P)]

    def new():
        top[0] += 1
        return top[0]
    cl = []
    for p in P:
        cl.append([var(p, v) for v in range(6)])
        cl += [[-var(p, v), -var(p, w)] for v in range(6) for w in range(v + 1, 6)]
        for i in range(n):
            q = list(p); q[i] = (q[i] + 1) % 6; q = tuple(q)
            for v in range(6):
                cl.append([-var(p, v), var(q, v - 1), var(q, v), var(q, v + 1)])
                cl.append([-var(q, v), var(p, v - 1), var(p, v), var(p, v + 1)])
    for a in range(6):
        cl.append([var((a,) * n, a)])
    for i in range(n):
        loop = []
        for t in range(7):
            p = [0] * n; p[i] = t % 6
            loop.append(tuple(p))
        if d[i] in (1, -1):
            for t in range(1, 6):
                for v in range(6):
                    cl.append([-var(loop[0], v), var(loop[t], v + d[i] * t)])
        elif d[i] == 0:
            for sgn in (1, -1):
                us = [new() for _ in range(6)]
                for t in range(6):
                    for v in range(6):
                        cl.append([-var(loop[t], v), -var(loop[t + 1], v + sgn), us[t]])
                cl.append([-u for u in us])
        else:
            return False
    with Cadical153(bootstrap_with=cl) as S:
        return S.solve()


def vectors(n):
    seen = set()
    for d in itertools.product((1, 0, -1), repeat=n):
        key = tuple(sorted(d, reverse=True))
        if key not in seen:
            seen.add(key)
            yield list(key)


def part1():
    for n in range(1, 7):
        res = [(tuple(d), check(d)) for d in vectors(n) if allowed(d)]
        bad = [r for r in res if r[1] != "ok"]
        print(f"1. n = {n}: {len(res)} allowed vectors up to order, rules built and checked, failures {bad};"
              f" sums {sorted(set(sum(d) for d, _ in res))}", flush=True)


def part2():
    for n in range(1, 7):
        res = [(tuple(d), sat_feasible(d)) for d in vectors(n) if not allowed(d)]
        print(f"2. n = {n}: excluded vectors {len(res)}, rule found for {[d for d, r in res if r]}", flush=True)
    ctrl = [(tuple(d), sat_feasible(d)) for n in range(1, 7) for d in vectors(n) if allowed(d)]
    print(f"2. control, allowed vectors up to n = 6: {len(ctrl)}, rule found for all {all(r for _, r in ctrl)}",
          flush=True)


def part3():
    for n in range(1, 9):
        eq = [d for d in ([1] * n, [0] * n, [-1] * n) if allowed(d)]
        print(f"3. n = {n}: equal degrees allowed {[d[0] for d in eq]}")


if __name__ == '__main__':
    part3()
    part1()
    part2()
