"""Who may stop a proposal (notes/alignment/false-alarms.md).

Members j = 1..n see a proposal; r_j are their odds of regard for those outside. It takes h of them to stop it.
A taking yields k times what it costs its target; stopping a good proposal yields k2 times what it costs those
who would have had it. Both yields can be divided among those who are needed.

1. Both errors are barred at h exactly when m(k2) <= h <= n + 1 - m(k), with m(x) the least number of members
   whose odds are certain to add up to more than x: against a linear programme for every set of members.
2. Unknown regards: chances of both errors at the best division, on equal offers to any number of members,
   against Hoeffding's bound; one voice, a third, half; one shared draw.
3. One voice, and a new proposer drawn after each stop, the talk ending with chance 1 - d in a fallback f:
   values from iterating the game against f_j + q_j (T - sum f), T = S + max(k - R, 0) L.
Run: python3 false_alarms.py   (seconds)
"""
import itertools
import random
from fractions import Fraction as Q
from math import ceil, exp

import numpy as np
from scipy.optimize import linprog
from scipy.stats import binom


def bought(r, k):
    """can a yield k (cost 1) be divided so that each of these members, weighing cost and part, goes along?"""
    a = [x / (1 + x) for x in r]                      # goal of j: (1 - a) b - a >= 0
    res = linprog([1] * len(r), A_ub=[[-float(1 - a[i]) if i == j else 0 for j in range(len(r))] for i in range(len(r))],
                  b_ub=[-float(x) for x in a], bounds=[(None, None)] * len(r))
    return res.fun <= float(k) + 1e-9


def part1():
    rng = random.Random(1); both = none = 0
    for _ in range(250):
        n = rng.randint(2, 5); r = [Q(rng.choice([0, 1, 2, 3, 5, 9]), 4) for _ in range(n)]
        k, k2 = Q(rng.randint(0, 9), 7), Q(rng.randint(0, 9), 7); s = sorted(r)
        m = lambda x: next((i for i in range(n + 1) if sum(s[:i]) > x), n + 1)
        ok = []
        for h in range(1, n + 1):
            taking = any(bought(c, k) for c in itertools.combinations(r, n + 1 - h))
            alarm = any(bought(c, k2) for c in itertools.combinations(r, h))
            if not taking and not alarm: ok.append(h)
        assert ok == list(range(max(1, m(k2)), n + 2 - m(k)))
        if ok: assert 2 * r.count(0) < n
        both += bool(ok); none += not ok
    print(f"1. 250 cases: some h bars both errors in {both}, none does in {none}; the range of h as stated")


def part2():
    # odds: 0 with chance z, else a uniform on [0, 1/2]; F(x) = chance that odds <= x
    z = 0.2; F = lambda x: 1.0 if x >= 1 else z + (1 - z) * 2 * x / (1 + x)
    def bought_chance(n, need, k):          # best over: the same offer k/m to m members, nothing to the others
        best = 0
        for m in range(0, n + 1):
            p = F(k / m) if m else 0
            a = binom.pmf(np.arange(m + 1), m, p); b = binom.sf(need - 1 - np.arange(m + 1), n - m, z)
            best = max(best, float(a @ b))
        return best
    print(f"2. chance {z} of no regard, k = k2 = 1; chance that a taking passes / a good proposal is stopped")
    for n in (5, 15, 45, 135, 405):
        row = []
        for name, h in (("one voice", 1), ("a third", ceil(n / 3)), ("half", ceil(n / 2))):
            row.append(f"{name} {bought_chance(n, n + 1 - h, 1):.1e} / {bought_chance(n, h, 1):.1e}")
        print(f"   n={n:4d}: " + ";  ".join(row))
        th = .5; h = ceil(th * n)
        for need, t in ((n + 1 - h, lambda e: 1 - th - F(e) - 1 / (e * n)), (h, lambda e: th - F(e) - 1 / (e * n))):
            top = max(max(0, t(e)) for e in np.linspace(.001, .99, 500))
            assert bought_chance(n, need, 1) <= exp(-2 * n * top ** 2) + 1e-12
    print(f"   one draw shared by all: at least {z} for both errors, at every n and h")


def part3():
    rng = np.random.default_rng(3); worst = 0; stop = 0
    for _ in range(400):
        n = rng.integers(2, 6); q = rng.dirichlet(np.ones(n)); f = rng.uniform(-1, 2, n); r = rng.uniform(0, .8, n)
        if rng.random() < .3: q[0] = 0; q /= q.sum()
        S, L, k, d = rng.uniform(0, 6), rng.uniform(0, 3), rng.uniform(0, 2), rng.uniform(0, .9)
        V = rng.uniform(-3, 3, n)
        for _ in range(400):
            c = (1 - d) * f + d * V; new = np.zeros(n)
            for i in range(n):              # best passing offer of i: taking l in {0, L}, others get exactly c_j
                own = max(S + (k - r.sum()) * l - (c.sum() - c[i]) for l in (0, L))
                u = c.copy(); u[i] = max(own, c[i]); new += q[i] * u
            V = new
        T = S + max(k - r.sum(), 0) * L
        worst = max(worst, abs(V - (f + q * max(T - f.sum(), 0))).max()); stop += T < f.sum()
    assert worst < 1e-9
    print(f"3. 400 games ({stop} end in the fallback): values f_j + q_j max(T - sum f, 0), error {worst:.0e}; no d in it")


part1(); part2(); part3()
