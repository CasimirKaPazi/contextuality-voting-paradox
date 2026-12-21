"""Who has to be silent for a taking to pass (notes/alignment/who-has-to-be-silent.md).

A proposal has a common part, worth w_j to each of those who see everything and v to one who does not, and
a taking of l from the latter that yields k*l to be divided among the former. Each of them can stop the
proposal; a share d of the common part can then still be had. Member j gives weight a_j to the payoff of the
one taken from and 1 - a_j to its own; r_j = a_j / (1 - a_j), R their sum, W the sum of the w_j.

1. Some division is let pass by all exactly when (R - k) l <= (1 - d)(W + R v): against a linear programme
   for the division, random cases with exact fractions in the formula.
2. If h of the n members have to speak to stop it (d = 1): passes exactly when the n - h + 1 smallest r_j add
   up to at most k: against all sets of members and a linear programme.
3. Unknown regards, drawn independently: the best chance p of passing over divisions, on a grid, against the
   bound F(2k/n)^ceil(n/2); it does not depend on l. With one draw shared by all members.
4. Regard for all others alike, a_j < 1/2 and k < 1, d = 1: passes exactly when the sum of a_j / (1 - 2 a_j) is
   at most k / (1 - k), against a linear programme.
Run: python3 silent_witnesses.py   (seconds)
"""
import itertools
import random
from fractions import Fraction as Q
from math import ceil

from scipy.optimize import linprog


def lets_pass(a, w, v, l, d, k):
    """is there a division b with total k*l that nobody stops? (goals written out, not the formula)"""
    n = len(a); A, u = [], []
    for j in range(n):
        # (1-a)(w+b) + a(v-l) >= d((1-a)w + a v)
        row = [0.0] * n; row[j] = -float(1 - a[j]); A.append(row)
        u.append(float((1 - a[j]) * w[j] + a[j] * (v - l) - d * ((1 - a[j]) * w[j] + a[j] * v)))
    r = linprog([1] * n, A_ub=A, b_ub=u, bounds=[(None, None)] * n)
    return r.status == 0 and r.fun <= float(k * l) + 1e-9


def part1():
    rng = random.Random(1); seen = [0, 0]; f = lambda m, s=6: Q(rng.randint(0, m * s), s)
    for _ in range(3000):
        n = rng.randint(1, 5); a = [Q(rng.randint(0, 9), 12) for _ in range(n)]; w = [f(3) for _ in range(n)]
        v, l, d, k = f(3), f(8), Q(rng.randint(0, 4), 4), f(3); R = sum(x / (1 - x) for x in a)
        gap = (1 - d) * (sum(w) + R * v) - (R - k) * l
        if gap != 0 and abs(gap) < Q(1, 10 ** 6): continue
        assert lets_pass(a, w, v, l, d, k) == (gap >= 0); seen[gap >= 0] += 1
    print(f"1. 3000 cases, {seen[1]} pass and {seen[0]} do not: the formula agrees with the linear programme")


def part2():
    rng = random.Random(2); n_ok = 0
    for _ in range(400):
        n = rng.randint(2, 5); h = rng.randint(1, n); a = [Q(rng.randint(0, 9), 12) for _ in range(n)]; k = Q(rng.randint(0, 12), 5)
        l = Q(1); r = sorted(x / (1 - x) for x in a); q = n - h + 1
        direct = any(lets_pass([a[j] for j in S], [Q(0)] * q, Q(0), l, Q(1), k) for S in itertools.combinations(range(n), q))
        assert direct == (sum(r[:q]) <= k); n_ok += 1
    print(f"2. {n_ok} cases with a number needed to stop: the cheapest silent set decides")


def part3():
    # regard a uniform on [0, 1/2] except a = 0 with chance z; r = a/(1-a) in [0, 1]
    for z in (0.1, 0.5):
        F = lambda r: 1.0 if r >= 1 else z + (1 - z) * 2 * r / (1 + r)
        out = []
        for n in (1, 2, 4, 8, 16):
            g = 60; best = [1.0] * (g + 1)      # best[t]: largest product with total t/g * k, k = 1
            for _ in range(n): best = [max(best[t - s] * F(s / g) for s in range(t + 1)) for t in range(g + 1)]
            bound = F(2 / n) ** ceil(n / 2); assert best[g] <= bound + 1e-12
            out.append(f"n={n}: {best[g]:.1e} (bound {bound:.1e}, one shared draw {F(1 / n):.2f})")
        print(f"3. nobody cares with chance {z}, a pure transfer (k = 1): " + "; ".join(out))


def part4():
    rng = random.Random(4); count = [0, 0]
    for _ in range(1500):
        n = rng.randint(1, 5); a = [Q(rng.randint(0, 11), 24) for _ in range(n)]; k = Q(rng.randint(0, 11), 12)
        # (1-a_j) b_j + a_j (sum of the others' parts - l) >= 0, parts adding up to k*l, l = 1
        A = [[-float(1 - a[j]) if i == j else -float(a[j]) for i in range(n)] for j in range(n)]
        r = linprog([0] * n, A_ub=A, b_ub=[-float(x) + 1e-9 for x in a], A_eq=[[1] * n], b_eq=[float(k)], bounds=[(None, None)] * n)
        want = sum(x / (1 - 2 * x) for x in a) <= k / (1 - k)
        assert (r.status == 0) == want; count[want] += 1
    print(f"4. regard for all alike: {count[1]} pass, {count[0]} do not, as the condition says")


if __name__ == "__main__":
    part1(); part2(); part3(); part4()
