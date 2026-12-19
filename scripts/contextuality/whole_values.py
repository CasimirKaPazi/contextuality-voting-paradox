"""Bounds on whole-number values (More than Loops, Section 8e).

1. A loop of n exclusions, x_i + x_{i+1} <= 1 with values 0 or 1: the largest sum with values
   between 0 and 1, and with whole values.
2. The fence with six alternatives: all voters put b_j over a_i for i != j. The largest sum of the
   shares of "a_i over b_i" under the conditions on triples, and over rankings.
3. Arrow's scenario for three alternatives with the voters treated alike: a value y[p][k] in
   [-1, 1] for each of the pairs ab, bc, ca and each number k of voters who rank the pair that way,
   -1 for k = 0 and 1 for k = n, and for every profile the three values add up to between -1 and 1.
   The range of every value, and whether values +1 and -1 alone can meet the bounds.
4. The same without treating the voters alike, for two and three voters: the points of the set of
   solutions found by maximising random directions, against the dictators.
Run: python3 whole_values.py   (numpy, scipy; under a minute)
"""
import itertools

import numpy as np
from scipy.optimize import linprog

PAIRS = (("a", "b"), ("b", "c"), ("c", "a"))
RANKS = list(itertools.permutations("abc"))


def lp(c, A, b, bounds):
    return linprog(c, A_ub=np.array(A), b_ub=np.array(b), bounds=bounds)


def exclusions(n):
    A = [[1 if j in (i, (i + 1) % n) else 0 for j in range(n)] for i in range(n)]
    real = -lp([-1] * n, A, [1] * n, [(0, 1)] * n).fun
    whole = max(sum(x) for x in itertools.product((0, 1), repeat=n)
                if all(x[i] + x[(i + 1) % n] <= 1 for i in range(n)))
    return real, whole


def fence():
    names = ["a1", "a2", "a3", "b1", "b2", "b3"]
    ix = {p: k for k, p in enumerate(itertools.permutations(range(6), 2))}
    A, b = [], []
    for x, y, z in itertools.permutations(range(6), 3):
        row = [0] * len(ix)
        for p in ((x, y), (y, z), (z, x)):
            row[ix[p]] = 1
        A.append(row)
        b.append(2)
    Aeq, beq = [], []
    for x, y in itertools.combinations(range(6), 2):
        row = [0] * len(ix)
        row[ix[(x, y)]] = row[ix[(y, x)]] = 1
        Aeq.append(row)
        beq.append(1)
    bounds = [(0, 1)] * len(ix)
    for i in range(3):
        for j in range(3):
            if i != j:
                bounds[ix[(3 + j, i)]] = (1, 1)
    c = [0] * len(ix)
    for i in range(3):
        c[ix[(i, 3 + i)]] = -1
    real = -linprog(c, A_ub=A, b_ub=b, A_eq=Aeq, b_eq=beq, bounds=bounds).fun
    whole = max(sum(r.index(i) < r.index(3 + i) for i in range(3)) for r in itertools.permutations(range(6))
                if all(r.index(3 + j) < r.index(i) for i in range(3) for j in range(3) if i != j))
    return real, whole


def alike(n):
    var = {(p, k): 3 * (k - 1) + p for p in range(3) for k in range(1, n)}
    rows = set()
    for prof in itertools.combinations_with_replacement(RANKS, n):
        ks = tuple(sum(r.index(x) < r.index(y) for r in prof) for x, y in PAIRS)
        rows.add(ks)
    A, b = [], []
    for ks in rows:
        row, const = [0] * len(var), 0
        for p, k in enumerate(ks):
            if k == 0:
                const -= 1
            elif k == n:
                const += 1
            else:
                row[var[(p, k)]] += 1
        A.append(row)
        b.append(1 - const)
        A.append([-v for v in row])
        b.append(1 + const)
    A, b = np.array(A), np.array(b)
    ranges = []
    for k in range(1, n):
        c = np.zeros(len(var))
        c[var[(0, k)]] = 1
        lo = lp(c, A, b, [(-1, 1)] * len(var)).fun
        hi = -lp(-c, A, b, [(-1, 1)] * len(var)).fun
        ranges.append((round(lo, 4), round(hi, 4)))
    whole = any((A @ np.array(x) <= b + 1e-9).all() for x in itertools.product((-1, 1), repeat=len(var)))
    return ranges, whole


def not_alike(n, tries=400, seed=0):
    cols = [c for c in itertools.product((1, -1), repeat=n) if len(set(c)) > 1]
    var = {(p, c): k for k, (p, c) in enumerate(itertools.product(range(3), cols))}
    A, b = [], []
    for prof in itertools.product(RANKS, repeat=n):
        row, const = [0] * len(var), 0
        for p, (x, y) in enumerate(PAIRS):
            c = tuple(1 if r.index(x) < r.index(y) else -1 for r in prof)
            if len(set(c)) == 1:
                const += c[0]
            else:
                row[var[(p, c)]] += 1
        A.append(row)
        b.append(1 - const)
        A.append([-v for v in row])
        b.append(1 + const)
    rng = np.random.default_rng(seed)
    pts = set()
    for _ in range(tries):
        res = lp(rng.normal(size=len(var)), A, b, [(-1, 1)] * len(var))
        pts.add(tuple(np.round(res.x, 6) + 0.0))
    dict_pts = {tuple(float(c[i]) for (p, c) in var) for i in range(n)}
    return len(var), pts, dict_pts


if __name__ == "__main__":
    print("1. loop of n exclusions, largest sum with values between 0 and 1, and with whole values:",
          "; ".join(f"n = {n}: {exclusions(n)[0]:.1f}, {exclusions(n)[1]}" for n in range(3, 9)))
    print("2. the fence: largest sum of the shares of a_i over b_i under the conditions on triples %.2f, over rankings %d" % fence())
    for n in range(2, 7):
        ranges, whole = alike(n)
        print(f"3. {n} voters treated alike: ranges of y[k], k = 1 .. {n - 1}: {ranges}; whole values possible: {whole}")
    for n in (2, 3):
        d, pts, dp = not_alike(n)
        print(f"4. {n} voters: {d} values; points found {len(pts)}, of them dictators {len(pts & dp)} of {len(dp)},"
              f" others {len(pts - dp)}" + (f", for example {sorted(pts - dp)[0]}" if pts - dp else ""))
