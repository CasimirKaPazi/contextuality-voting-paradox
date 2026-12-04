"""Weakly compatible rules for four and five alternatives have the power functions of three.

Arrow's scenario with m alternatives: a weakly compatible rule gives every profile a lottery over
social rankings such that the probability that x is ranked above y depends only on the set of voters
who rank x above y (the column of the pair), with unanimity.

At one profile the condition is that the vector of these pair probabilities lies in the polytope
spanned by the rankings (the linear ordering polytope). For m <= 5 that polytope is cut out by the
triangle inequalities 0 <= x_ij + x_jk - x_ik <= 1 alone (Dridi 1980), and each of them involves
three alternatives. So for m = 4 and 5 a family of pair probabilities is a weakly compatible rule
exactly when its restriction to every three alternatives is one. With the results for three
alternatives (signalling_gap.py): all pairs share one power function beta, the functions that occur
are the same as for three alternatives, the gap in additivity is the signalling on a triple of
alternatives and is at most 1/2. From m = 6 on the polytope has further facets.

Part 1: the triangle inequalities describe the polytope of rankings for m = 3, 4, 5 and not for
        m = 6: the largest value of random objectives over both sets.
Part 2: m = 4 with three voters, with the lotteries over the 24 rankings at each of the 13824
        profiles as variables, without use of Dridi's theorem: the largest gap in additivity.
Used in papers/drafts/levels-of-obstruction.md, Section 5.
Run: python3 weak_rules_more_alternatives.py   (needs numpy, scipy; about a minute and a half, nearly all of it part 2)
"""
import itertools
import random

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix


def part1():
    rng = random.Random(0)
    for m in (3, 4, 5, 6):
        pairs = list(itertools.combinations(range(m), 2))
        col = {p: k for k, p in enumerate(pairs)}
        A, ub = [], []
        for i, j, k in itertools.combinations(range(m), 3):
            row = np.zeros(len(pairs))
            row[col[(i, j)]] += 1; row[col[(j, k)]] += 1; row[col[(i, k)]] -= 1
            A += [row, -row]; ub += [1, 0]
        V = np.array([[1 if r.index(i) < r.index(j) else 0 for (i, j) in pairs]
                      for r in itertools.permutations(range(m))])
        trials, worse, largest = 300, 0, 0.0
        for _ in range(trials):
            c = np.array([rng.randint(-3, 3) for _ in pairs], float)
            lp = -linprog(-c, A_ub=np.array(A), b_ub=ub, bounds=(0, 1), method="highs").fun
            d = lp - (V @ c).max()
            worse += d > 1e-7
            largest = max(largest, d)
        print(f"Part 1. m = {m}: {trials} random objectives; triangle inequalities exceed the rankings "
              f"in {worse}, by at most {largest:.3f}")
        if m == 6:      # the fence of Groetschel, Juenger and Reinelt: 0, 1, 2 above 3, 4, 5, without the matching
            c = np.array([(1 if j - i != 3 else -1) if (i < 3 <= j) else 0 for (i, j) in pairs], float)
            lp = -linprog(-c, A_ub=np.array(A), b_ub=ub, bounds=(0, 1), method="highs").fun
            print(f"        m = 6, the fence objective: triangle inequalities {lp:.3f}, rankings {(V @ c).max():.0f}")


def part2():
    m, N = 4, 3
    R = list(itertools.permutations(range(m)))
    pairs = list(itertools.combinations(range(m), 2))
    above = np.array([[r.index(x) < r.index(y) for (x, y) in pairs] for r in R])      # 24 x 6
    profiles = list(itertools.product(range(len(R)), repeat=N))
    nb = len(pairs) * 2 ** N                                                          # beta[pair, column]
    bcol = lambda k, S: k * 2 ** N + S
    lot = lambda t, r: nb + t * len(R) + r
    nvar = nb + len(profiles) * len(R)
    rows, cols, vals, rhs = [], [], [], []
    def eq(entries, b):
        for c, v in entries:
            rows.append(len(rhs)); cols.append(c); vals.append(v)
        rhs.append(b)
    for t, prof in enumerate(profiles):
        eq([(lot(t, r), 1) for r in range(len(R))], 1)
        for k in range(len(pairs)):
            S = sum(1 << v for v in range(N) if above[prof[v], k])
            eq([(lot(t, r), 1) for r in range(len(R)) if above[r, k]] + [(bcol(k, S), -1)], 0)
    for k in range(len(pairs)):
        eq([(bcol(k, 0), 1)], 0)
        eq([(bcol(k, 2 ** N - 1), 1)], 1)
    A = coo_matrix((vals, (rows, cols)), shape=(len(rhs), nvar)).tocsr()
    b = np.array(rhs, float)
    def largest(c):
        obj = np.zeros(nvar)
        for k, v in c.items():
            obj[k] = -v
        res = linprog(obj, A_eq=A, b_eq=b, bounds=(0, 1), method="highs")
        assert res.status == 0
        return -res.fun
    k01 = pairs.index((0, 1))
    gap = largest({bcol(k01, 1): 1, bcol(k01, 2): 1, bcol(k01, 4): 1}) - 1
    print(f"Part 2. m = 4, three voters, {len(profiles)} profiles, {nvar} variables: largest gap "
          f"beta({{1}}) + beta({{2}}) + beta({{3}}) - 1 = {gap:.4f}")


if __name__ == "__main__":
    part1()
    part2()
