"""The gap in additivity of power equals the signalling, for three alternatives.

Arrow's scenario as in Four Levels, Section 5: the three pairs ab, bc, ca are issues 1, 2, 3, a
ranking is a triple of bits not all equal, and a column is the set of voters with bit 1 on an issue.
A weakly compatible rule gives every profile a lottery over rankings such that the probability
p_j of bit 1 on issue j depends only on the column of issue j, with unanimity. Then p_1 = p_2 = p_3
is one function beta with beta(S) + beta(complement of S) = 1 (the power of S).

Identity. Let A, B, C be a partition of the voters (parts may be empty) and take the profile with
columns A, B, C. Then
    beta(A) + beta(B) + beta(C) - 1  =  q12 + q23 + q31   at that profile,
where q_ij is the probability that issues i and j both have bit 1, and each q_ij vanishes at the
profile with the same two columns and all voters in the third. So the gap in additivity at the
partition is the sum of three differences of one joint probability between two profiles that agree
on its two columns: the signalling of the rule at that partition.

Part 1: the power functions of weakly compatible rules are exactly the solutions of
        beta(empty) = 0, 1 <= beta(S1) + beta(S2) + beta(S3) <= 2 over all profiles (checked
        against a linear program with the lotteries as variables, on random objectives).
Part 2: the identity on random weakly compatible rules with random lotteries, three and four voters.
Part 3: the largest gap, by linear programming, and the gap of the coin rule.
Used in papers/drafts/levels-of-obstruction.md, Section 5.
Run: python3 signalling_gap.py   (needs numpy, scipy; a few seconds)
"""
import itertools
import random

import numpy as np
from scipy.optimize import linprog

RANK = [t for t in itertools.product((0, 1), repeat=3) if len(set(t)) == 2]   # the six rankings as bits


def setup(N):
    subsets = [frozenset(s) for r in range(N + 1) for s in itertools.combinations(range(N), r)]
    idx = {s: i for i, s in enumerate(subsets)}
    profiles = list(itertools.product(RANK, repeat=N))
    cols = lambda prof: tuple(frozenset(v for v in range(N) if prof[v][j]) for j in range(3))
    return subsets, idx, profiles, cols


def beta_polytope(N):
    subsets, idx, profiles, cols = setup(N)
    A, b = [], []
    for prof in profiles:
        row = np.zeros(len(subsets))
        for S in cols(prof): row[idx[S]] += 1
        A.append(row); b.append(2); A.append(-row); b.append(-1)
    Aeq = np.zeros((1, len(subsets))); Aeq[0, idx[frozenset()]] = 1
    return subsets, idx, profiles, cols, np.array(A), np.array(b), Aeq


def lottery(p, rng=None):
    """A lottery over the six rankings with bit marginals p (needs 1 <= sum <= 2), random if rng is given."""
    A = np.array([[t[j] for t in RANK] for j in range(3)] + [[1] * 6], float)
    c = np.zeros(6) if rng is None else np.array([rng.random() for _ in range(6)])
    res = linprog(c, A_eq=A, b_eq=list(p) + [1], bounds=(0, 1), method="highs")
    assert res.status == 0
    return res.x


def part1(N=3, trials=30, seed=0):
    subsets, idx, profiles, cols, A, b, Aeq = beta_polytope(N)
    rng = random.Random(seed)
    # the same optimum with lotteries as variables: beta is defined by the marginals
    nv = len(subsets) + 6 * len(profiles)
    rows, rhs = [], []
    for k, prof in enumerate(profiles):
        base = len(subsets) + 6 * k
        r = np.zeros(nv); r[base:base + 6] = 1; rows.append(r); rhs.append(1)
        for j, S in enumerate(cols(prof)):
            r = np.zeros(nv); r[base:base + 6] = [t[j] for t in RANK]; r[idx[S]] = -1; rows.append(r); rhs.append(0)
    r = np.zeros(nv); r[idx[frozenset()]] = 1; rows.append(r); rhs.append(0)
    worst = 0
    for _ in range(trials):
        c = np.array([rng.random() - 0.5 for _ in subsets])
        v1 = linprog(c, A_ub=A, b_ub=b, A_eq=Aeq, b_eq=[0], bounds=(0, 1), method="highs").fun
        v2 = linprog(np.r_[c, np.zeros(6 * len(profiles))], A_eq=np.array(rows), b_eq=rhs, bounds=(0, 1), method="highs").fun
        worst = max(worst, abs(v1 - v2))
    print(f"Part 1. N = {N}: the two descriptions of the power functions agree on {trials} random objectives (largest difference {worst:.1e})")


def part2(N, trials=40, seed=1):
    subsets, idx, profiles, cols, A, b, Aeq = beta_polytope(N)
    rng = random.Random(seed); worst = 0; biggest = 0
    full = frozenset(range(N))
    for _ in range(trials):
        c = np.array([rng.random() - 0.5 for _ in subsets])
        beta = linprog(c, A_ub=A, b_ub=b, A_eq=Aeq, b_eq=[0], bounds=(0, 1), method="highs").x
        assert all(abs(beta[idx[S]] + beta[idx[full - S]] - 1) < 1e-8 for S in subsets)
        q = lambda x, i, j: sum(w for w, t in zip(x, RANK) if t[i] and t[j])
        for prof in profiles:
            Cs = cols(prof)
            if sum(len(S) for S in Cs) != N: continue                      # a partition: every voter has one bit 1
            x = lottery([beta[idx[S]] for S in Cs], rng)
            gap = sum(beta[idx[S]] for S in Cs) - 1
            signal = 0
            for i, j in ((0, 1), (1, 2), (2, 0)):
                k = 3 - i - j
                other = list(Cs); other[k] = full                           # same two columns, all voters in the third
                y = lottery([beta[idx[S]] for S in other], rng)
                assert q(y, i, j) < 1e-8
                signal += q(x, i, j) - q(y, i, j)
            worst = max(worst, abs(gap - signal)); biggest = max(biggest, gap)
    print(f"Part 2. N = {N}: gap = signalling at every partition, {trials} random rules with random lotteries (largest difference {worst:.1e}; largest gap met {biggest:.3f})")


def part3(N):
    subsets, idx, profiles, cols, A, b, Aeq = beta_polytope(N)
    best = 0; arg = None
    for prof in profiles:
        Cs = cols(prof)
        if sum(len(S) for S in Cs) != N: continue
        c = np.zeros(len(subsets))
        for S in Cs: c[idx[S]] -= 1
        res = linprog(c, A_ub=A, b_ub=b, A_eq=Aeq, b_eq=[0], bounds=(0, 1), method="highs")
        if -res.fun - 1 > best + 1e-9: best = -res.fun - 1; arg = (Cs, res.x)
    Cs, beta = arg
    coin = lambda S: 0 if not S else 1 if len(S) == N else 0.5
    coin_gap = max(sum(coin(S) for S in cols(prof)) - 1 for prof in profiles if sum(len(S) for S in cols(prof)) == N)
    print(f"Part 3. N = {N}: largest gap {best:.4f}, at the partition {[sorted(S) for S in Cs]} with power {[round(float(beta[idx[S]]), 4) for S in Cs]}; coin rule {coin_gap}")


if __name__ == "__main__":
    part1()
    for N in (3, 4): part2(N)
    for N in (3, 4, 5): part3(N)
