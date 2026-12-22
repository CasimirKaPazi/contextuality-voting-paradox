"""Widening the views until they fit (notes/loops/widening-until-it-fits.md).

Part 1: a loop of n two-valued questions with no section; question i is replaced by an even chance
        with probability a_i. A whole exists exactly when sum a_i >= 1 + (1/2) sum a_i a_(i+1).
Part 2: a loop of n questions with k values and one-to-one steps; question 0 is read through a
        channel K, the others sharply. A whole exists exactly when K does not change round the loop.
Both compare the condition with a linear program over all assignments.
"""
import itertools
import numpy as np
from scipy.optimize import linprog

rng = np.random.default_rng(1)


def fits(k, n, tables):
    """Is there a lottery over assignments with the given table for each pair (i, i+1)?"""
    X = np.array(list(itertools.product(range(k), repeat=n)))
    A, b = [], []
    for i, T in enumerate(tables):
        j = (i + 1) % n
        for u in range(k):
            for v in range(k):
                A.append(((X[:, i] == u) & (X[:, j] == v)).astype(float))
                b.append(T[u, v])
    r = linprog(np.zeros(len(X)), A_eq=np.array(A), b_eq=np.array(b), method="highs")
    return r.status == 0


def part1(runs=150):
    wrong = yes = 0
    for n in (3, 4, 5, 6):
        for _ in range(runs):
            a = rng.random(n) ** 2 * rng.choice([1, 0.7, 0.5])
            if rng.random() < 0.3:
                a[rng.integers(n)] = 1
            nxt = np.roll(a, -1)
            gap = a.sum() - 1 - (a * nxt).sum() / 2
            if abs(gap) < 1e-6 and not (a == 1).any():
                continue
            sign = np.ones(n)
            sign[rng.integers(n)] = -1
            tabs = [np.array([[1 + e, 1 - e], [1 - e, 1 + e]]) / 4
                    for e in sign * (1 - a) * (1 - nxt)]
            f = fits(2, n, tabs)
            yes += f
            wrong += f != (gap >= -1e-9)
    print("part 1: cases", 4 * runs, "with a whole", yes, "against the condition", wrong)
    for n in (3, 4, 5, 6, 10, 100):
        s = np.sqrt(1 - 2 / n)
        print(f"  n={n}: equal sharpness {s:.3f}, blur each {1 - s:.4f}, in total {n * (1 - s):.3f}")


def part2(runs=60):
    wrong = yes = 0
    for k in (2, 3, 4):
        for n in (3, 4):
            for _ in range(runs):
                P = [rng.permutation(k) for _ in range(n)]
                M = np.arange(k)
                for p in P:
                    M = p[M]
                K = rng.dirichlet(np.ones(k), size=k)
                if rng.random() < 0.5:      # make K constant on the orbits of M
                    for x in range(k):
                        y = M[x]
                        while y != x:
                            K[y] = K[x]
                            y = M[y]
                tabs = []
                for i in range(n):
                    T = np.zeros((k, k))
                    T[np.arange(k), P[i]] = 1 / k
                    if i == 0:
                        T = K.T @ T
                    if i == n - 1:
                        T = T @ K
                    tabs.append(T)
                same = np.abs(K[M] - K).max() < 1e-9
                f = fits(k, n, tabs)
                yes += f
                wrong += f != same
    print("part 2: cases", 6 * runs, "with a whole", yes, "against the condition", wrong)


part1()
part2()
