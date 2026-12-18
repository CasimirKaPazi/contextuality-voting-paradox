"""Variables in three or more contexts (More than Loops, Section 8a).

Contexts ask that their variables add up to a claimed number mod 2. Arrangements:
  the comparisons and triples of m = 4, 5, 6 alternatives (every comparison lies in m - 2 triples);
  the seven points and seven lines of the Fano plane (every point lies in three lines).
For each:
  1. the number of variables and contexts, the rank, and the number of independent totals;
  2. over all classes of claims (claims that differ by what some assignment gives are one class):
     the least number d of contexts that an assignment misses, and whether the set of d contexts
     to give up is the only one (the fault has a place);
  3. the loss with uniform lotteries, per class, against log(n/(n - d)); classes are grouped by how
     many assignments miss how many contexts, and the loss is computed for one of each group.
  4. a single wrong claim: whether its context is the only one that can be given up alone.
  5. the least number of triples on which two satisfiable sets of claims differ, m = 4 to 7.
Run: python3 three_contexts.py   (numpy and scipy; under a minute)
"""
import itertools
import math

import numpy as np
from scipy.optimize import minimize


def reduce2(M):
    """Row reduction mod 2: rank and a basis of the totals (rows l with l M = 0)."""
    n = M.shape[0]
    W = np.hstack([M % 2, np.eye(n, dtype=int)])
    r = 0
    for c in range(M.shape[1]):
        piv = [i for i in range(r, n) if W[i, c]]
        if not piv:
            continue
        W[[r, piv[0]]] = W[[piv[0], r]]
        for i in range(n):
            if i != r and W[i, c]:
                W[i] ^= W[r]
        r += 1
    return r, W[r:, M.shape[1]:]


def image(M):
    S = {tuple([0] * M.shape[0])}
    for e in range(M.shape[1]):
        S |= {tuple((np.array(s) ^ M[:, e]).tolist()) for s in S}
    return np.array(sorted(S))


def triples(m):
    P = list(itertools.combinations(range(m), 2))
    T = list(itertools.combinations(range(m), 3))
    M = np.zeros((len(T), len(P)), int)
    for i, t in enumerate(T):
        for p in itertools.combinations(t, 2):
            M[i, P.index(p)] = 1
    return M, T


def fano():
    lines = [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5), (1, 4, 6), (2, 3, 6), (2, 4, 5)]
    M = np.zeros((7, 7), int)
    for i, l in enumerate(lines):
        M[i, list(l)] = 1
    return M, lines


def loss(S):
    """S: the patterns of missed contexts of all assignments (one class of claims)."""
    sat = (S == 0).astype(float)
    w0 = -3. * S.sum(1)

    def f(z):
        p = np.exp(z - z.max())
        return -np.mean(np.log2(np.maximum(sat.T @ (p / p.sum()), 1e-300)))
    return min(minimize(f, w0 + s, method="L-BFGS-B").fun for s in (0, .1 * np.sin(np.arange(len(S)))))


def study(name, M, labels):
    n = M.shape[0]
    r, tot = reduce2(M)
    Im = image(M)
    print(f"{name}: {M.shape[1]} variables, each in {M[:, 0].sum()} contexts; {n} contexts; rank {r}; totals {n - r}")
    # classes of claims are told apart by the values of the totals
    groups = {}
    classes = {}
    for c in itertools.product((0, 1), repeat=n):
        key = tuple((tot @ np.array(c)) % 2)
        if key not in classes:
            classes[key] = np.array(c)
        if len(classes) == 2 ** (n - r):
            break
    for key, c in classes.items():
        S = Im ^ c
        wts = S.sum(1)
        d = int(wts.min())
        sig = tuple(np.bincount(wts, minlength=n + 1))
        groups.setdefault((d, sig), []).append((S, int((wts == d).sum())))
    for (d, sig), L in sorted(groups.items(), key=lambda t: t[0]):
        if d == 0:
            continue
        S, lead = L[0]
        print(f"   d = {d}: {len(L)} classes, {lead} way(s) to miss only {d}; loss {loss(S):.4f},"
              f" log(n/(n-d)) = {math.log2(n / (n - d)):.4f}")
    # a single wrong claim
    named = True
    for i in range(n):
        S = Im ^ np.eye(n, dtype=int)[i]
        named &= int((S.sum(1) == 1).sum()) == 1
    print(f"   one wrong claim: the context is the only one that can be given up alone: {named}")


def distance(m):
    """Least number of triples on which two satisfiable sets of claims differ."""
    M, _ = triples(m)
    return int(image(M).sum(1)[1:].min()) if m < 7 else min(
        int(((np.array(c) @ M.T) % 2).sum()) for k in (1, 2, 3) for c in
        (np.bincount(list(ix), minlength=M.shape[1]) for ix in itertools.combinations(range(M.shape[1]), k))
        if ((np.array(c) @ M.T) % 2).any())


if __name__ == "__main__":
    for m in (4, 5, 6):
        study(f"comparisons and triples of {m} alternatives", *triples(m))
    study("Fano plane", *fano())
    print("least number of triples on which two satisfiable sets of claims differ, m = 4 to 7:",
          [distance(m) for m in (4, 5, 6, 7)], "(m = 7: from changes of up to three comparisons)")
