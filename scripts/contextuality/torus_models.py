"""Products of loops with channels (notes/loops/flat-squares.md, Section 4).

Two loops through one root with monodromy channels M and N on k values.  A model needs a
lottery that both leave in place.

1.  Commuting channels (N a polynomial in M, or both built from commuting permutations)
    always have a common resting lottery: the average over the powers of N of a resting
    lottery of M.  Two channels that do not commute can have none.
2.  Commuting permutations: the resting lotteries are the mixtures of the uniform lotteries
    on the orbits; the weight of the common fixed points lies between f1 + f2 - 1 and
    min(f1, f2), with f1, f2 the weights of the fixed points of each.
3.  A torus of 3 x 3 variables, M on the first step of every row, N on the first step of
    every column, copies elsewhere: the noncontextual fraction by linear programming
    against sum_x pi(x) min(M(x,x), N(x,x)), and against the fractions of the two loops,
    sum_x pi(x) M(x,x) and sum_x pi(x) N(x,x).

Needs numpy and scipy.  Takes about a minute.
"""
import itertools
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

rng = np.random.default_rng(4)


def resting(M):
    w, v = np.linalg.eig(M.T)
    p = np.real(v[:, np.argmin(abs(w - 1))])
    p = np.abs(p)
    return p / p.sum()


def common(M, N, rounds=4000):
    p = resting(M)
    acc = np.zeros_like(p)
    q = p.copy()
    for _ in range(rounds):
        acc += q
        q = q @ N
    return acc / rounds


worst = 0.0
for _ in range(200):
    k = int(rng.integers(2, 6))
    M = rng.dirichlet(np.ones(k), size=k)
    c = rng.dirichlet(np.ones(3))
    N = c[0] * np.eye(k) + c[1] * M + c[2] * M @ M
    p = common(M, N)
    worst = max(worst, np.abs(p @ M - p).max(), np.abs(p @ N - p).max())
print("1. commuting channels, 200 cases: the averaged lottery is left in place by both up to %.1e" % worst)
M = np.array([[1.0, 0.0], [1.0, 0.0]]); N = np.array([[0.0, 1.0], [0.0, 1.0]])
res = linprog(np.zeros(2), A_eq=np.vstack([(M - np.eye(2)).T, (N - np.eye(2)).T, np.ones((1, 2))]),
              b_eq=np.array([0, 0, 0, 0, 1.0]), bounds=[(0, 1)] * 2)
print("   two constant channels to different values: a common resting lottery exists: %s" % (res.status == 0))

lo = hi = 0
low_hit = high_hit = 0
for _ in range(300):
    # commuting permutations: powers of one permutation on blocks, or disjoint supports
    k = int(rng.integers(3, 8))
    s = rng.permutation(k)
    m = np.arange(k); n = np.arange(k)
    cut = int(rng.integers(0, k + 1))
    # m acts on the first block by a cycle, n on the second; plus a common power on a third
    a, b = sorted(rng.integers(0, k + 1, size=2))
    if a >= 2:
        m[s[:a]] = np.roll(s[:a], 1)
    if b - a >= 2:
        n[s[a:b]] = np.roll(s[a:b], 1)
    if k - b >= 2:
        m[s[b:]] = np.roll(s[b:], 1); n[s[b:]] = np.roll(s[b:], int(rng.integers(0, k - b)))
    assert (m[n] == n[m]).all()
    # a resting lottery: mixture of uniform lotteries on orbits of the group
    seen = set(); orbits = []
    for x in range(k):
        if x not in seen:
            orb = {x}; front = [x]
            while front:
                y = front.pop()
                for z in (m[y], n[y]):
                    if z not in orb:
                        orb.add(z); front.append(z)
            seen |= orb; orbits.append(sorted(orb))
    wts = rng.dirichlet(np.ones(len(orbits)))
    p = np.zeros(k)
    for wt, orb in zip(wts, orbits):
        p[orb] = wt / len(orb)
    pm = np.zeros(k); pn = np.zeros(k)
    for x in range(k):
        pm[m[x]] += p[x]; pn[n[x]] += p[x]
    assert np.allclose(pm, p) and np.allclose(pn, p)
    f1 = p[m == np.arange(k)].sum(); f2 = p[n == np.arange(k)].sum()
    f = p[(m == np.arange(k)) & (n == np.arange(k))].sum()
    lo += f < f1 + f2 - 1 - 1e-12; hi += f > min(f1, f2) + 1e-12
    low_hit += abs(f - max(0, f1 + f2 - 1)) < 1e-12; high_hit += abs(f - min(f1, f2)) < 1e-12
print("2. commuting permutations, 300 cases: below f1 + f2 - 1: %d, above min: %d; "
      "at the lower bound %d, at the upper %d" % (lo, hi, low_hit, high_hit))


def torus_fraction(M, N, p, k):
    pts = [(i, j) for i in range(3) for j in range(3)]
    idx = {q: t for t, q in enumerate(pts)}
    lots = {}
    for i in range(3):
        for j in range(3):
            q = p.copy()
            if i >= 1:
                q = q @ M
            if j >= 1:
                q = q @ N
            lots[(i, j)] = q
    edges = []
    for i in range(3):
        for j in range(3):
            K = M if i == 0 else np.eye(k)
            edges.append(((i, j), ((i + 1) % 3, j), lots[(i, j)][:, None] * K))
            K = N if j == 0 else np.eye(k)
            edges.append(((i, j), (i, (j + 1) % 3), lots[(i, j)][:, None] * K))
    # the tables must have the right second marginal (the last step of each loop is a copy
    # back to the root, which needs pi M = pi along rows and pi N = pi along columns)
    asg = list(itertools.product(range(k), repeat=9))
    # only assignments inside all supports matter
    keep = [g for g in asg if all(e[g[idx[u]], g[idx[v]]] > 1e-14 for u, v, e in edges)]
    if not keep:
        return 0.0
    A = lil_matrix((len(edges) * k * k, len(keep)))
    bub = np.zeros(len(edges) * k * k)
    for t, (u, v, e) in enumerate(edges):
        bub[t * k * k:(t + 1) * k * k] = e.reshape(-1)
        for c, g in enumerate(keep):
            A[t * k * k + g[idx[u]] * k + g[idx[v]], c] = 1
    res = linprog(-np.ones(len(keep)), A_ub=A.tocsr(), b_ub=bub, bounds=[(0, None)] * len(keep), method="highs")
    return -res.fun


worst = 0.0
worst_lo = np.inf
for trial in range(12):
    k = 2 if trial < 8 else 3
    M = rng.dirichlet(np.ones(k), size=k)
    c = rng.dirichlet(np.ones(3))
    N = c[0] * np.eye(k) + c[1] * M + c[2] * M @ M
    p = resting(M)
    # with copies back to the root the row loop needs p M = p, the column loop p N = p,
    # and the points away from the root carry p as well
    f = torus_fraction(M, N, p, k)
    pred = float(np.sum(p * np.minimum(np.diag(M), np.diag(N))))
    f1 = float(p @ np.diag(M)); f2 = float(p @ np.diag(N))
    worst = max(worst, abs(f - pred))
    worst_lo = min(worst_lo, f - (f1 + f2 - 1))
print("3. torus of 3 x 3 with channels at the root, 12 cases: fraction against sum pi min(M_xx, N_xx), "
      "largest difference %.1e; fraction less (f1 + f2 - 1), least value %.3f" % (worst, worst_lo))
