"""Flat squares (notes/loops/flat-squares.md): the strip on rules for two voters and three
alternatives.

The rankings of a voter form the hexagon abc, bac, bca, cba, cab, acb.  The outcome of a
rule steps on the triangle a -> b -> c -> a, and f is the step, +1, 0 or -1.  For every
rule of a random sample, and for Borda's rule and plurality with ties broken by the
alphabet:

1.  the strip: the total of the first voter's hexagon in the context k less the total in
    the next context k + 1 is the sum of the six squares between them;
2.  for strategy-proof rules of the sample all squares are flat, and the windings of the
    two voters do not depend on the context.

Needs numpy.  Takes a few seconds.
"""
import itertools
import numpy as np

HEX = ['abc', 'bac', 'bca', 'cba', 'cab', 'acb']
IDX = {'a': 0, 'b': 1, 'c': 2}


def step(x, y):
    return {0: 0, 1: 1, 2: -1}[(y - x) % 3]


def squares(G):
    """K[i, j]: the square of the first voter's step i -> i+1 and the second's j -> j+1."""
    K = np.zeros((6, 6), int)
    for i in range(6):
        for j in range(6):
            i2, j2 = (i + 1) % 6, (j + 1) % 6
            K[i, j] = (step(G[i, j], G[i2, j]) + step(G[i2, j], G[i2, j2])
                       + step(G[i2, j2], G[i, j2]) + step(G[i, j2], G[i, j]))
    return K


def totals(G):
    T1 = np.array([sum(step(G[i, j], G[(i + 1) % 6, j]) for i in range(6)) for j in range(6)])
    T2 = np.array([sum(step(G[i, j], G[i, (j + 1) % 6]) for j in range(6)) for i in range(6)])
    return T1, T2


def strategy_proof(G):
    for i in range(6):
        for j in range(6):
            for r in range(6):
                if HEX[i].index('abc'[G[r, j]]) < HEX[i].index('abc'[G[i, j]]):
                    return False
                if HEX[j].index('abc'[G[i, r]]) < HEX[j].index('abc'[G[i, j]]):
                    return False
    return True


def check(G):
    K = squares(G)
    T1, T2 = totals(G)
    ok = all(T1[j] - T1[(j + 1) % 6] == K[:, j].sum() for j in range(6))
    ok &= all(T2[i] - T2[(i + 1) % 6] == -K[i, :].sum() for i in range(6))
    return ok, K, T1, T2


def borda(i, j):
    sc = np.zeros(3)
    for r in (HEX[i], HEX[j]):
        for pos, x in enumerate(r):
            sc[IDX[x]] += 2 - pos
    return int(np.argmax(sc))


def plurality(i, j):
    sc = np.zeros(3)
    for r in (HEX[i], HEX[j]):
        sc[IDX[r[0]]] += 1
    return int(np.argmax(sc))


rng = np.random.default_rng(2)
bad = 0
for _ in range(2000):
    G = rng.integers(0, 3, size=(6, 6))
    bad += not check(G)[0]
print("1. the strip on 2000 random rules: failures %d" % bad)
for name, rule in (("Borda, ties by the alphabet", borda), ("plurality, ties by the alphabet", plurality)):
    G = np.array([[rule(i, j) for j in range(6)] for i in range(6)])
    ok, K, T1, T2 = check(G)
    print("   %s: strip holds %s; squares not flat %d of 36; windings of the first voter by context %s, of the second %s"
          % (name, ok, int((K != 0).sum()), (T1 // 3).tolist(), (T2 // 3).tolist()))

# strategy-proof rules: dictatorships, constants, and those found among rules that depend on tops
found = 0
flat = 0
const = 0
for vals in itertools.product(range(3), repeat=9):
    # rules that depend on the two tops only
    G = np.array([[vals[3 * IDX[HEX[i][0]] + IDX[HEX[j][0]]] for j in range(6)] for i in range(6)])
    if strategy_proof(G):
        found += 1
        ok, K, T1, T2 = check(G)
        flat += int((K == 0).all() and len(set(T1)) == 1 and len(set(T2)) == 1)
print("2. strategy-proof rules among those that depend on the two tops: %d; with all squares flat and windings "
      "that do not depend on the context: %d" % (found, flat))
