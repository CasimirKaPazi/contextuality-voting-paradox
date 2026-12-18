"""The degree of a voter as a total (More than Loops, Section 8c).

Three alternatives: the rankings are the six points of a hexagon, numbered mod 6. A rule gives every
profile of n voters a ranking. Take a whole number for every profile, the height of the result on
the line over the hexagon, and a context for every step of one voter along the hexagon, which asks
that the height changes by the step of the result (-1, 0 or 1). This is an arrangement of sums in
which every variable lies in 2n contexts.

For rules F(p) = sum of e_i p_i mod 6 (every voter's step moves the result by e_i), among them
dictators, a constant and the rule with degrees (1, 1, -1):
  1. the claims add up to zero around every square (two voters, one step each);
  2. the number of independent totals (closed paths), and how many are left when the squares are
     taken out: one for each voter;
  3. the total around the loop of each voter, divided by six, is the degree; the heights exist
     exactly when all degrees are zero.
Run: python3 degree_as_total.py   (numpy; a few seconds)
"""
import itertools

import numpy as np


def rank(M):
    return np.linalg.matrix_rank(M) if M.size else 0


def study(e):
    n = len(e)
    V = list(itertools.product(range(6), repeat=n))
    ix = {v: i for i, v in enumerate(V)}
    F = lambda p: sum(a * b for a, b in zip(e, p)) % 6
    step = lambda a, b: ((b - a + 2) % 6) - 2          # the step of the result, in -2 .. 3
    edges, claim = [], []
    for v in V:
        for i in range(n):
            w = v[:i] + ((v[i] + 1) % 6,) + v[i + 1:]
            edges.append((v, w, i))
            claim.append(step(F(v), F(w)))
    claim = np.array(claim)
    eix = {(v, i): k for k, (v, w, i) in enumerate(edges)}
    local = bool((np.abs(claim) <= 1).all())
    M = np.zeros((len(edges), len(V)))                 # what heights show on the steps
    for k, (v, w, i) in enumerate(edges):
        M[k, ix[w]] += 1
        M[k, ix[v]] -= 1
    squares = []
    for v in V:
        for i, j in itertools.combinations(range(n), 2):
            vi = v[:i] + ((v[i] + 1) % 6,) + v[i + 1:]
            vj = v[:j] + ((v[j] + 1) % 6,) + v[j + 1:]
            s = np.zeros(len(edges))
            s[eix[(v, i)]] += 1
            s[eix[(vi, j)]] += 1
            s[eix[(vj, i)]] -= 1
            s[eix[(v, j)]] -= 1
            squares.append(s)
    squares = np.array(squares) if squares else np.zeros((0, len(edges)))
    totals = len(edges) - rank(M)
    left = totals - rank(squares)
    sq = bool((squares @ claim == 0).all()) if len(squares) else True
    degs = []
    for i in range(n):
        v, t = V[0], 0
        for _ in range(6):
            t += claim[eix[(v, i)]]
            v = v[:i] + ((v[i] + 1) % 6,) + v[i + 1:]
        degs.append(int(t) // 6)
    x = np.linalg.lstsq(M, claim, rcond=None)[0]
    lifts = bool(np.allclose(M @ x, claim))
    print(f"   e = {e}: steps of the result at most one: {local}; squares add up to zero: {sq};"
          f" totals {totals}, left without the squares {left}; degrees {degs}; heights exist: {lifts}")


if __name__ == "__main__":
    for n, rules in ((1, [(1,), (0,), (-1,)]), (2, [(1, 0), (0, 0), (1, -1)]), (3, [(1, 0, 0), (1, 1, -1), (0, 0, 0), (1, -1, 0)])):
        print(f"{n} voter(s): {6 ** n} variables, {n * 6 ** n} contexts")
        for e in rules:
            study(e)
