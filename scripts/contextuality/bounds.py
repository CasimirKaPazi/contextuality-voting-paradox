"""Bounds in place of sums (More than Loops, Section 8d).

Variables are heights, and a context is a claim "x_u is above x_v by at least c".

1. The size of the obstruction. For random sets of such claims on up to six variables: the least
   amount by which all claims have to be lowered for heights to exist (a linear programme) against
   the largest mean of c round a directed cycle of claims (all simple cycles).
2. The majority cycle of n claims: with steps of at least one, and with steps of at least delta.
3. One wrong claim. The claims "i above j" for all i < j among m alternatives, with the claim
   between two places reversed: the number of cycles of three, and the single claims whose reversal
   leaves no cycle, by the distance of the two places.
Run: python3 bounds.py   (numpy, scipy; a few seconds)
"""
import itertools
import random

import numpy as np
from scipy.optimize import linprog


def least_lowering(m, claims):
    """min e with heights x such that x_u - x_v >= c - e for all claims (u, v, c)."""
    A = np.zeros((len(claims), m + 1))
    for k, (u, v, c) in enumerate(claims):
        A[k, u], A[k, v], A[k, m] = -1, 1, -1
    res = linprog([0] * m + [1], A_ub=A, b_ub=[-c for _, _, c in claims], bounds=[(None, None)] * (m + 1))
    return res.x[m] if res.status == 0 else None                 # unbounded below: no cycle


def largest_mean(m, claims):
    best = {}
    for u, v, c in claims:
        best[(u, v)] = max(c, best.get((u, v), -1e9))
    out = None
    for k in range(2, m + 1):
        for nodes in itertools.permutations(range(m), k):
            if nodes[0] != min(nodes):
                continue
            arcs = [(nodes[i], nodes[(i + 1) % k]) for i in range(k)]
            if all(a in best for a in arcs):
                mean = sum(best[a] for a in arcs) / k
                out = mean if out is None else max(out, mean)
    return out


def cyclic_triples(m, beats):
    return [t for t in itertools.combinations(range(m), 3)
            if beats[t[0]][t[1]] == beats[t[1]][t[2]] == beats[t[2]][t[0]]]


if __name__ == "__main__":
    random.seed(0)
    n = agree = 0
    for _ in range(2000):
        m = random.randint(3, 6)
        claims = [(u, v, random.randint(-3, 3)) for u in range(m) for v in range(m) if u != v and random.random() < .4]
        a, b = least_lowering(m, claims), largest_mean(m, claims)
        n += 1
        agree += (a is None and b is None) or (a is not None and b is not None and abs(a - b) < 1e-7)
    print(f"1. {n} random sets of claims: least lowering = largest mean round a cycle in {agree}")
    for nn in (3, 5):
        for step in (1, .01):
            print(f"2. cycle of {nn} claims, steps of at least {step}: least lowering"
                  f" {least_lowering(nn, [(i, (i + 1) % nn, step) for i in range(nn)]):.4f}")
    print("3. one claim reversed in a ranking of m alternatives, by the distance of the two places:")
    for m in (5, 7):
        rows = {}
        for i, j in itertools.combinations(range(m), 2):
            beats = [[a < b for b in range(m)] for a in range(m)]
            beats[i][j], beats[j][i] = False, True
            repairs = 0
            for a, b in itertools.combinations(range(m), 2):
                beats[a][b], beats[b][a] = beats[b][a], beats[a][b]
                repairs += not cyclic_triples(m, beats)
                beats[a][b], beats[b][a] = beats[b][a], beats[a][b]
            rows.setdefault(j - i, set()).add((len(cyclic_triples(m, beats)), repairs))
        print(f"   m = {m}: distance -> (cycles of three, single claims whose reversal repairs): "
              + "; ".join(f"{k} -> {sorted(v)}" for k, v in sorted(rows.items())))
