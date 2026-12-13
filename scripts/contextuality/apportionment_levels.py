"""Quota and the population paradox in apportionment, placed among the four levels.

Checks for *A Table of Conflicts by Level and Exit* (notes/consistency/table-of-conflicts.md, Section 3.3).

A population vector p gives each state i the quota q_i = h p_i / sum(p) of the h seats. An
apportionment a is *within quota* if every a_i is q_i rounded down or up and the a_i add up
to h. Between an apportionment a at p and an apportionment b at p', states i and j show

  * a paradox in the narrow sense if i's population has not fallen, j's has not risen, one of
    the two has changed, and yet i has lost seats and j has gained;
  * a paradox in the wide sense if p'_i / p'_j >= p_i / p_j, i has lost and j has gained.

Every paradox in the narrow sense is one in the wide sense, and one under the definitions of
Balinski and Young (1982) and of Gölz, Peters and Procaccia (2024). Impossibility is checked
for the narrow sense, existence for the wide one, so that each statement is in its stronger
form.

Parts:
  1. Two populations with the order condition (a larger state gets no fewer seats): for s
     states and h = s + c seats, c >= 3, no pair of apportionments within quota is free of a
     paradox. For c = 2 the same construction leaves pairs.
  2. Without the order condition, four states and seven seats: the two populations admit
     pairs; on the 48 populations obtained by permuting the states a rule exists, and none
     that treats the states alike; on all populations with a given total a rule exists.
  3. Five states and ten seats without the order condition, after Gölz, Peters and Procaccia:
     every apportionment within quota at one population is excluded by one of ten others,
     and the linear program for an empirical model is infeasible.

Usage: python3 apportionment_levels.py [--total N]   (default 28; 35 takes about five minutes)
Needs numpy, scipy and python-sat.
"""

import sys
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import ceil, floor

import numpy as np
from pysat.solvers import Cadical153
from scipy.optimize import linprog


def within_quota(p, h):
    """All apportionments of h seats within quota at the populations p."""
    total = sum(p)
    q = [F(h * x, total) for x in p]
    ranges = [sorted({floor(x), ceil(x)}) for x in q]
    return [a for a in product(*ranges) if sum(a) == h]


def order_preserving(p, a):
    return all(a[i] >= a[j] for i in range(len(p)) for j in range(len(p)) if p[i] > p[j])


def narrow_paradox(p, a, pp, b):
    n = len(p)
    return any(pp[i] >= p[i] and pp[j] <= p[j] and (pp[i] > p[i] or pp[j] < p[j])
               and b[i] < a[i] and b[j] > a[j]
               for i in range(n) for j in range(n) if i != j)


def wide_paradox(p, a, pp, b):
    n = len(p)
    return any(pp[i] * p[j] >= pp[j] * p[i] and b[i] < a[i] and b[j] > a[j]
               for i in range(n) for j in range(n) if i != j)


# ---------------------------------------------------------------------------------------
# Part 1: two populations with the order condition

def two_populations(c, extra):
    """The populations of Section 3.3 for h = 4 + extra + c seats and 4 + extra states."""
    p = [31 * x for x in (120 * (c + 2) + 1, 81, 80, 78)] + [31 * 120] * extra
    pp = [39 * x for x in (120 * (c + 1) - 1, 239, 60, 62)] + [39 * 120] * extra
    return tuple(p), tuple(pp)


def part1():
    print("Part 1: two populations, a larger state gets no fewer seats")
    for extra in range(0, 4):
        for c in range(2, 7):
            h = 4 + extra + c
            p, pp = two_populations(c, extra)
            A = [a for a in within_quota(p, h) if order_preserving(p, a)]
            B = [b for b in within_quota(pp, h) if order_preserving(pp, b)]
            free = [(a, b) for a in A for b in B if not narrow_paradox(p, a, pp, b)]
            # in every pair it is state 1 that loses and state 4 that gains
            same = all(b[0] < a[0] and b[3] > a[3] for a in A for b in B)
            print(f"  {4 + extra} states, {h} seats: {len(A)} and {len(B)} apportionments, "
                  f"{len(free)} pairs without a paradox")
            if c >= 3:
                assert A and B and not free and same
            else:
                assert free
    p, pp = two_populations(3, 0)
    print("  four states, seven seats:", p, pp)
    print("  in shares of 840:", (601, 81, 80, 78), (479, 239, 60, 62))


# ---------------------------------------------------------------------------------------
# Part 2: without the order condition, four states and seven seats

def rule_exists(P, h, symmetric_orbits=None):
    """Is there a choice of one apportionment within quota at each population of P without a
    paradox in the wide sense on any pair?  With symmetric_orbits (a list of pairs
    (index of population, permutation, index of permuted population)), the choice must also
    commute with the permutations."""
    D = [within_quota(p, h) for p in P]
    var = {}
    for i, d in enumerate(D):
        for a in d:
            var[i, a] = len(var) + 1
    s = Cadical153()
    for i, d in enumerate(D):
        s.add_clause([var[i, a] for a in d])
    for i, j in combinations(range(len(P)), 2):
        for a in D[i]:
            for b in D[j]:
                if wide_paradox(P[i], a, P[j], b) or wide_paradox(P[j], b, P[i], a):
                    s.add_clause([-var[i, a], -var[j, b]])
    if symmetric_orbits:
        for i, sigma, j in symmetric_orbits:
            for a in D[i]:
                b = tuple(a[k] for k in sigma)
                s.add_clause([-var[i, a], var[j, b]])
    return s.solve()


def rule_exists_grid(total, h=7, n=4):
    """The same for all populations of n states with the given total, with numpy."""
    def comps(m, k):
        if k == 1:
            yield (m,)
            return
        for x in range(1, m - k + 2):
            for r in comps(m - x, k - 1):
                yield (x,) + r
    P = list(comps(total, n))
    D = [np.array(within_quota(p, h)) for p in P]
    off = np.cumsum([0] + [len(d) for d in D])
    Pa = np.array(P, dtype=np.int64)
    s = Cadical153()
    for i in range(len(P)):
        s.add_clause([int(off[i]) + k + 1 for k in range(len(D[i]))])
    for i in range(len(P)):
        for j in range(i + 1, len(P)):
            p, q = Pa[i], Pa[j]
            c = q[:, None] * p[None, :] - q[None, :] * p[:, None]
            d = D[j][None, :, :] - D[i][:, None, :]
            bad = np.zeros(d.shape[:2], dtype=bool)
            for G, dd in ((c >= 0, d), (c <= 0, -d)):
                G = G.copy()
                np.fill_diagonal(G, False)
                bad |= np.einsum('abi,ij,abj->ab', dd < 0, G, dd > 0) > 0
            for a, b in zip(*np.nonzero(bad)):
                s.add_clause([-(int(off[i]) + int(a) + 1), -(int(off[j]) + int(b) + 1)])
    return len(P), s.solve()


def part2(total):
    print("Part 2: four states and seven seats without the order condition")
    p, pp = (601, 81, 80, 78), (479, 239, 60, 62)
    free = [(a, b) for a in within_quota(p, 7) for b in within_quota(pp, 7)
            if not wide_paradox(p, a, pp, b) and not wide_paradox(pp, b, p, a)]
    print(f"  the two populations: {len(free)} pairs without a paradox, for instance {free[0]}")
    assert free
    perms = list(permutations(range(4)))
    P = sorted({tuple(x[k] for k in s) for x in (p, pp) for s in perms})
    index = {x: i for i, x in enumerate(P)}
    orbits = [(i, s, index[tuple(x[k] for k in s)]) for i, x in enumerate(P) for s in perms]
    plain = rule_exists(P, 7)
    sym = rule_exists(P, 7, orbits)
    print(f"  their {len(P)} permutations: a rule exists: {plain}; one that commutes with the "
          f"permutations: {sym}")
    assert plain and not sym
    n, r = rule_exists_grid(total)
    print(f"  all {n} populations with total {total}: a rule exists: {r}")
    assert r


# ---------------------------------------------------------------------------------------
# Part 3: five states and ten seats, after Gölz, Peters and Procaccia (2024), Theorem 1

def part3():
    print("Part 3: five states and ten seats without the order condition")
    h = 10
    A = (824, 44, 44, 44, 44)
    others = {}
    for m in range(1, 5):
        q = [825, 44, 44, 44, 44]
        q[m] = 222
        others['B%d' % m] = tuple(q)
    for j, k in combinations(range(1, 5), 2):
        q = [823, 1, 1, 1, 1]
        q[j] = q[k] = 44
        others['C%d%d' % (j, k)] = tuple(q)
    DA = within_quota(A, h)
    for a in DA:
        blockers = [name for name, q in others.items()
                    if all(narrow_paradox(A, a, q, b) for b in within_quota(q, h))]
        print(f"  {a} at A is excluded by {', '.join(blockers)}")
        assert blockers
    # the linear program: a distribution at A and at each other population, and for each
    # pair (A, other) a joint distribution on the pairs without a paradox with these marginals
    names = list(others)
    doms = {name: within_quota(others[name], h) for name in names}
    col = {}
    for name in names:
        for a in DA:
            for b in doms[name]:
                if not narrow_paradox(A, a, others[name], b):
                    col[name, a, b] = len(col)
    nA = len(DA)
    nv = nA + len(col)
    Aeq, beq = [], []
    row = np.zeros(nv)
    row[:nA] = 1
    Aeq.append(row)
    beq.append(1)
    for name in names:
        for ia, a in enumerate(DA):
            row = np.zeros(nv)
            row[ia] = -1
            for b in doms[name]:
                if (name, a, b) in col:
                    row[nA + col[name, a, b]] = 1
            Aeq.append(row)
            beq.append(0)
    res = linprog(np.zeros(nv), A_eq=np.array(Aeq), b_eq=np.array(beq), bounds=[(0, None)] * nv,
                  method='highs')
    print("  linear program for an empirical model on the eleven populations:",
          "infeasible" if res.status == 2 else "feasible")
    assert res.status == 2
    # the exact order of Gölz, Peters and Procaccia's populations (state 1 unchanged) gives
    # the paradoxes of their definition, in which an unchanged population counts
    Bg, Cg = (824, 44, 44, 44, 222), (824, 1, 1, 44, 44)
    weak = lambda p, a, pp, b: any(pp[i] >= p[i] and pp[j] <= p[j] and b[i] < a[i] and b[j] > a[j]
                                   for i in range(5) for j in range(5) if i != j)
    assert all(weak(A, (9, 0, 0, 0, 1), Bg, b) for b in within_quota(Bg, h))
    assert all(weak(A, (8, 0, 0, 1, 1), Cg, b) for b in within_quota(Cg, h))
    print("  their populations (824, 44, 44, 44, 222) and (824, 1, 1, 44, 44): as in the proof")


if __name__ == "__main__":
    total = 28
    if "--total" in sys.argv:
        total = int(sys.argv[sys.argv.index("--total") + 1])
    part1()
    part2(total)
    part3()
    print("all checks passed")
