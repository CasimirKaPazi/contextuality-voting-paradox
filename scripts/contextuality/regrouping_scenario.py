"""Regrouping (Chambers' representative consistency) read for drawn winners.

Checks for *A Table of Conflicts by Level and Exit* (notes/consistency/table-of-conflicts.md, Section 3.4).

A rule gives a winner for every profile of votes for alternatives, among those voted for. For
a division of the voters into districts, every member of a district is counted as voting for
the district's winner, and the rule is applied again; the result is to be the winner of the
original profile.

Part 1, voters told apart. Variables are the pairs of a set of voters and their votes. All
rules that pass every division are enumerated for a few sizes. Among them are the rules that
follow the first voter in a fixed order and those that elect the first alternative voted for
in a fixed order; the first average to the random ballot, the second to the uniform lottery
over the alternatives voted for.

Part 2, profiles as counts. A context is a profile with a division: its variables are the
profile, the districts and every profile that the districts' winners can produce. An
empirical model gives each context a distribution on admissible joint values, with equal
marginals on shared variables. By linear programming:
  * models exist;
  * in every model the winner at a profile has the same law as at the profile with one vote
    for each alternative voted for, so the random ballot is not a model;
  * the single-profile marginals of every model are those of a mixture of priority rules
    (random objectives);
  * for two alternatives no model outside the mixtures was found, for three there are some.

Usage: python3 regrouping_scenario.py
Needs numpy, scipy and python-sat.
"""

import itertools
import random
from collections import defaultdict

import numpy as np
from pysat.solvers import Cadical153
from scipy.optimize import linprog
from scipy.sparse import lil_matrix


# ---------------------------------------------------------------------------------------
# Part 1: voters told apart

def set_partitions(s):
    s = list(s)
    if not s:
        yield []
        return
    first = s[0]
    for k in range(len(s)):
        for rest in itertools.combinations(s[1:], k):
            remaining = [x for x in s[1:] if x not in rest]
            for p in set_partitions(remaining):
                yield [(first,) + rest] + p


def named(n, m):
    V = [(G, b) for k in range(1, n + 1) for G in itertools.combinations(range(n), k)
         for b in itertools.product(range(m), repeat=k)]
    var = {}
    for G, b in V:
        for a in set(b):
            var[G, b, a] = len(var) + 1
    s = Cadical153()
    for G, b in V:
        s.add_clause([var[G, b, a] for a in set(b)])
        for a, c in itertools.combinations(sorted(set(b)), 2):
            s.add_clause([-var[G, b, a], -var[G, b, c]])
    for G, b in V:
        vote = dict(zip(G, b))
        for part in set_partitions(G):
            if len(part) < 2:
                continue
            subs = [(blk, tuple(vote[i] for i in blk)) for blk in part]
            for w in itertools.product(*[sorted(set(sb)) for _, sb in subs]):
                new = {i: x for (blk, _), x in zip(subs, w) for i in blk}
                b2 = tuple(new[i] for i in G)
                if b2 == b:
                    continue
                pre = [-var[blk, sb, x] for (blk, sb), x in zip(subs, w)]
                for a in set(b):
                    if a in set(b2):
                        s.add_clause(pre + [-var[G, b, a], var[G, b2, a]])
                        s.add_clause(pre + [var[G, b, a], -var[G, b2, a]])
                    else:
                        s.add_clause(pre + [-var[G, b, a]])
    sols = []
    while s.solve():
        model = set(x for x in s.get_model() if x > 0)
        sols.append({(G, b): a for (G, b, a), k in var.items() if k in model})
        s.add_clause([-x for x in model])
    by_voter = [{(G, b): b[G.index(min(G, key=o.index))] for G, b in V}
                for o in itertools.permutations(range(n))]
    by_alt = [{(G, b): min(set(b), key=o.index) for G, b in V}
              for o in itertools.permutations(range(m))]
    assert all(f in sols for f in by_voter) and all(f in sols for f in by_alt)
    # the averages
    for G, b in V:
        for a in set(b):
            share = sum(f[G, b] == a for f in by_voter) / len(by_voter)
            assert abs(share - b.count(a) / len(b)) < 1e-12
            share = sum(f[G, b] == a for f in by_alt) / len(by_alt)
            assert abs(share - 1 / len(set(b))) < 1e-12
    print(f"  {n} voters, {m} alternatives: {len(sols)} rules pass every division, among them "
          f"the {len(by_voter)} that follow the first voter of an order and the {len(by_alt)} "
          f"that elect the first alternative of an order")


# ---------------------------------------------------------------------------------------
# Part 2: profiles as counts

def counts(m, N, trials, seed=0):
    profiles = [c for n in range(1, N + 1) for c in itertools.product(range(n + 1), repeat=m)
                if sum(c) == n]
    supp = lambda p: [a for a in range(m) if p[a] > 0]

    def divisions(p):
        out = set()

        def rec(rem, parts, least):
            if sum(rem) == 0:
                if len(parts) >= 2:
                    out.add(tuple(parts))
                return
            for g in itertools.product(*[range(r + 1) for r in rem]):
                if sum(g) == 0 or g < least:
                    continue
                rec(tuple(r - x for r, x in zip(rem, g)), parts + [g], g)
        rec(p, [], (0,) * m)
        return out

    contexts = []
    for p in profiles:
        for part in divisions(p):
            distinct = sorted(set(part))
            if all(len(supp(g)) == 1 for g in distinct):
                continue
            image = {}
            for w in itertools.product(*[supp(g) for g in distinct]):
                q = [0] * m
                for g in part:
                    q[w[distinct.index(g)]] += sum(g)
                image[w] = tuple(q)
            V = sorted(set([p]) | set(distinct) | set(image.values()))
            joint = []
            for vals in itertools.product(*[supp(v) for v in V]):
                x = dict(zip(V, vals))
                if x[p] == x[image[tuple(x[g] for g in distinct)]]:
                    joint.append(vals)
            contexts.append((V, joint))
    off = np.cumsum([0] + [len(j) for _, j in contexts])
    nv = int(off[-1])
    rows, rhs = [], []
    for ci in range(len(contexts)):
        rows.append({int(off[ci]) + k: 1 for k in range(len(contexts[ci][1]))})
        rhs.append(1)
    for ci, (Vc, Jc) in enumerate(contexts):
        for cj in range(ci + 1, len(contexts)):
            Vd, Jd = contexts[cj]
            T = sorted(set(Vc) & set(Vd))
            if not T:
                continue
            ia, ib = [Vc.index(v) for v in T], [Vd.index(v) for v in T]
            ma, mb = defaultdict(list), defaultdict(list)
            for k, vals in enumerate(Jc):
                ma[tuple(vals[i] for i in ia)].append(int(off[ci]) + k)
            for k, vals in enumerate(Jd):
                mb[tuple(vals[i] for i in ib)].append(int(off[cj]) + k)
            for t in set(ma) | set(mb):
                row = {k: 1 for k in ma.get(t, [])}
                for k in mb.get(t, []):
                    row[k] = row.get(k, 0) - 1
                rows.append(row)
                rhs.append(0)
    A = lil_matrix((len(rows), nv))
    for r, d in enumerate(rows):
        for k, v in d.items():
            A[r, k] = v
    A, b = A.tocsr(), np.array(rhs)
    lp = lambda c: linprog(-c, A_eq=A, b_eq=b, bounds=(0, None), method='highs')

    def marginal(p, a):
        for ci, (Vc, Jc) in enumerate(contexts):
            if p in Vc:
                i = Vc.index(p)
                v = np.zeros(nv)
                for k, vals in enumerate(Jc):
                    if vals[i] == a:
                        v[int(off[ci]) + k] = 1
                return v
        return None

    assert lp(np.zeros(nv)).status == 0
    mv = {}
    for p in profiles:
        if len(supp(p)) > 1:
            for a in supp(p):
                v = marginal(p, a)
                if v is not None:
                    mv[p, a] = v
    # the law at p against the law at one vote for each alternative voted for
    gap = 0
    for (p, a), v in mv.items():
        q = tuple(1 if x > 0 else 0 for x in p)
        if q != p and (q, a) in mv:
            gap = max(gap, -lp(v - mv[q, a]).fun)
    assert gap < 1e-9
    orders = list(itertools.permutations(range(m)))
    prio = lambda o, p: next(a for a in o if p[a] > 0)
    rnd = random.Random(seed)
    excess_single = 0
    for _ in range(trials):
        coef = {k: rnd.gauss(0, 1) for k in mv}
        best = max(sum(c for (p, a), c in coef.items() if prio(o, p) == a) for o in orders)
        excess_single = max(excess_single, -lp(sum(coef[k] * mv[k] for k in mv)).fun - best)
    assert excess_single < 1e-9
    sections = []
    for o in orders:
        v = np.zeros(nv)
        for ci, (Vc, Jc) in enumerate(contexts):
            v[int(off[ci]) + Jc.index(tuple(prio(o, p) for p in Vc))] = 1
        sections.append(v)
    rng = np.random.default_rng(seed)
    excess_joint = 0
    for _ in range(trials):
        c = rng.normal(size=nv)
        excess_joint = max(excess_joint, -lp(c).fun - max(float(c @ s) for s in sections))
    print(f"  {m} alternatives, up to {N} voters: {len(contexts)} contexts; models exist; the law "
          f"at a profile is that at one vote each; single-profile marginals are those of "
          f"mixtures of priority rules; "
          + ("no model outside the mixtures found" if excess_joint < 1e-9
             else f"models outside the mixtures exist (excess {excess_joint:.2f} on a random "
                  f"objective)"))
    return excess_joint


if __name__ == "__main__":
    print("Part 1: voters told apart")
    for n, m in [(2, 2), (3, 2), (3, 3), (4, 2)]:
        named(n, m)
    print("Part 2: profiles as counts")
    assert counts(2, 4, 30) < 1e-9
    assert counts(2, 6, 30) < 1e-9
    assert counts(3, 3, 30) > 1e-3
    assert counts(3, 4, 30) > 1e-3
    print("all checks passed")
