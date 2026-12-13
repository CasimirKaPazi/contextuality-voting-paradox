"""Unanimous agreement across levels of delegation, checked on small cases.

Every group decides, its result counts as the vote of each of its members, and the same rule
is applied again (representative consistency, Chambers 2008). Four parts.

  1. Votes for alternatives. The rule "x if all vote x, otherwise the default d" gives the
     same result under every partition, with groups counted by size and counted once. Search:
     all deterministic anonymous rules on profiles of up to N voters that are unanimous,
     consistent under every partition and unchanged by every renaming of the alternatives
     other than d. Expected: exactly one for three and four alternatives, two for two.
  2. A lottery as default. "Unanimity, otherwise a fixed lottery" is consistent only for a
     point mass (exact, all partitions of up to four voters); with the random ballot as
     default the rule is the random ballot, which is consistent.
  3. Acceptance sets. Every voter accepts a set of alternatives; a group can agree on what all
     its members accept. If a group passes on the set its members all accept (its mandate),
     the result is that of the whole under every partition. If it passes on a decision, taken
     by any fixed choice function, then for every choice function some profile and partition
     end at the default although the whole has an agreement; a decision reached in two stages
     is always acceptable to everyone.
  4. Utilities and the random ballot as default (CORE's one-shot variant in every group and
     again among the groups, a group accepting what all its members accept). Holdings are the
     endowment plus the groups' surpluses weighted by their shares plus the surplus at the
     top. The least a participant holds against individually rational others is the endowment
     minus the weighted one-step harms of the other groups, compared with one linear program
     over all groups; averaged over all partitions into groups of equal size it is the bound
     of one layer of CORE's sequential variant. On a line with losses proportional to
     distance it is the endowment for every partition; with squared distance it is not. With
     groups counted once the fallback at the top is not the random ballot of the whole.

Used in notes/consent/consent-across-levels.md. Needs numpy and scipy. Seconds.
"""
import itertools, math, sys
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog


def set_partitions(items):
    items = list(items)
    if not items:
        yield []
        return
    first, rest = items[0], items[1:]
    for p in set_partitions(rest):
        for i in range(len(p)):
            yield p[:i] + [[first] + p[i]] + p[i + 1:]
        yield [[first]] + p


def profiles(m, n):
    """Count vectors of n voters over m alternatives."""
    for c in itertools.combinations_with_replacement(range(m), n):
        yield tuple(c.count(x) for x in range(m))


def votes_of(k):
    return [x for x, c in enumerate(k) for _ in range(c)]


def counts(votes, m):
    return tuple(votes.count(x) for x in range(m))


def groupings(k):
    """All partitions of the voters of profile k, as lists of groups of votes, without repeats."""
    v = votes_of(k)
    seen = set()
    for p in set_partitions(range(len(v))):
        g = tuple(sorted(tuple(sorted(v[i] for i in block)) for block in p))
        if g not in seen:
            seen.add(g)
            yield g


# ---------------------------------------------------------------- part 1
def unanimity_default(m, d=0):
    def f(k):
        s = [x for x in range(m) if k[x] > 0]
        return s[0] if len(s) == 1 else d
    return f


def two_stage(f, grouping, m, once=False):
    K = [0] * m
    for g in grouping:
        K[f(counts(list(g), m))] += 1 if once else len(g)
    return f(tuple(K))


def part1():
    print("1. Votes for alternatives")
    for m in (2, 3, 4):
        f = unanimity_default(m)
        ok = all(two_stage(f, g, m) == f(k) and two_stage(f, g, m, once=True) == f(k)
                 for n in range(1, 7) for k in profiles(m, n) for g in groupings(k))
        print(f"   m = {m}: unanimity with default consistent under every partition of up to 6 voters,"
              f" by size and counted once: {ok}")
    for m, N in ((2, 5), (3, 5), (4, 4)):
        perms = [(0,) + tuple(1 + q for q in p) for p in itertools.permutations(range(m - 1))]
        sols = [dict()]  # rules on profiles of up to n voters
        for n in range(1, N + 1):
            profs = list(profiles(m, n))
            new = []
            for f in sols:
                # classes of profiles of size n forced to have equal results
                parent = {k: k for k in profs}
                def find(a):
                    while parent[a] != a:
                        parent[a] = parent[parent[a]]
                        a = parent[a]
                    return a
                for k in profs:
                    for g in groupings(k):
                        if len(g) == 1:
                            continue
                        K = [0] * m
                        for grp in g:
                            kk = counts(list(grp), m)
                            K[f[kk]] += len(grp)
                        a, b = find(k), find(tuple(K))
                        if a != b:
                            parent[a] = b
                classes = {}
                for k in profs:
                    classes.setdefault(find(k), []).append(k)
                fixed, free, bad = {}, [], False
                for c, mem in classes.items():
                    un = {max(range(m), key=lambda x: k[x]) for k in mem if max(k) == n}
                    if len(un) > 1:
                        bad = True
                    elif un:
                        fixed[c] = un.pop()
                    else:
                        free.append(c)
                if bad:
                    continue
                for vals in itertools.product(range(m), repeat=len(free)):
                    h = dict(f)
                    for c, mem in classes.items():
                        v = fixed[c] if c in fixed else vals[free.index(c)]
                        for k in mem:
                            h[k] = v
                    if all(h[tuple(k[p.index(x)] for x in range(m))] == p[h[k]] for k in profs for p in perms):
                        new.append(h)
            sols = new
        names = []
        for h in sols:
            for d in range(m):
                u = unanimity_default(m, d)
                if all(h[k] == u(k) for k in h):
                    names.append(f"default {d}")
        print(f"   m = {m}, up to {N} voters: {len(sols)} unanimous consistent rule(s) symmetric in the"
              f" alternatives other than 0; unanimity rules among them: {names}")


# ---------------------------------------------------------------- part 2
def lottery_rule_two_stage(rule, grouping, m):
    """Exact lottery of the two-stage procedure for a lottery-valued rule (independent draws)."""
    out = [Fr(0)] * m
    laws = [rule(counts(list(g), m)) for g in grouping]
    for ys in itertools.product(range(m), repeat=len(grouping)):
        p = Fr(1)
        for law, y in zip(laws, ys):
            p *= law[y]
        if p == 0:
            continue
        K = [0] * m
        for g, y in zip(grouping, ys):
            K[y] += len(g)
        top = rule(tuple(K))
        for x in range(m):
            out[x] += p * top[x]
    return out


def part2():
    print("2. A lottery as default")
    m = 3
    def with_default(lam):
        def rule(k):
            s = [x for x in range(m) if k[x] > 0]
            return [Fr(int(x == s[0])) for x in range(m)] if len(s) == 1 else list(lam)
        return rule
    def ballot(k):
        n = sum(k)
        return [Fr(c, n) for c in k]
    def consistent(rule, N=4):
        return all(lottery_rule_two_stage(rule, g, m) == rule(k)
                   for n in range(1, N + 1) for k in profiles(m, n) for g in groupings(k))
    for lam in ([Fr(1), Fr(0), Fr(0)], [Fr(1, 3)] * 3, [Fr(1, 2), Fr(1, 2), Fr(0)], [Fr(1, 2), Fr(1, 4), Fr(1, 4)]):
        print(f"   default lottery {[str(x) for x in lam]}: consistent {consistent(with_default(lam))}")
    lam = [Fr(1, 2), Fr(1, 4), Fr(1, 4)]
    got = lottery_rule_two_stage(with_default(lam), ((1,), (1, 2)), m)
    print(f"   votes (1), (1, 2) with that default: alternative 1 gets {got[1]} instead of {lam[1]};"
          f" the difference is lam(1 - lam) = {lam[1] * (1 - lam[1])}")
    print(f"   unanimity with the random ballot as default is the random ballot; consistent {consistent(ballot)}")


# ---------------------------------------------------------------- part 3
def part3():
    print("3. Acceptance sets")
    for y in (2, 3):
        Y = range(y)
        subsets = [frozenset(s) for r in range(y + 1) for s in itertools.combinations(Y, r)]
        nonempty = [s for s in subsets if s]
        # mandates: intersection is associative
        ok = True
        for n in range(1, 5):
            for prof in itertools.combinations_with_replacement(subsets, n):
                whole = frozenset.intersection(*prof)
                for p in set_partitions(range(n)):
                    two = frozenset.intersection(*[frozenset.intersection(*[prof[i] for i in b]) for b in p])
                    ok &= two == whole
        print(f"   {y} alternatives beside the default: mandates give the whole's set under every partition"
              f" (up to 4 voters): {ok}")
        nchoice, lost_all, sound = 0, True, True
        for pick in itertools.product(*[sorted(s) for s in nonempty]):
            c = dict(zip(nonempty, pick))
            nchoice += 1
            lost = False
            for n in range(1, 4):
                for prof in itertools.product(subsets, repeat=n):
                    whole = frozenset.intersection(*prof)
                    for p in set_partitions(range(n)):
                        res = []
                        for b in p:
                            a = frozenset.intersection(*[prof[i] for i in b])
                            res.append(c[a] if a else None)
                        two = res[0] if all(r == res[0] for r in res) else None
                        if two is None and whole:
                            lost = True
                        if two is not None and two not in whole:
                            sound = False
            lost_all &= lost
        print(f"      decisions passed on, {nchoice} choice functions: each loses an agreement of the whole"
              f" somewhere: {lost_all}; a two-stage decision is always accepted by all: {sound}")


# ---------------------------------------------------------------- part 4
def worst_for(U, S, j, E):
    """Least value to j of a lottery that every member of S weakly prefers to E."""
    K = U.shape[1]
    res = linprog(U[j], A_ub=-U[S], b_ub=-(U[S] @ E) + 1e-12, A_eq=np.ones((1, K)), b_eq=[1],
                  bounds=(0, 1), method="highs")
    return res.fun, res.x


def ballot_of(U, S):
    E = np.zeros(U.shape[1])
    for j in S:
        E[int(np.argmax(U[j]))] += 1 / len(S)
    return E


def equal_partitions(items, s):
    items = list(items)
    if not items:
        yield []
        return
    first = items[0]
    for rest in itertools.combinations(items[1:], s - 1):
        g = [first] + list(rest)
        left = [x for x in items if x not in g]
        for p in equal_partitions(left, s):
            yield [g] + p


def part4(rng):
    print("4. Utilities, the random ballot as default")
    # (a) the identity, with agreements drawn among the individually rational ones
    worst = 0.0
    for _ in range(200):
        n, K = int(rng.integers(4, 8)), int(rng.integers(3, 7))
        U = rng.random((n, K))
        labels = rng.integers(0, 3, n)
        groups = [list(np.flatnonzero(labels == d)) for d in range(3) if (labels == d).any()]
        EV = ballot_of(U, range(n))
        F = np.zeros(K)
        total = U @ EV
        for G in groups:
            E = ballot_of(U, G)
            j = int(rng.integers(0, n))
            _, L = worst_for(U, G, j, E)
            total = total + len(G) / n * (U @ L - U @ E)
            F += len(G) / n * L
        j = int(rng.integers(0, n))
        _, M = worst_for(U, list(range(n)), j, F)  # the top: everyone must accept
        total = total + (U @ M - U @ F)
        worst = max(worst, np.abs(total - U @ M).max())
    print(f"   holdings = endowment + shares times group surpluses + top surplus: largest error {worst:.1e}")

    # (b) the floor against individually rational others: one LP against the formula
    worst, below = 0.0, 0
    for _ in range(150):
        n, K = 6, int(rng.integers(3, 7))
        U = rng.random((n, K))
        labels = rng.permutation([0, 0, 1, 1, 2, 2]) if rng.random() < .5 else rng.permutation([0, 0, 0, 1, 1, 2])
        groups = [list(np.flatnonzero(labels == d)) for d in range(3)]
        i = 0
        EV = ballot_of(U, range(n))
        others = [G for G in groups if i not in G]
        own = [G for G in groups if i in G][0]
        formula = U[i] @ EV
        for G in others:
            E = ballot_of(U, G)
            formula -= len(G) / n * (U[i] @ E - worst_for(U, G, i, E)[0])
        # one LP: variables are the lotteries of the other groups
        nv = K * len(others)
        obj = np.concatenate([len(G) / n * U[i] for G in others])
        Aub, bub, Aeq = [], [], []
        for t, G in enumerate(others):
            E = ballot_of(U, G)
            for mem in G:
                row = np.zeros(nv); row[t * K:(t + 1) * K] = -U[mem]
                Aub.append(row); bub.append(-(U[mem] @ E) + 1e-12)
            row = np.zeros(nv); row[t * K:(t + 1) * K] = 1
            Aeq.append(row)
        res = linprog(obj, A_ub=np.array(Aub), b_ub=np.array(bub), A_eq=np.array(Aeq), b_eq=np.ones(len(others)),
                      bounds=(0, 1), method="highs")
        lp = res.fun + len(own) / n * (U[i] @ ballot_of(U, own))
        worst = max(worst, abs(lp - formula))
        below += formula < U[i] @ EV - 1e-9
    print(f"   floor against rational others, linear program against the formula: largest error {worst:.1e};"
          f" below the endowment in {below} of 150 instances")

    # (c) average over all partitions into equal groups = one layer of the sequential variant
    worst = 0.0
    for n, s in ((6, 2), (6, 3), (8, 4)):
        for _ in range(5):
            K = 4
            U = rng.random((n, K))
            j = 0
            harm = {}
            for S in itertools.combinations(range(1, n), s):
                E = ballot_of(U, S)
                harm[S] = U[j] @ E - worst_for(U, list(S), j, E)[0]
            layer = sum(harm.values()) / math.comb(n, s)
            parts = list(equal_partitions(range(n), s))
            avg = np.mean([sum(s / n * harm[tuple(G)] for G in p if j not in G) for p in parts])
            worst = max(worst, abs(avg - layer))
    print(f"   mean shortfall over all partitions into equal groups against the layer bound"
          f" (n, s) = (6, 2), (6, 3), (8, 4): largest difference {worst:.1e}")

    # (d) the line: distance and squared distance
    for kind in ("distance", "squared distance"):
        cases = short = 0
        big = 0.0
        for _ in range(60):
            n = 6
            peaks = np.sort(rng.random(n))
            grid = np.unique(np.concatenate([peaks, np.linspace(0, 1, 21)]))
            D = np.abs(grid[None, :] - peaks[:, None])
            U = -(D if kind == "distance" else D ** 2)
            labels = rng.permutation([0, 0, 1, 1, 2, 2])
            groups = [list(np.flatnonzero(labels == d)) for d in range(3)]
            for i in range(n):
                sh = 0.0
                for G in groups:
                    if i in G:
                        continue
                    E = np.zeros(len(grid))
                    for mem in G:
                        E[int(np.argmin(D[mem]))] += 1 / len(G)
                    sh += len(G) / n * (U[i] @ E - worst_for(U, G, i, E)[0])
                cases += 1
                short += sh > 1e-7
                big = max(big, sh)
        print(f"   line, {kind}: floor below the endowment in {short} of {cases} cases, largest shortfall {big:.3f}")

    # (e) groups counted once
    U = np.eye(3)
    groups = [[0, 1], [2]]
    EV = ballot_of(U, range(3))
    once = sum(ballot_of(U, G) for G in groups) / len(groups)
    print(f"   groups {groups} counted once: fallback at the top {np.round(once, 3)}, random ballot of the whole"
          f" {np.round(EV, 3)}")


if __name__ == "__main__":
    part1()
    part2()
    part3()
    part4(np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0))
