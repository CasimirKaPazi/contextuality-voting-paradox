"""Consistency over electorates and independence over agendas as two directions of one frame.

Checks for *Electorates and Agendas: Two Directions of Gluing* (notes/consistency/two-directions.md).

Potential voters 0..n-1 and alternatives 0..m-1. An electorate N is a non-empty set of voters,
an agenda B a set of at least two alternatives, a profile on (N, B) a strict ranking of B for
every voter of N. A rule gives every profile a non-empty set of winners in B. Conditions:

  faithful           one voter alone: the winner is that voter's first alternative;
  voters, in full    (consistency) for N the union of disjoint N1, N2: if the winners at N1
                     and at N2 have an alternative in common, the winners at N are exactly
                     the common ones;
  voters, weakly     if every single voter's first alternative is x, the winner is x;
  agendas, in full   (Arrow's choice axiom) for B' inside B: if some winner on B lies in B',
                     the winners on B' are exactly the winners on B that lie in B';
  agendas, weakly    if x is the only winner on every pair {x, y} in B, x is the only winner
                     on B.

All rules with given conditions are found by satisfiability.

Part 1: both directions in full, faithful: exactly the n! rules that follow the first present
        voter of a fixed order of the voters, with single winners or with sets allowed
        (n, m) = (2, 3), (3, 3), (4, 3), (3, 4).
Part 2: agendas in full, voters weakly: exactly the rules with one dictator for every
        electorate, chosen freely (24 for three voters).
Part 3: voters in full, agendas weakly. The rules of Part 1 are among them, and so is, for
        every order of the alternatives, the rule that elects the latest alternative of the
        agenda that every voter prefers to all earlier ones, which is anonymous. For anonymous
        and neutral rules with sets of winners and three alternatives: on every pair the
        winners are those of the majority, so the weak condition on agendas is the Condorcet
        principle; such rules exist for up to four voters and not for five. Anonymous rules
        exist for every number of voters up to nine.
Part 4: both weakly: the rule that elects a strict Condorcet winner and otherwise all of the
        agenda is faithful, anonymous and neutral and satisfies both weak conditions.
Part 5: without faithfulness, both directions in full: electing all of the agenda, and
        electing the first alternative of a fixed order, are rules.

Needs python-sat. Takes under a minute.
"""
from itertools import combinations, permutations, product
from math import factorial

from pysat.solvers import Cadical153


def subsets(xs, lo=1):
    xs = list(xs)
    return [tuple(c) for k in range(lo, len(xs) + 1) for c in combinations(xs, k)]


class Frame:
    """Variables: alternative x is a winner at the profile P on (N, B). With anon=True a
    profile counts only through the size of N and the rankings that occur, with multiplicity."""

    def __init__(self, n, m, anon=False):
        self.V, self.A, self.anon = tuple(range(n)), tuple(range(m)), anon
        self.Ns = [tuple(range(k)) for k in range(1, n + 1)] if anon else subsets(self.V)
        self.Bs = subsets(self.A, 2)
        self.var, self.items = {}, []
        for N in self.Ns:
            for B in self.Bs:
                for P in product(list(permutations(B)), repeat=len(N)):
                    self.items.append((N, B, P))
                    for x in B:
                        self.var.setdefault(self.key(N, B, P, x), len(self.var) + 1)

    def key(self, N, B, P, x):
        return (len(N), B, tuple(sorted(P)), x) if self.anon else (N, B, P, x)

    def v(self, N, B, P, x):
        return self.var[self.key(N, B, P, x)]


def restrict_voters(N, P, N1):
    return tuple(P[N.index(i)] for i in N1)


def restrict_agenda(P, B1):
    return tuple(tuple(x for x in r if x in B1) for r in P)


def clauses(F, single=True, faithful=True, voters='full', agendas='full', neutral=False):
    cl = []
    for (N, B, P) in F.items:
        w = lambda x: F.v(N, B, P, x)
        cl.append([w(x) for x in B])
        if single:
            cl += [[-w(x), -w(y)] for x, y in combinations(B, 2)]
        if faithful and len(N) == 1:
            cl += [[w(x) if x == P[0][0] else -w(x)] for x in B]
        if voters == 'full':
            for N1 in subsets(N):
                if len(N1) == len(N) or N1[0] != N[0]:
                    continue
                N2 = tuple(i for i in N if i not in N1)
                P1, P2 = restrict_voters(N, P, N1), restrict_voters(N, P, N2)
                if F.anon:                  # name the parts by their sizes
                    N1, N2 = tuple(range(len(N1))), tuple(range(len(N2)))
                for x in B:
                    a, b = F.v(N1, B, P1, x), F.v(N2, B, P2, x)
                    cl.append([-a, -b, w(x)])
                    for y in B:
                        if y != x:
                            cl.append([-a, -b, -w(y), F.v(N1, B, P1, y)])
                            cl.append([-a, -b, -w(y), F.v(N2, B, P2, y)])
        elif voters == 'weak' and len({r[0] for r in P}) == 1:
            cl += [[w(x) if x == P[0][0] else -w(x)] for x in B]
        if agendas == 'full':
            for B1 in subsets(B, 2):
                if len(B1) == len(B):
                    continue
                P1 = restrict_agenda(P, B1)
                for x in B1:
                    for y in B1:
                        cl.append([-w(x), -w(y), F.v(N, B1, P1, y)])
                        cl.append([-w(x), w(y), -F.v(N, B1, P1, y)])
        elif agendas == 'weak' and len(B) > 2:
            for x in B:
                pre = []
                for y in B:
                    if y != x:
                        B1 = tuple(sorted((x, y)))
                        P1 = restrict_agenda(P, B1)
                        pre += [-F.v(N, B1, P1, x), F.v(N, B1, P1, y)]
                cl += [pre + [w(z) if z == x else -w(z)] for z in B]
        if neutral:
            for s in permutations(F.A):
                B2 = tuple(sorted(s[x] for x in B))
                P2 = tuple(tuple(s[x] for x in r) for r in P)
                for x in B:
                    a, b = w(x), F.v(N, B2, P2, s[x])
                    if a < b:
                        cl += [[-a, b], [a, -b]]
    return cl


def all_rules(F, limit=10 ** 6, **conditions):
    s = Cadical153(bootstrap_with=clauses(F, **conditions))
    found = []
    while len(found) < limit and s.solve():
        model = [l for l in s.get_model() if abs(l) <= len(F.var)]
        found.append({l for l in model if l > 0})
        s.add_clause([-l for l in model])
    return found


def follows(F, rule, dictator):
    """The rule elects exactly the first alternative of dictator(N), at every profile."""
    return all((F.v(N, B, P, x) in rule) == (x == P[N.index(dictator(N))][0])
               for (N, B, P) in F.items for x in B)


def satisfies(F, rule_fn, **conditions):
    """A rule given as a function (N, B, P) -> set of winners satisfies the conditions."""
    true = {F.v(N, B, P, x) for (N, B, P) in F.items for x in rule_fn(N, B, P)}
    assign = lambda l: (abs(l) in true) == (l > 0)
    return all(any(assign(l) for l in c) for c in clauses(F, **conditions))


def part1():
    for n, m in [(2, 3), (3, 3), (4, 3), (3, 4)]:
        F = Frame(n, m)
        for single in (True, False):
            rules = all_rules(F, single=single)
            orders = [o for o in permutations(F.V)
                      if any(follows(F, r, lambda N: min(N, key=o.index)) for r in rules)]
            assert len(rules) == factorial(n) == len(orders)
    print("Part 1: both directions in full, faithful: the rules are exactly those that follow "
          "the first present voter of an order of the voters, n! of them, with single winners "
          "or sets, for (voters, alternatives) = (2, 3), (3, 3), (4, 3), (3, 4)")


def part2():
    F = Frame(3, 3)
    rules = all_rules(F, voters='weak')
    count = 0
    for choice in product(*[N for N in F.Ns]):
        d = dict(zip(F.Ns, choice))
        assert any(follows(F, r, lambda N: d[N]) for r in rules)
        count += 1
    assert len(rules) == count == 24
    print("Part 2: agendas in full, voters weakly, three voters and three alternatives: the "
          "rules are exactly those with a dictator for every electorate, 24 of them")


def majority_winners(B, P):
    x, y = B
    fx = sum(1 for r in P if r[0] == x)
    return {x} if 2 * fx > len(P) else {y} if 2 * fx < len(P) else {x, y}


def anonymous_rule_exists(n, m=3):
    """An anonymous faithful rule, voters in full and agendas weakly, on up to n voters, with
    profiles as multisets of rankings."""
    from collections import Counter
    from itertools import combinations_with_replacement
    A = tuple(range(m))
    var, cl = {}, []
    v = lambda B, P, x: var.setdefault((B, P, x), len(var) + 1)
    for B in subsets(A, 2):
        rankings = sorted(permutations(B))
        for k in range(1, n + 1):
            for P in combinations_with_replacement(rankings, k):
                w = lambda x: v(B, P, x)
                cl.append([w(x) for x in B])
                if k == 1:
                    cl += [[w(x) if x == P[0][0] else -w(x)] for x in B]
                count = Counter(P)
                keys = sorted(count)
                for take in product(*[range(count[r] + 1) for r in keys]):
                    if sum(take) in (0, k):
                        continue
                    P1 = tuple(sorted(r for r, t in zip(keys, take) for _ in range(t)))
                    P2 = tuple(sorted(r for r, t in zip(keys, take)
                                      for _ in range(count[r] - t)))
                    if P1 > P2:
                        continue
                    for x in B:
                        a, b = v(B, P1, x), v(B, P2, x)
                        cl.append([-a, -b, w(x)])
                        for y in B:
                            if y != x:
                                cl.append([-a, -b, -w(y), v(B, P1, y)])
                                cl.append([-a, -b, -w(y), v(B, P2, y)])
                if len(B) > 2:
                    for x in B:
                        pre = []
                        for y in B:
                            if y != x:
                                B1 = tuple(sorted((x, y)))
                                P1 = tuple(sorted(restrict_agenda(P, B1)))
                                pre += [-v(B1, P1, x), v(B1, P1, y)]
                        cl += [pre + [w(z) if z == x else -w(z)] for z in B]
    return Cadical153(bootstrap_with=cl).solve()


def part3():
    F = Frame(3, 3)
    for o in permutations(F.V):
        assert satisfies(F, lambda N, B, P: {P[N.index(min(N, key=o.index))][0]},
                         agendas='weak')
    for o in permutations(range(3)):
        def default_rule(N, B, P, o=o):
            agenda = sorted(B, key=o.index)
            unanimous = [x for k, x in enumerate(agenda)
                         if all(r.index(x) < r.index(y) for r in P for y in agenda[:k])]
            return {unanimous[-1]}
        assert satisfies(Frame(4, 3), default_rule, agendas='weak')
        assert satisfies(Frame(4, 3, anon=True), default_rule, agendas='weak')
        assert not satisfies(Frame(3, 3), default_rule)
    for n in range(2, 10):
        assert anonymous_rule_exists(n)
    exists = {}
    for n in (2, 3, 4, 5):
        F = Frame(n, 3, anon=True)
        s = Cadical153(bootstrap_with=clauses(F, single=False, agendas='weak', neutral=True))
        exists[n] = s.solve()
        if exists[n]:
            # majority on pairs is forced: no rule differs from it at any pair
            for (N, B, P) in F.items:
                if len(B) == 2:
                    maj = majority_winners(B, P)
                    for x in B:
                        lit = F.v(N, B, P, x)
                        assert not s.solve(assumptions=[-lit if x in maj else lit])
    assert exists == {2: True, 3: True, 4: True, 5: False}
    print("Part 3: voters in full, agendas weakly: following the first present voter of an "
          "order is such a rule, and so is unanimity with a default along an order of the "
          "alternatives, which is anonymous; anonymous rules exist for 2 to 9 voters; for "
          "anonymous and neutral rules with three alternatives the winners on every pair are "
          "the majority's, and such rules exist for 2, 3 and 4 voters and not for 5")


def part4():
    def rule(N, B, P):
        for x in B:
            if all(2 * sum(1 for r in P if r.index(x) < r.index(y)) > len(P)
                   for y in B if y != x):
                return {x}
        return set(B)
    F = Frame(4, 3)
    assert satisfies(F, rule, single=False, voters='weak', agendas='weak')
    G = Frame(4, 3, anon=True)
    assert satisfies(G, rule, single=False, voters='weak', agendas='weak', neutral=True)
    print("Part 4: both weakly: electing a strict Condorcet winner, and otherwise the whole "
          "agenda, is faithful, anonymous and neutral and satisfies both weak conditions")


def part5():
    F = Frame(3, 3)
    assert satisfies(F, lambda N, B, P: set(B), single=False, faithful=False)
    for o in permutations(F.A):
        assert satisfies(F, lambda N, B, P: {min(B, key=o.index)}, faithful=False)
    print("Part 5: without faithfulness, both directions in full: electing the whole agenda "
          "and electing the first alternative of a fixed order are rules")


if __name__ == "__main__":
    part1()
    part2()
    part3()
    part4()
    part5()
    print("all checks passed")
