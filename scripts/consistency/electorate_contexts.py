"""Whole electorates as contexts: at eight voters there is no empirical model.

Three alternatives, anonymous rules. In electorate_scenario.py a context is one join {p, q, p + q}.
Here a context is an electorate N together with all its non-empty sub-electorates, and a local
section assigns a winner to each of them so that the Condorcet principle holds and every join
u + v = w of sub-electorates of N satisfies "W(u) = W(v) implies W(w) = W(u)" (with one variable
for p + p). Every cover of N by sub-electorates, with any number of parts, overlapping or not,
lies inside this context. An empirical model is a distribution on the local sections of every
electorate of at most n voters, such that two electorates induce the same distribution on the
sub-electorates they share.

Part 1 checks the three facts behind the proof that no empirical model exists at eight voters
(Consistency as an Extension Problem, Section 3e). With Q0 the Condorcet profile, Q1, Q5 and
Q7 = Q1 + Q5 as in Section 3d, and for each cyclic renaming:
  in the electorate Q0 + Q1 no local section has W(Q0) = a and W(Q1) other than c;
  in the electorate Q0 + Q5 none has W(Q0) = a and W(Q5) other than c;
  in the electorate Q7, which contains Q0, Q1 and Q5, none has W(Q0) = a, W(Q1) = c, W(Q5) = c.
Since Q0 and Q1 are shared by the first and third electorate and Q0 and Q5 by the second and
third, the event W(Q0) = a has probability zero in every empirical model; likewise b and c.
Each of the three electorates has local sections, and Q7 alone has one with W(Q0) = a: the
contradiction needs all three contexts.

Part 2 checks that every electorate of n voters has a local section, for n = 8 (and up to the
size given as argument; 11 takes several minutes).

Needs the package python-sat. Run: python3 electorate_contexts.py [nmax]
"""
import itertools
import sys
from itertools import combinations_with_replacement, permutations

from pysat.solvers import Cadical153

R = [''.join(r) for r in permutations('abc')]


def prof(*ballots):
    p = [0] * 6
    for b in ballots:
        p[R.index(b)] += 1
    return tuple(p)


def add(*ps):
    return tuple(map(sum, zip(*ps)))


def cw(p):
    """The Condorcet winner (strict majority against each other candidate), or None."""
    for x in 'abc':
        if all(2 * sum(c for c, r in zip(p, R) if r.index(x) < r.index(y)) > sum(p)
               for y in 'abc' if y != x):
            return x
    return None


def subs(N):
    return [s for s in itertools.product(*[range(c + 1) for c in N]) if any(s)]


class Context:
    """The local sections on the sub-electorates of N, as a satisfiability problem."""

    def __init__(self, N):
        S = subs(N)
        Sset = set(S)
        self.fixed = {u: cw(u) for u in S}
        free = [u for u in S if self.fixed[u] is None]
        self.var = {(u, c): i * 3 + j + 1 for i, u in enumerate(free) for j, c in enumerate('abc')}
        cl = []
        for u in free:
            cl.append([self.var[u, c] for c in 'abc'])
            cl += [[-self.var[u, c], -self.var[u, d]] for c, d in itertools.combinations('abc', 2)]
        for u in S:
            for v in S:
                if u <= v:
                    w = add(u, v)
                    if w not in Sset:
                        continue
                    for c in 'abc':
                        lits = [self.lit(u, c, False), self.lit(v, c, False), self.lit(w, c, True)]
                        if True in lits:
                            continue
                        cl.append([x for x in lits if x is not False])
        self.clauses = cl

    def lit(self, u, c, positive):
        if self.fixed[u] is not None:
            return (self.fixed[u] == c) == positive
        return self.var[u, c] if positive else -self.var[u, c]

    def possible(self, event=()):
        """Is there a local section with W(u) = c (positive) or W(u) != c for all (u, c, positive)?"""
        assume = []
        for u, c, positive in event:
            l = self.lit(u, c, positive)
            if l is False:
                return False
            if l is not True:
                assume.append(l)
        with Cadical153(bootstrap_with=self.clauses) as g:
            return g.solve(assumptions=assume)


def rename(p, perm):
    q = [0] * 6
    for c, r in zip(p, R):
        q[R.index(''.join(perm[x] for x in r))] += c
    return tuple(q)


def part1():
    Q0 = prof('abc', 'bca', 'cab')
    Q1 = prof('abc', 'acb', 'cba', 'cba')
    Q5 = prof('acb', 'acb', 'bca', 'cab')
    Q7 = add(Q1, Q5)
    good = True
    for perm in ({'a': 'a', 'b': 'b', 'c': 'c'}, {'a': 'b', 'b': 'c', 'c': 'a'}, {'a': 'c', 'b': 'a', 'c': 'b'}):
        q0, q1, q5, q7 = (rename(x, perm) for x in (Q0, Q1, Q5, Q7))
        a, c = perm['a'], perm['c']
        assert q0 == Q0 and all(x <= y for x, y in zip(q0, q7))
        n1, n2, n3 = Context(add(q0, q1)), Context(add(q0, q5)), Context(q7)
        sections = [n1.possible(), n2.possible(), n3.possible()]
        events = [n1.possible([(q0, a, True), (q1, c, False)]),
                  n2.possible([(q0, a, True), (q5, c, False)]),
                  n3.possible([(q0, a, True), (q1, c, True), (q5, c, True)])]
        alone = n3.possible([(q0, a, True)])
        print(f"W(Q0) = {a}: local sections exist {sections}, the three excluded events possible {events}, "
              f"W(Q0) = {a} possible in the electorate Q7 alone: {alone}")
        good &= sections == [True] * 3 and events == [False] * 3
    print("Part 1:", "no empirical model at eight voters" if good else "CHECK FAILED")


def part2(nmax):
    for n in range(8, nmax + 1):
        missing = 0
        for ms in combinations_with_replacement(range(6), n):
            N = [0] * 6
            for x in ms:
                N[x] += 1
            if not Context(tuple(N)).possible():
                missing += 1
        print(f"Part 2: electorates of {n} voters without a local section: {missing}", flush=True)


if __name__ == '__main__':
    part1()
    part2(int(sys.argv[1]) if len(sys.argv) > 1 else 8)
