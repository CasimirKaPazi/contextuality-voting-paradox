"""The fewest crosswise pairs of a rule by class on the double covering at eight voters.

The setting is that of complex_covers.py, part 5: three alternatives, electorates of at most eight
voters, two copies of every class of profiles without a Condorcet winner (a class is the size and
the numbers of voters ranking a above b, b above c, c above a), and a bit for every two such classes
that occur together in a join (0: matched straight, 1: crosswise). Both copies of every join must be
consistent, the bits of three classes in a join must add up to an even number, and, with
participation, a voter who joins never makes the winner of either copy worse for that voter.

A SAT solver looks for a rule with ever fewer crosswise pairs until there is none. Every rule found is
checked against the definition without the solver. That there is none with fewer rests on the solver.
Result: 13 pairs, with and without participation, and none with 12. The rule with participation is
the one stored in double_cover8_classes.csv and double_cover8_crosswise.csv; `--write` finds one anew
and rewrites the files.
Used in notes/consistency/covers-and-division.md, Section 4.
Run: python3 double_cover8_fewest.py   (needs python-sat; under a minute)
"""
import itertools
import sys

from pysat.card import ITotalizer
from pysat.solvers import Cadical153

N = 8
RANKINGS = list(itertools.permutations(range(3)))
add = lambda p, q: tuple(a + b for a, b in zip(p, q))


def single(r):
    """The class of one voter with ranking r."""
    above = lambda x, y: int(r.index(x) < r.index(y))
    return (1, above(0, 1), above(1, 2), above(2, 0))


def condorcet(c):
    """The Condorcet winner of a class, or None."""
    n, x, y, z = c
    ab, bc, ca = 2 * x - n, 2 * y - n, 2 * z - n
    return 0 if ab > 0 > ca else 1 if bc > 0 > ab else 2 if ca > 0 > bc else None


CLASSES = {n: [(n, x, y, z) for x, y, z in itertools.product(range(n + 1), repeat=3) if n <= x + y + z <= 2 * n]
           for n in range(1, N + 1)}
FREE = [c for n in CLASSES for c in CLASSES[n] if condorcet(c) is None]
JOINS = [(p, q, add(p, q)) for m in range(1, N) for k in range(m, N + 1 - m)
         for p in CLASSES[m] for q in CLASSES[k] if m < k or p <= q]
EXTENSIONS = [(p, r, add(p, single(r))) for m in range(1, N) for p in CLASSES[m] for r in RANKINGS]
consistent = lambda w: not (w[0] == w[1] != w[2])


def failures(win, cross):
    """The definition, without the solver: failures of consistency, of parity and of participation."""
    bit = lambda u, v: (u, v) in cross or (v, u) in cross
    winner = lambda c, i: win[c][i] if c in win else condorcet(c)
    joins = parity = participation = 0
    for t in JOINS:
        free = [c for c in t if c in win]
        for a in free or [None]:
            for i in (0, 1):
                joins += not consistent([winner(c, i ^ (a is not None and bit(a, c))) for c in t])
        for x, y, z in itertools.product(free, repeat=3):
            parity += bit(x, z) != (bit(x, y) ^ bit(y, z))
    for p, r, h in EXTENSIONS:
        b = p in win and h in win and bit(p, h)
        for i in (0, 1):
            participation += r.index(winner(h, i ^ b)) > r.index(winner(p, i))
    return joins, parity, participation


def search(with_participation):
    number = {}
    var = lambda k: number.setdefault(k, len(number) + 1)
    x = lambda c, i, a: var(("winner", c, i, a))
    s = lambda a, b: var(("bit",) + tuple(sorted((a, b))))
    clauses = set()
    for c in FREE:
        for i in (0, 1):
            clauses.add(tuple(x(c, i, a) for a in range(3)))
            clauses |= {(-x(c, i, a), -x(c, i, b)) for a, b in itertools.combinations(range(3), 2)}

    def context(t, ok):
        free = sorted({c for c in t if condorcet(c) is None})
        if not free:
            return
        for g in itertools.product((0, 1), repeat=len(free) - 1):
            shift = dict(zip(free, (0,) + g))
            other = [(-1 if b else 1) * s(free[0], c) for b, c in zip(g, free[1:])]
            for i in (0, 1):
                for w in itertools.product(range(3), repeat=len(free)):
                    d = dict(zip(free, w))
                    if not ok([d.get(c, condorcet(c)) for c in t]):
                        clauses.add(tuple(sorted(other + [-x(c, i ^ shift[c], d[c]) for c in free])))
        if len(free) == 3:
            a, b, c = (s(*e) for e in itertools.combinations(free, 2))
            clauses.update([(-a, -b, -c), (-a, b, c), (a, -b, c), (a, b, -c)])

    for t in JOINS:
        context(t, consistent)
    if with_participation:
        for p, r, h in EXTENSIONS:
            context((p, h), lambda w: r.index(w[1]) <= r.index(w[0]))
    bits = [n for k, n in number.items() if k[0] == "bit"]
    count = ITotalizer(bits, ubound=60, top_id=len(number))
    solver = Cadical153(bootstrap_with=[list(c) for c in clauses] + count.cnf.clauses)
    best, bound = None, 60
    while bound >= 0 and solver.solve(assumptions=[-count.rhs[bound]]):
        true = set(solver.get_model())
        win = {c: tuple(next(a for a in range(3) if x(c, i, a) in true) for i in (0, 1)) for c in FREE}
        cross = {k[1:] for k, n in number.items() if k[0] == "bit" and n in true}
        f = failures(win, cross)
        assert f[:2] == (0, 0) and (f[2] == 0 or not with_participation), f
        best, bound = (win, cross), len(cross) - 1
    return best, bound


if __name__ == "__main__":
    print(f"{len(FREE)} classes without a Condorcet winner, {len(JOINS)} joins of classes, {len(EXTENSIONS)} extensions")
    for part in (False, True):
        (win, cross), none = search(part)
        print(f"{'joins and participation' if part else 'joins alone'}: a rule with {len(cross)} crosswise pairs and "
              f"{sum(a != b for a, b in win.values())} classes with two different winners, checked; none with {none}")
    if "--write" in sys.argv:
        with open("double_cover8_classes.csv", "w") as f:
            f.write("size,ab,bc,ca,copy0,copy1\n")
            for c in sorted(win):
                f.write(",".join(map(str, c)) + "".join("," + "abc"[w] for w in win[c]) + "\n")
        with open("double_cover8_crosswise.csv", "w") as f:
            f.write("size1,ab1,bc1,ca1,size2,ab2,bc2,ca2\n")
            for c, d in sorted(cross):
                f.write(",".join(map(str, c + d)) + "\n")
