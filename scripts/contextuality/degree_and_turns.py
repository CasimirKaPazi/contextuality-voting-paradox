"""The degree of a model of a loop: when is a part that is not whole a sign of contextuality?

1. Loops of steps that keep the circular order: F on the whole numbers, nondecreasing, F(x + m) = F(x) + m.
   For every such F with m <= 6 values (F(0) from 0 to m - 1; other lifts add a whole number): all closed runs
   have one degree W/k, in lowest terms, and there is a section exactly when it is whole. With the order not
   kept (random maps with lifts) both statements fail; the first failures are printed.
2. Two values and two contexts, each step staying or going half a turn forward: two models of degree 1/2, one
   with contextual fraction 1 and one with 0 (linear programming).
3. One voter's loop under strategy-proofness: the random top two is a run
   that closes after two turns with winding -1, and the only pairing of its lotteries that respects the steps.
Used in notes/loops/runs-models-grounds.md, Section 4a.
Run: python3 degree_and_turns.py   (seconds)
"""
import itertools
import random
from fractions import Fraction
from math import gcd

from scipy.optimize import linprog


def closed_runs(F, m):
    """(turns, winding) of every closed run of x -> F(x) mod m; F is a list of m whole numbers."""
    out, done = set(), set()
    for s in range(m):
        x = s
        for _ in range(m): x = F[x] % m
        if x in done: continue
        k, w, y = 0, 0, x
        while True:
            done.add(y); w += F[y] - y; y = F[y] % m; k += 1
            if y == x: break
        assert w % m == 0
        out.add((k, w // m))
    return out


def part1():
    n = 0
    for m in range(1, 7):
        for a in range(m):
            for d in itertools.combinations_with_replacement(range(m + 1), m - 1):
                F = [a] + [a + e for e in d]
                runs = closed_runs(F, m); n += 1
                assert len({Fraction(w, k) for k, w in runs}) == 1 and all(gcd(k, w) == 1 for k, w in runs)
                assert any(F[x] % m == x for x in range(m)) == all(Fraction(w, k).denominator == 1 for k, w in runs)
    print(f"1. order kept: {n} loops, one degree each, in lowest terms, a section exactly when it is whole")
    random.seed(1); two = low = None
    while not (two and low):
        m = random.randint(2, 4); F = [x + random.randint(0, m - 1) for x in range(m)]; runs = closed_runs(F, m)
        if len({Fraction(w, k) for k, w in runs}) > 1: two = two or (F, runs)
        if any(gcd(k, w) > 1 for k, w in runs): low = low or (F, runs)
    print("   order not kept: two degrees in", two, "; not in lowest terms in", low)


def fraction(e):
    """contextual fraction of a model given as a list of tables {(x, y): p}, by linear programming"""
    n = len(e); vals = [sorted({x for x, _ in t}) for t in e]
    G = list(itertools.product(*vals)); rows, rhs = [], []
    for i in range(n):
        for x in vals[i]:
            for y in vals[(i + 1) % n]:
                rows.append([int(g[i] == x and g[(i + 1) % n] == y) for g in G]); rhs.append(e[i].get((x, y), 0))
    return 1 + linprog([-1] * len(G), A_ub=rows, b_ub=rhs, bounds=(0, None)).fun


def part2():
    stay, half = {(0, 0): .5, (1, 1): .5}, {(0, 1): .5, (1, 0): .5}
    mix = {(x, y): .25 for x in (0, 1) for y in (0, 1)}
    deg = lambda e: sum(p * .5 for t in e for (x, y), p in t.items() if x != y)
    for name, e in (("stay, then half a turn", [stay, half]), ("half the time stay twice, half the time two half turns", [mix, mix])):
        print(f"2. {name}: degree {deg(e)}, contextual fraction {fraction(e):.3f}")


def part3():
    hexagon = ["abc", "bac", "bca", "cba", "cab", "acb"]; idx = {"a": 0, "b": 1, "c": 2}; runs = []
    maps = []
    for k in range(6):
        r, s = hexagon[k], hexagon[(k + 1) % 6]
        x, y = next((r[j], r[j + 1]) for j in (0, 1) if r[j] == s[j + 1] and r[j + 1] == s[j])
        ok = [f for f in itertools.permutations(s[:2]) if all(q == p or (p, q) == (x, y) for p, q in zip(r[:2], f))]
        assert len(ok) == 1; maps.append(dict(zip(r[:2], ok[0])))
    p, turns, lift = "a", 0, 0
    while True:
        for f in maps: lift += (idx[f[p]] - idx[p] + 1) % 3 - 1; p = f[p]
        turns += 1
        if p == "a": break
    print(f"3. random top two: one pairing, closes after {turns} turns with winding {lift // 3}, degree {Fraction(lift // 3, turns)}")
    assert lift % 3 == 0


if __name__ == "__main__":
    part1(); part2(); part3()
