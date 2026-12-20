"""A consistent Condorcet extension on a double covering of the profiles, at eight voters.

The electorate scenario of electorate_scenario.py (three alternatives, anonymous profiles of at most
eight voters, joins {p, q, p+q} as contexts, the Condorcet principle as boundary condition) has no
deterministic rule (yl_certificates.py, part 2). Its empirical models are sections of finite covers
of the graph of overlaps (Covers and Division, Section 3). This script finds more: a double covering
of the complex of contexts with a section. Every profile without a Condorcet winner has two copies,
and all joins tell the copies apart in the same way.

A double covering is given by a bit s(u, v) for every two free profiles that occur together in a
context (0: copy i of u goes with copy i of v; 1: with the other copy), the same bit in every
context that holds both, with s(u, v) + s(v, w) + s(u, w) = 0 in every join of three free profiles.
A section gives each of the two copies of every free profile a winner so that both copies of every
context satisfy its constraint. Profiles with a Condorcet winner are constants and have no copies.
In the join of p with itself both parts are the same copy of p (the reading with one variable for
p + p; the reading with two separate draws asks less).

Part 1: the ten profiles Q0, ..., Q9 of the certificate at eight voters, with all profiles that
        have a Condorcet winner: a double covering with a section, and none with all bits 0.
Part 2: all profiles of at most eight voters, joins as contexts.
Part 3: the same with the extensions {p, p+v} as further contexts (participation: the added voter
        weakly prefers the winner of p+v to that of p).
Part 4: nine voters, joins: none, as it must be, since there is not even a weakly compatible family.
Part 5: a rule at eight voters that depends only on the class of a profile (its size and the numbers
        of voters ranking a above b, b above c, c above a), stored in two files next to this script:
        double_cover8_classes.csv    the class and the winners of its two copies
        double_cover8_crosswise.csv  the pairs of classes joined crosswise; all other pairs are straight
        The files are read and checked against the definition on every join and every extension,
        without any search.
        Its average over the two copies is an empirical model for the reading with one variable for
        p + p. `python3 complex_covers.py --search` finds such a rule anew and rewrites the files;
        the number of crosswise pairs is the fewest found within the time limit. The stored rule has 13
        and comes from double_cover8_fewest.py, which finds none with 12.
Sections are found by integer programming and then checked directly against the definition.
Used in notes/consistency/covers-and-division.md, Section 4, and papers/drafts/levels-of-obstruction.md, Section 4.
Run: python3 complex_covers.py   (needs numpy, scipy; about a minute)
"""
import itertools
import sys

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix

import electorate_scenario as S
from yl_certificates import CORE8, names

M = 3


def scenario(n, free=None, extensions=False):
    """Contexts restricted to the free profiles: (entries, rule), entries ('c', winner) or ('f', q);
    rule None for a join (p, q, p+q), or the ranking of the added voter for an extension (p, p+v)."""
    R, profiles, index, winner = S.setup(M, n)
    sizes = [sum(p) for p in profiles]
    if free is None:
        free = {t for t in range(len(profiles)) if winner[t] is None}
    ent = lambda t: ("c", winner[t]) if winner[t] is not None else ("f", t)
    out = set()
    for i in range(len(profiles)):
        for j in range(i, len(profiles)):
            if sizes[i] + sizes[j] > n:
                continue
            trip = (i, j, index[tuple(a + b for a, b in zip(profiles[i], profiles[j]))])
            if all(winner[t] is not None for t in trip) or any(winner[t] is None and t not in free for t in trip):
                continue
            out.add((tuple(ent(t) for t in trip), None))
        if extensions and sizes[i] < n:
            for v in range(len(R)):
                h = index[tuple(a + (k == v) for k, a in enumerate(profiles[i]))]
                pair = (i, h)
                if all(winner[t] is not None for t in pair) or any(winner[t] is None and t not in free for t in pair):
                    continue
                out.add((tuple(ent(t) for t in pair), R[v]))
    ctx = sorted(out, key=repr)
    edges, tri = set(), set()
    for c, _ in ctx:
        f = sorted({q for k, q in c if k == "f"})
        edges |= set(itertools.combinations(f, 2))
        if len(f) == 3:
            tri.add(tuple(f))
    return sorted(free), ctx, sorted(edges), sorted(tri), (R, profiles, index, winner)


def ok(v, rule):
    if rule is None:
        return not (v[0] == v[1] and v[2] != v[0])
    return rule.index(v[1]) <= rule.index(v[0])


def section(free, ctx, edges, tri, trivial=False, time_limit=300, cls=None, fewest=False):
    """Integer program: winners x[q, i, a] of the copies, bits s[u, v], and for every join of three
    free profiles (u, v, w) indicators y of the four values of (s[u, v], s[u, w]).
    Returns (bits, winners), None if there is none, or 'undecided' at the time limit.
    cls: a class for every free profile; winners and bits then depend only on the classes.
    fewest: among the sections, look for one with few pairs joined crosswise (the best found
    within the time limit; not claimed to be the least)."""
    col = {}
    cls = cls or {q: q for q in free}
    xk = lambda q, i, a: ("x", cls[q], i, a)
    sk = lambda e: ("s", tuple(sorted((cls[e[0]], cls[e[1]]))))
    for q in free:
        for i in (0, 1):
            for a in range(M):
                col.setdefault(xk(q, i, a), len(col))
    for e in edges:
        col.setdefault(sk(e), len(col))
    svars = sorted({col[sk(e)] for e in edges})
    for t in tri:
        for g in itertools.product((0, 1), repeat=2):
            col[("y", t, g)] = len(col)
    rows, lo, hi = [], [], []
    def con(entries, l, h):
        rows.append(entries); lo.append(l); hi.append(h)
    for q in free:
        for i in (0, 1):
            con({col[xk(q, i, a)]: 1 for a in range(M)}, 1, 1)
    for (u, v, w) in tri:
        con({col[("y", (u, v, w), g)]: 1 for g in itertools.product((0, 1), repeat=2)}, 1, 1)
        for e, f in (((u, v), lambda g: g[0]), ((u, w), lambda g: g[1]), ((v, w), lambda g: g[0] ^ g[1])):
            ent = {col[("y", (u, v, w), g)]: 1 for g in itertools.product((0, 1), repeat=2) if f(g)}
            ent[col[sk(e)]] = ent.get(col[sk(e)], 0) - 1
            con(ent, 0, 0)
    if trivial:
        for e in edges:
            con({col[sk(e)]: 1}, 0, 0)
    for c, rule in ctx:
        f = sorted({q for k, q in c if k == "f"})
        for g in itertools.product((0, 1), repeat=len(f) - 1):       # the bits of f[0] with the others
            shift = dict(zip(f, (0,) + g))
            # a term that is 0 when the covering has the bits g and at least 1 otherwise
            if len(f) == 1:
                sw, const = {}, 0
            elif len(f) == 2:
                e = col[sk((f[0], f[1]))]
                sw, const = ({e: -1}, 0) if g[0] == 0 else ({e: 1}, 1)      # s, or 1 - s
            else:
                sw, const = {col[("y", tuple(f), g)]: 1}, 1                 # 1 - y
            for i in (0, 1):
                for v in itertools.product(range(M), repeat=len(f)):
                    asg = dict(zip(f, v))
                    if ok([w if k == "c" else asg[w] for k, w in c], rule):
                        continue
                    ent = dict(sw)                                          # forbid this assignment
                    for q in f:
                        k = col[xk(q, (i + shift[q]) % 2, asg[q])]
                        ent[k] = ent.get(k, 0) + 1
                    con(ent, -np.inf, len(f) - 1 + const)
    r = [k for k, e in enumerate(rows) for _ in e]
    cc = [x for e in rows for x in e]
    vv = [y for e in rows for y in e.values()]
    A = coo_matrix((vv, (r, cc)), shape=(len(rows), len(col))).tocsr()
    obj = np.zeros(len(col))
    if fewest:
        obj[svars] = 1
    res = milp(obj, constraints=[LinearConstraint(A, lo, hi)],
               integrality=np.ones(len(col)), bounds=Bounds(0, 1), options={"time_limit": time_limit})
    if res.status == 2:
        return None
    if res.x is None:
        return "undecided"
    x = np.round(res.x).astype(int)
    bit = {e: int(x[col[sk(e)]]) for e in edges}
    val = {(q, i): max(range(M), key=lambda a: x[col[xk(q, i, a)]]) for q in free for i in (0, 1)}
    check(ctx, tri, bit, val)
    return bit, val


def check(ctx, tri, bit, val):
    """The definition, without the integer program."""
    for (u, v, w) in tri:
        assert (bit[(u, v)] + bit[(v, w)] + bit[(u, w)]) % 2 == 0
    for c, rule in ctx:
        f = sorted({q for k, q in c if k == "f"})
        for i in (0, 1):
            copy = {q: (i + (bit[(f[0], q)] if q != f[0] else 0)) % 2 for q in f}
            assert ok([w if k == "c" else val[(w, copy[w])] for k, w in c], rule)


def describe(free, edges, sec):
    if sec is None:
        return "none"
    if sec == "undecided":
        return "not decided within the time limit"
    bit, val = sec
    return (f"found and checked; {sum(val[(q, 0)] != val[(q, 1)] for q in free)} profiles have two different "
            f"winners, {sum(bit.values())} pairs are joined crosswise")


def part1():
    R, profiles, index, winner = S.setup(M, 8)
    nm = names(R)
    core = [index[tuple(d.get(s, 0) for s in nm)] for _, d in CORE8]
    lab = {q: name for q, (name, _) in zip(core, CORE8)}
    free, ctx, edges, tri, _ = scenario(8, set(core))
    print(f"Part 1. the ten profiles: {len(ctx)} joins with a free profile; {len(edges)} pairs of free "
          f"profiles occur together; joins of three free profiles: "
          + ", ".join("{" + ", ".join(lab[q] for q in t) + "}" for t in tri))
    sec = section(free, ctx, edges, tri)
    print(f"        double covering of the complex with a section: {describe(free, edges, sec)}")
    if isinstance(sec, tuple):
        bit, val = sec
        print("        winners of the two copies  "
              + "  ".join(f"{lab[q]} {'abc'[val[(q, 0)]]}{'abc'[val[(q, 1)]]}" for q in core))
        print("        pairs joined crosswise: " + ", ".join(f"{lab[u]}-{lab[v]}" for (u, v) in edges if bit[(u, v)]))
    print(f"        with no pair joined crosswise (a deterministic rule): "
          f"{describe(free, edges, section(free, ctx, edges, tri, trivial=True))}")


def whole(label, n, extensions):
    free, ctx, edges, tri, _ = scenario(n, extensions=extensions)
    print(f"{label} {n} voters, {'joins and extensions' if extensions else 'joins'}: {len(free)} profiles without a "
          f"Condorcet winner, {len(ctx)} contexts that hold one, {len(edges)} pairs that occur together")
    print(f"        double covering of the complex with a section: {describe(free, edges, section(free, ctx, edges, tri))}")


def classes(n):
    """The class of a profile: its size and the numbers of voters ranking a above b, b above c, c above a."""
    free, ctx, edges, tri, (R, profiles, index, winner) = scenario(n, extensions=True)
    above = lambda r, x, y: R[r].index(x) < R[r].index(y)
    cls = {q: (sum(profiles[q]),) + tuple(sum(c for r, c in enumerate(profiles[q]) if above(r, x, y))
                                          for x, y in ((0, 1), (1, 2), (2, 0))) for q in free}
    return free, ctx, edges, tri, cls


DATA = ("double_cover8_classes.csv", "double_cover8_crosswise.csv")


def search_by_class(time_limit=240):
    """Find a rule that depends only on the class, with few crosswise pairs, and write the two data files."""
    free, ctx, edges, tri, cls = classes(8)
    sec = section(free, ctx, edges, tri, cls=cls, fewest=True, time_limit=time_limit)
    assert isinstance(sec, tuple), sec
    bit, val = sec
    with open(DATA[0], "w") as f:
        f.write("size,ab,bc,ca,copy0,copy1\n")
        for c in sorted(set(cls.values())):
            q = next(q for q in free if cls[q] == c)
            f.write(",".join(map(str, c)) + f",{'abc'[val[(q, 0)]]},{'abc'[val[(q, 1)]]}\n")
    with open(DATA[1], "w") as f:
        f.write("size1,ab1,bc1,ca1,size2,ab2,bc2,ca2\n")
        for c, d in sorted({tuple(sorted((cls[u], cls[v]))) for (u, v), b in bit.items() if b}):
            f.write(",".join(map(str, c + d)) + "\n")


def part5():
    """The stored rule by class: read the two files and check them against the definition."""
    free, ctx, edges, tri, cls = classes(8)
    rows = [l.strip().split(",") for l in open(DATA[0])][1:]
    win = {tuple(map(int, r[:4])): ("abc".index(r[4]), "abc".index(r[5])) for r in rows}
    cross = {tuple(map(int, l.strip().split(","))) for l in list(open(DATA[1]))[1:]}
    cross = {tuple(sorted((t[:4], t[4:]))) for t in cross}
    assert set(win) == set(cls.values())
    val = {(q, i): win[cls[q]][i] for q in free for i in (0, 1)}
    bit = {(u, v): int(tuple(sorted((cls[u], cls[v]))) in cross) for (u, v) in edges}
    check(ctx, tri, bit, val)
    together = {tuple(sorted((cls[u], cls[v]))) for (u, v) in edges}
    assert cross <= together
    print(f"Part 5. the rule stored by class ({DATA[0]}, {DATA[1]}): {len(win)} classes of profiles without a "
          f"Condorcet winner, {sum(a != b for a, b in win.values())} with two different winners; "
          f"{len(cross)} of {len(together)} pairs of classes that occur together are joined crosswise; "
          f"checked on all {len(ctx)} joins and extensions and both copies")


if __name__ == "__main__":
    if "--search" in sys.argv:
        search_by_class()
    part1()
    whole("Part 2.", 8, False)
    whole("Part 3.", 8, True)
    whole("Part 4.", 9, False)
    part5()
