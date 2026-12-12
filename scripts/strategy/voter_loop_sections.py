"""One voter's loop as a loop of relations (working note *Loops inside a System*, Section 9).

Three alternatives a, b, c. The voter's ranking goes once around the hexagon
abc -> bac -> bca -> cba -> cab -> acb -> abc. The variables are the outcomes at the six rankings;
the context of a step that raises y over x allows the outcome to stay or to change from x to y
(the swap lemma of *The Global Form*, Section 7).

Checked:
1. The loop has exactly 7 global sections. They are the rules "the voter's best alternative in a
   set O", one for each non-empty set O of alternatives, and each is strategy-proof.
2. Lifted to the integers (the triangle a -> b -> c -> a unrolled), six sections return to where
   they started and one, O = {a, b, c}, returns three steps higher: winding 0 or 1.
3. If a context allows the outcome to change within the swapped pair in either direction, the
   loop has 18 sections, with windings -2, -1, 0 and 1.
4. For rules that are not strategy-proof the windings are no class: under Borda's rule and under
   plurality (ties to the first alternative in the order a, b, c) a voter's winding is 0 at some
   contexts and 1 at others, and some squares of two voters' steps have winding (2 of 36 for
   Borda with two voters, 36 of 648 with three, 24 of 648 for plurality with three).
"""
from itertools import product

HEX = ["abc", "bac", "bca", "cba", "cab", "acb"]
IDX = {"a": 0, "b": 1, "c": 2}


def steps():
    out = []
    for k in range(6):
        r, s = HEX[k], HEX[(k + 1) % 6]
        i = [j for j in range(3) if r[j] != s[j]]
        out.append((r[i[0]], r[i[1]]))  # the step raises the second over the first
    return out


def winding(o):
    lift = sum(((IDX[o[(k + 1) % 6]] - IDX[o[k]] + 1) % 3) - 1 for k in range(6))
    assert lift % 3 == 0
    return lift // 3


def step(x, y):
    return ((IDX[y] - IDX[x] + 1) % 3) - 1


def borda(p):
    sc = {x: sum(2 - r.index(x) for r in p) for x in "abc"}
    return max("abc", key=lambda x: (sc[x], -IDX[x]))


def plurality(p):
    sc = {x: sum(r[0] == x for r in p) for x in "abc"}
    return max("abc", key=lambda x: (sc[x], -IDX[x]))


def windings_of_rule(rule, n):
    """Winding of each voter's loop at every context, and the squares with winding."""
    degs = {}
    for i in range(n):
        for c in product(range(6), repeat=n - 1):
            def prof(k):
                pos = list(c)
                pos.insert(i, k)
                return [HEX[j] for j in pos]
            w = sum(step(rule(prof(k)), rule(prof((k + 1) % 6))) for k in range(6)) // 3
            degs.setdefault(i, set()).add(w)
    bad = total = 0
    for p in product(range(6), repeat=n):
        for i in range(n):
            for j in range(i + 1, n):
                def q(a, b):
                    pos = list(p)
                    pos[i] = (p[i] + a) % 6
                    pos[j] = (p[j] + b) % 6
                    return rule([HEX[t] for t in pos])
                w = (step(q(0, 0), q(1, 0)) + step(q(1, 0), q(1, 1))
                     + step(q(1, 1), q(0, 1)) + step(q(0, 1), q(0, 0)))
                total += 1
                bad += w != 0
    return degs, bad, total


def main():
    st = steps()
    directed, undirected = [], []
    for o in product("abc", repeat=6):
        pairs = [(o[k], o[(k + 1) % 6]) for k in range(6)]
        if all(p[0] == p[1] or p == st[k] for k, p in enumerate(pairs)):
            directed.append(o)
        if all(p[0] == p[1] or set(p) == set(st[k]) for k, p in enumerate(pairs)):
            undirected.append(o)
    assert len(directed) == 7
    seen = set()
    for o in directed:
        opts = set(o)
        assert o == tuple(next(c for c in r if c in opts) for r in HEX)
        assert all(r.index(o[k]) <= r.index(o[m]) for k, r in enumerate(HEX) for m in range(6))
        seen.add(frozenset(opts))
        print("".join(o), "O =", "".join(sorted(opts)), "winding", winding(o))
    assert len(seen) == 7
    assert sorted(winding(o) for o in directed) == [0] * 6 + [1]
    assert len(undirected) == 18
    print("without the direction:", len(undirected), "sections, windings",
          sorted(set(winding(o) for o in undirected)))
    for name, rule, n, want in (("Borda", borda, 2, 2), ("Borda", borda, 3, 36),
                                ("plurality", plurality, 3, 24)):
        degs, bad, total = windings_of_rule(rule, n)
        assert all(v == {0, 1} for v in degs.values()) and bad == want
        print(name, n, "voters: windings by context", degs, "; squares with winding", bad,
              "of", total)
    print("all checks passed")


if __name__ == "__main__":
    main()
