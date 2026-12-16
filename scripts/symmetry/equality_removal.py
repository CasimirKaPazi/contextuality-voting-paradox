"""Ties of the maximal lottery broken by removing random voters (Equality of Voters and
Alternatives, Section 9, "Removing voters instead"). Strict rankings; all lotteries are exact.

A tie needs an even number n of voters. Compared with "the voter votes again" (p + eps r):
  whole   one voter is removed, p - r, and the maximal lottery of the rest is taken (n - 1 is odd,
          so it is unique);
  small   the weight of one random voter is lowered a little, p - eps r;
  stage j the weight of all but j random voters is lowered a little, p + eps S with |S| = j odd.

Checks:
  1. stage 1 is the voter voting again, stage n - 1 is "small", which is the voter voting again
     with the reversed ballot; every stage gives a maximal lottery of p;
  2. at full ties "whole" and "small" draw a voter and elect the voter's last candidate, and a
     candidate whom nobody ranks first can win;
  3. the tie between two cycles of Section 5: the share of each rule, and the voters' pulls on the
     Pfaffian, which sum to zero;
  4. "small" is independent of clones; "whole" is not, and can leave the set of maximal lotteries;
     the first examples found on random profiles of growing size;
  5. averaging the maximal lottery over one removal changes it at profiles that are not ties, so
     a removal is not neutral for it as it is for random ballot.
Run: python3 equality_removal.py   (standard library only)
"""
import itertools
import random
from fractions import Fraction as F

rnd = random.Random(5)


def margins(profile, m):
    G = [[0] * m for _ in range(m)]
    for r in profile:
        for i, x in enumerate(r):
            for y in r[i + 1:]:
                G[x][y] += 1
                G[y][x] -= 1
    return G


# polynomials in eps as tuples of coefficients, lowest power first
def add(a, b, s=1):
    n = max(len(a), len(b))
    c = [(a[i] if i < len(a) else 0) + s * (b[i] if i < len(b) else 0) for i in range(n)]
    while c and c[-1] == 0:
        c.pop()
    return tuple(c)


def mul(a, b):
    if not a or not b:
        return ()
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return tuple(c)


def order(a):
    return next(i for i, c in enumerate(a) if c)


def sgn(a):
    return 0 if not a else (1 if a[order(a)] > 0 else -1)


def pf(M, S):
    if not S:
        return (1,)
    out = ()
    for j in range(1, len(S)):
        out = add(out, mul(M[S[0]][S[j]], pf(M, S[1:j] + S[j + 1:])), 1 if j % 2 else -1)
    return out


def limit(G, R=None):
    """Limit of the maximal lottery of G + eps R for eps -> 0+; None if it is not unique there."""
    m = len(G)
    M = [[add((G[x][y],), (0, R[x][y]) if R else ()) for y in range(m)] for x in range(m)]
    for size in range(1, m + 1, 2):
        for E in itertools.combinations(range(m), size):
            v = [pf(M, E[:j] + E[j + 1:]) for j in range(size)]
            s = {sgn(a) * (-1) ** j for j, a in enumerate(v)}
            if len(s) != 1 or 0 in s:
                continue
            s = s.pop()
            if any(sgn(pf(M, E + (y,))) != s for y in range(m) if y not in E):
                continue
            k = min(order(a) for a in v)
            c = [abs(a[k]) if order(a) == k else 0 for a in v]
            out = [F(0)] * m
            for x, a in zip(E, c):
                out[x] = F(a, sum(c))
            return tuple(out)
    return None


def mean(ls):
    ls = list(ls)
    return tuple(sum(c) / len(ls) for c in zip(*ls))


def is_max(q, G):
    m = len(G)
    return all(sum(q[x] * G[x][y] for x in range(m)) >= 0 for y in range(m))


def again(p, m):
    G = margins(p, m)
    return mean(limit(G, margins([r], m)) for r in p)


def small(p, m):
    G = margins(p, m)
    return limit(G) or mean(limit(G, margins([r[::-1]], m)) for r in p)


def stage(p, m, j):
    G = margins(p, m)
    return mean(limit(G, margins(S, m)) for S in itertools.combinations(p, j))


def whole(p, m):
    return limit(margins(p, m)) or mean(limit(margins(p[:i] + p[i + 1:], m)) for i in range(len(p)))


def share(p, m, pos):
    return tuple(F(sum(r[pos] == x for r in p), len(p)) for x in range(m))


def show(q):
    return "(" + ", ".join(str(a) for a in q) + ")"


def name(p):
    return " ".join("".join("abcdef"[x] for x in r) for r in p)


def draw(m, n):
    P = list(itertools.permutations(range(m)))
    return [rnd.choice(P) for _ in range(n)]


def clone(p, x, m):
    """x replaced by x and m, each first on half of the ballots, so that the clones tie."""
    first = set(rnd.sample(range(len(p)), len(p) // 2))
    return [tuple(z for y in r for z in (((x, m) if i in first else (m, x)) if y == x else (y,)))
            for i, r in enumerate(p)]


def merge(q, x):
    out = list(q[:-1])
    out[x] += q[-1]
    return tuple(out)


if __name__ == "__main__":
    ties = outside = 0
    while ties < 150:
        m, n = rnd.choice([3, 4]), rnd.choice([4, 6])
        p = draw(m, n)
        G = margins(p, m)
        if limit(G):
            continue
        ties += 1
        st = {j: stage(p, m, j) for j in range(1, n, 2)}
        assert st[1] == again(p, m) and st[n - 1] == small(p, m)
        assert all(is_max(q, G) for q in st.values())
        outside += not is_max(whole(p, m), G)
    print(f"1. {ties} ties: stage 1 = votes again, stage n-1 = small removal = votes again with the reversed "
          f"ballot; all stages maximal. Whole removal outside the maximal lotteries: {outside}")

    full = 0
    while full < 40:
        m = rnd.choice([3, 4])
        p = draw(m, rnd.choice([2, 4, 6]))
        if any(map(any, margins(p, m))):
            continue
        full += 1
        assert whole(p, m) == small(p, m) == share(p, m, -1) and again(p, m) == share(p, m, 0)
    p = [(1, 0, 2, 3), (2, 0, 1, 3), (3, 0, 2, 1), (3, 1, 2, 0)]
    p = [tuple("abcd".index(c) for c in s) for s in ("bacd", "cabd", "dacb", "dbca")]
    print(f"2. {full} full ties: one removal gives the shares of last places. {name(p)}: votes again "
          f"{show(again(p, 4))}, removal {show(whole(p, 4))}; stages "
          + ", ".join(f"{j}: {show(stage(p, 4, j))}" for j in (1, 3)))
    eight = p + p
    print("   twice this profile, stages 1, 3, 5, 7: " + "; ".join(show(stage(eight, 4, j)) for j in (1, 3, 5, 7)))

    tie = []
    for (x, y), v in zip(itertools.combinations(range(4), 2), [-4, -4, 2, -4, -2, -4]):
        x, y = (x, y) if v > 0 else (y, x)
        rest = [z for z in range(4) if z not in (x, y)]
        tie += [(x, y, *rest), (*reversed(rest), x, y)] * (abs(v) // 2)
    G = margins(tie, 4)
    ends = {}
    for r in tie:
        e = limit(G, margins([r], 4))
        ends[e] = ends.get(e, 0) + 1
    pull = [add(pf([[add((G[x][y],), (0, margins([r], 4)[x][y])) for y in range(4)] for x in range(4)],
                   (0, 1, 2, 3)), ()) for r in tie]
    pulls = [a[1] if len(a) > 1 else 0 for a in pull]
    assert sum(pulls) == 0
    print("3. the 20-voter tie between two cycles: " + ", ".join(f"{k} voters to {show(e)}" for e, k in ends.items()))
    print(f"   votes again {show(again(tie, 4))}, small removal {show(small(tie, 4))}, whole removal "
          f"{show(whole(tie, 4))} (maximal: {is_max(whole(tie, 4), G)})")
    print(f"   the voters' pulls on the Pfaffian, which sum to zero: {sorted(pulls)}")

    best = None
    for n in (4, 6, 8):
        for _ in range(4000):
            p = draw(3, n)
            G = margins(p, 3)
            if limit(G) is None and not is_max(whole(p, 3), G):
                best = p
                break
        if best:
            break
    if best:
        print(f"4. whole removal leaves the maximal lotteries at {name(best)}, margins {margins(best, 3)}: "
              f"{show(whole(best, 3))}")
    cases = changed = settled = 0
    for _ in range(1500):
        m = rnd.choice([3, 4])
        p, x = draw(m, rnd.choice([2, 4, 6, 8])), rnd.randrange(m)
        q = clone(p, x, m)
        assert merge(small(q, m + 1), x) == small(p, m)
        cases += 1
        settled += limit(margins(p, m)) is not None
        changed += merge(whole(q, m + 1), x) != whole(p, m)
    print(f"   {cases} profiles with a candidate cloned into a tied pair: small removal independent of clones "
          f"in all; {settled} of them settled before; whole removal dependent on the clones in {changed}")
    found = None
    for n in (4, 6, 8, 10):
        for _ in range(3000):
            p = draw(3, n)
            if limit(margins(p, 3)):
                for x in range(3):
                    q = clone(p, x, 3)
                    if merge(whole(q, 4), x) != limit(margins(p, 3)):
                        found = p, x, q
                        break
            if found:
                break
        if found:
            break
    if found:
        p, x, q = found
        print(f"   found first, n = {len(p)}: {name(p)} gives {show(whole(p, 3))}; with {'abc'[x]} cloned (d): "
              f"{name(q)} gives {show(whole(q, 4))}, merged {show(merge(whole(q, 4), x))}")

    moved = total = 0
    for _ in range(200):
        m, n = rnd.choice([3, 4]), rnd.choice([3, 5])
        p = draw(m, n)
        L = limit(margins(p, m))
        total += 1
        moved += mean(whole(p[:i] + p[i + 1:], m) for i in range(n)) != L
    print(f"5. {total} odd profiles: the average over one removal differs from the maximal lottery in {moved}")
