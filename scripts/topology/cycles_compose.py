"""How Condorcet cycles of three compose in tournaments with up to seven alternatives
(How Cycles Compose).

For every tournament up to renaming, the cycles of three are taken as triangles and glued along the
pairs they share.

1. For the strong tournaments: how many are nested (a proper set of at least two alternatives
   stands alike to every other one), how many pairs lie in no cycle of three, and the homology of the complex of cycles of three. A loop in it that no cycles of three fill is a
   circulation along cycles that is not a sum of cycles of three.
2. Which of the complexes are surfaces, closed or with a rim, and which: Euler number,
   orientability, number of rims.
3. The tournament of order seven in which every pair has a common superior: the torus, its two
   classes of triangles, the steps 1, 2, 4 as loops on it, and the assignment of
   "not" to the steps 1 and 2, which is consistent on every cycle of three and not on 0, 1, ..., 6.
4. The number of alternatives that the maximal lottery uses, with all margins one.

Needs numpy; takes a few seconds.
"""
import collections
import itertools

import numpy as np


def canon(t, n):
    """t: tuple of rows of 0 and 1. Canonical form by permutations that sort a vertex invariant."""
    sc = [sum(r) for r in t]
    inv = [(sc[i], tuple(sorted(sc[j] for j in range(n) if t[i][j])),
            sum(t[i][j] and t[j][k] and t[k][i] for j in range(n) for k in range(n))) for i in range(n)]
    groups = [[i for i in range(n) if inv[i] == v] for v in sorted(set(inv))]
    best = None
    for p in itertools.product(*(itertools.permutations(g) for g in groups)):
        o = [i for g in p for i in g]
        c = tuple(tuple(t[a][b] for b in o) for a in o)
        if best is None or c < best:
            best = c
    return best


def tournaments(n):
    if n == 1:
        return [((0,),)]
    out = set()
    for t in tournaments(n - 1):
        for w in itertools.product((0, 1), repeat=n - 1):
            s = tuple(t[i] + (1 - w[i],) for i in range(n - 1)) + (w + (0,),)
            out.add(canon(s, n))
    return sorted(out)


def strong(t, n):
    def reach(rel):
        seen, st = {0}, [0]
        while st:
            x = st.pop()
            for y in range(n):
                if rel(x, y) and y not in seen:
                    seen.add(y)
                    st.append(y)
        return len(seen) == n
    return reach(lambda x, y: t[x][y]) and reach(lambda x, y: t[y][x])


def nested(t, n):
    return any(all(len({t[x][s] for s in S}) == 1 for x in range(n) if x not in S)
               for k in range(2, n) for S in itertools.combinations(range(n), k))


def triangles(t, n):
    """Cycles of three as (a, b, c) with a over b over c over a, a the smallest."""
    out = []
    for a, b, c in itertools.combinations(range(n), 3):
        if t[a][b] and t[b][c] and t[c][a]:
            out.append((a, b, c))
        elif t[a][c] and t[c][b] and t[b][a]:
            out.append((a, c, b))
    return out


def rank_mod(M, p):
    M = [[int(x) % p for x in r] for r in M]
    r = 0
    for c in range(len(M[0])):
        k = next((i for i in range(r, len(M)) if M[i][c]), None)
        if k is None:
            continue
        M[r], M[k] = M[k], M[r]
        inv = pow(M[r][c], -1, p)
        M[r] = [x * inv % p for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c]:
                f = M[i][c]
                M[i] = [(x - f * y) % p for x, y in zip(M[i], M[r])]
        r += 1
    return r


def homology(T):
    """Components, first Betti number, primes up to 7 with torsion, second Betti number."""
    V = sorted({x for t in T for x in t})
    arcs = sorted({(t[i], t[(i + 1) % 3]) for t in T for i in range(3)})
    ia = {a: i for i, a in enumerate(arcs)}
    d2 = np.zeros((len(arcs), len(T)), int)
    for j, t in enumerate(T):
        for i in range(3):
            d2[ia[t[i], t[(i + 1) % 3]], j] = 1
    d1 = np.zeros((len(V), len(arcs)), int)
    for (a, b), i in ia.items():
        d1[V.index(a), i] -= 1
        d1[V.index(b), i] += 1
    r1, r2 = np.linalg.matrix_rank(d1), np.linalg.matrix_rank(d2)
    b1 = len(arcs) - r1 - r2
    tors = tuple(p for p in (2, 3, 5, 7) if rank_mod(d2, p) < r2)
    return len(V) - r1, int(b1), tors, len(T) - r2, len(V), len(arcs)


def surface(T):
    """None, or (Euler number, orientable, number of rims) if the complex is a surface."""
    pair = collections.defaultdict(list)
    for t in T:
        for p in itertools.combinations(t, 2):
            pair[frozenset(p)].append(t)
    if any(len(v) > 2 for v in pair.values()):
        return None
    V = {x for t in T for x in t}
    for v in V:                             # the link of every corner is a circle or a path
        link = collections.defaultdict(set)
        for t in T:
            if v in t:
                a, b = [x for x in t if x != v]
                link[a].add(b)
                link[b].add(a)
        seen, st = set(), [next(iter(link))]
        while st:
            x = st.pop()
            if x not in seen:
                seen.add(x)
                st += link[x]
        if len(seen) != len(link):
            return None
    col, st = {T[0]: 0}, [T[0]]             # beating runs a shared pair the same way in both
    orient = True
    while st:
        t = st.pop()
        for p in itertools.combinations(t, 2):
            for u in pair[frozenset(p)]:
                if u != t:
                    if u not in col:
                        col[u] = 1 - col[t]
                        st.append(u)
                    elif col[u] == col[t]:
                        orient = False
    if len(col) < len(T):
        return None
    rim = collections.defaultdict(set)
    for p, v in pair.items():
        if len(v) == 1:
            a, b = p
            rim[a].add(b)
            rim[b].add(a)
    rims, seen = 0, set()
    for v in rim:
        if v not in seen:
            rims += 1
            st = [v]
            while st:
                x = st.pop()
                if x not in seen:
                    seen.add(x)
                    st += rim[x]
    return len(V) - len(pair) + len(T), orient, rims


NAMES = {(2, True, 0): "sphere", (0, True, 0): "torus", (1, False, 0): "projective plane",
         (0, False, 0): "Klein bottle", (1, True, 1): "disc", (0, True, 2): "annulus",
         (0, False, 1): "Moebius band", (-1, True, 1): "torus with a hole"}


def support(t, n):
    """Odd set E with a positive kernel vector that no one outside beats (margins one)."""
    G = np.array(t) - np.array(t).T
    for k in range(1, n + 1, 2):
        for E in itertools.combinations(range(n), k):
            u, s, vt = np.linalg.svd(G[np.ix_(E, E)].astype(float))
            v = vt[-1]
            v = v / v.sum() if abs(v.sum()) > 1e-9 else v
            if (v > 1e-9).all() and all(sum(v[i] * G[e, y] for i, e in enumerate(E)) > -1e-9
                                        for y in range(n)):
                return k


def main():
    for n in range(3, 8):
        ts = tournaments(n)
        st = [t for t in ts if strong(t, n)]
        nest = sum(nested(t, n) for t in st)
        free = hom = 0
        hs, surf, supp = collections.Counter(), collections.Counter(), collections.Counter()
        ex = {}
        for t in st:
            T = triangles(t, n)
            c, b1, tors, b2, v, e = homology(T)
            hs[f"components {c}, unfilled loops {b1}, torsion {tors}, closed surfaces {b2}"] += 1
            free += e < n * (n - 1) // 2
            s = surface(T)
            if s:
                name = NAMES.get(s, str(s)) + (" on all pairs" if e == n * (n - 1) // 2 else "") \
                    + (f" on {v} of {n}" if v < n else "")
                surf[name] += 1
                ex.setdefault(name, T)
            supp[support(t, n)] += 1
        print(f"n = {n}: {len(ts)} tournaments, {len(st)} strong, {nest} of them nested,",
              f"{free} with a pair in no cycle of three")
        for k, v in sorted(hs.items()):
            print("    ", v, k)
        print("     surfaces:", dict(surf))
        for k, v in ex.items():
            if n <= 6 or "disc" not in k:
                print("       ", k, v)
        print("     alternatives in the maximal lottery:", dict(sorted(supp.items())))
    part3()


def part3():
    n, Q = 7, (1, 2, 4)
    t = tuple(tuple(int((j - i) % 7 in Q) for j in range(7)) for i in range(7))
    T = triangles(t, n)
    print("order seven:", surface(T), homology(T))
    A = {frozenset(((i) % 7, (i + 1) % 7, (i + 3) % 7)) for i in range(7)}
    B = {frozenset(x) for x in T} - A
    for X in (A, B):
        c = collections.Counter(frozenset(p) for x in X for p in itertools.combinations(x, 2))
        assert len(X) == 7 and len(c) == 21 and set(c.values()) == {1}
    print("two classes of seven triangles, each with every pair exactly once (a Fano plane)")
    arcs = [(i, (i + d) % 7) for i in range(7) for d in Q]
    M = np.array([[int((a, b) in [(x[k], x[(k + 1) % 3]) for k in range(3)]) for a, b in arcs]
                  for x in T])
    r = np.linalg.matrix_rank(M)
    for d in Q:
        f = np.array([[int((b - a) % 7 == d) for a, b in arcs]])
        print("loop with step", d, "is a combination of cycles of three:",
              np.linalg.matrix_rank(np.vstack([M, f])) == r)
    # "not" on the steps 1 and 2, "the same" on the step 4
    neg = np.array([int((b - a) % 7 in (1, 2)) for a, b in arcs])
    assert (M @ neg % 2 == 0).all()
    print("an even number of nots on every cycle of three; on 0, 1, ..., 6:", 7)


if __name__ == "__main__":
    main()
