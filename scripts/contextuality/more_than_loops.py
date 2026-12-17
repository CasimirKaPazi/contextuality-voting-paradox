"""Paradoxes on surfaces (More than Loops).

Variables are the edges of a closed surface, contexts its faces; a face asks that its edges add up
to a given number mod 2. Seen from the faces this is a graph: contexts are points, variables lines.
  1. tetrahedron, cube, octahedron, the torus of the magic square: a section exists exactly when the
     numbers asked for add up to 0; all faces but any one can always be satisfied;
  2. the loss with uniform lotteries against log(n/(n-1)), n the number of faces;
  3. a model on the tetrahedron with a larger loss: a loop of three inside it;
  4. the connected double covers of the tetrahedron's graph: always a section;
  5. translations, by trying all maps: loops into the tetrahedron, the tetrahedron into loops;
  6. four alternatives: in a tournament two cycles of three that share a pair turn opposite ways.
Run: python3 more_than_loops.py   (numpy; under a minute)
"""
import itertools
import math
import numpy as np

TETRA = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]                       # faces are points here
CUBE = [(a, b) for a, b in itertools.combinations(range(6), 2) if a // 2 != b // 2]
OCTA = [(a, b) for a, b in itertools.combinations(range(8), 2) if bin(a ^ b).count("1") == 1]
MAGIC = [(r, 3 + c) for r in range(3) for c in range(3)]
SURFACES = {"tetrahedron": (4, TETRA), "cube": (6, CUBE), "octahedron": (8, OCTA), "magic square": (6, MAGIC)}


def sums(n, E):
    """For every assignment the tuple of sums, as a number in binary."""
    tot = np.zeros(1 << len(E), dtype=int)
    X = np.arange(1 << len(E))
    for i, (a, b) in enumerate(E):
        bit = X >> i & 1
        tot ^= bit << a ^ bit << b
    return tot


print("1. and 2.")
for name, (n, E) in SURFACES.items():
    S = sums(n, E)
    reached = set(S.tolist())
    assert reached == {c for c in range(1 << n) if bin(c).count("1") % 2 == 0}
    assert all(any((s ^ c) & ~(1 << v) == 0 for s in reached) for c in range(1 << n) for v in range(n))
    # loss for c = (1, 0, ..., 0): e uniform on the allowed values of each context
    X = np.arange(1 << len(E))
    rows, tops = [], []
    for v in range(n):
        idx = [i for i, e in enumerate(E) if v in e]
        val = sum((X >> i & 1) << k for k, i in enumerate(idx))
        ok = (S >> v & 1) == (v == 0)
        rows.append((val, ok, 1 << len(idx)))
        tops.append(1 / (1 << len(idx) - 1))
    p = np.full(len(X), 1 / len(X))
    for _ in range(3000):
        g = np.zeros(len(X))
        for (val, ok, size), t in zip(rows, tops):
            q = np.bincount(val[ok], p[ok], size)
            g[ok] += t / q[val[ok]] / n
        p = p * g
        if math.log(g.max()) < 1e-9:
            break
    L = np.mean([sum(t * math.log(t / q) for q in np.bincount(val[ok], p[ok], size) if q > 0)
                 for (val, ok, size), t in zip(rows, tops)])
    print(f"   {name}: {n} faces, {len(E)} edges, section exactly for even totals; loss {L:.5f}, "
          f"log(n/(n-1)) = {math.log(n / (n - 1)):.5f}")
    assert abs(L - math.log(n / (n - 1))) < 1e-5

print("3. tetrahedron, the edges of face 0 certain to be 0, the other three faces a Liar:", end=" ")
X = np.array(list(itertools.product((0, 1), repeat=6)))
ctx = [[i for i, e in enumerate(TETRA) if v in e] for v in range(4)]
ask = [0, 1, 0, 0]
models = []
for v in range(4):
    e = {}
    for t in itertools.product((0, 1), repeat=3):
        if sum(t) % 2 == ask[v] and all(t[k] == 0 for k, i in enumerate(ctx[v]) if 0 in TETRA[i]):
            e[t] = 1
    models.append({t: 1 / len(e) for t in e})
A = np.array([[float(tuple(x[ctx[v]]) == t) for x in X] for v in range(4) for t in models[v]])
w = np.array([models[v][t] for v in range(4) for t in models[v]])
p = np.full(64, 1 / 64)
for _ in range(20000):
    p = p * (A.T @ (w / (A @ p)) / 4)
L = float(np.sum(w * np.log(w / (A @ p))) / 4)
print(f"loss {L:.4f}, 3/4 log(3/2) = {.75 * math.log(1.5):.4f}, log(4/3) = {math.log(4 / 3):.4f}")

count = 0
for flip in itertools.product((0, 1), repeat=6):
    E2 = [((a, s), (b, s ^ f)) for (a, b), f in zip(TETRA, flip) for s in (0, 1)]
    num = {v: i for i, v in enumerate((a, s) for a in range(4) for s in (0, 1))}
    E2 = [(num[a], num[b]) for a, b in E2]
    comp = {0}
    while True:
        new = comp | {b for a, b in E2 if a in comp} | {a for a, b in E2 if b in comp}
        if new == comp:
            break
        comp = new
    if len(comp) == 8:
        count += 1
        assert sum(1 << num[0, s] for s in (0, 1)) in set(sums(8, E2).tolist())
print(f"4. {count} connected double covers of the tetrahedron's graph, all with a section")

FUN = [(0, 0), (1, 1), (0, 1), (1, 0)]


def translate(S_ctx, S_var, T_ctx, T_var, free=True):
    """S_ctx, T_ctx: lists of (variables, sum mod 2). Backtracking over what each variable of T reads and how.
    free: a constant need not read anything, so it puts no condition on the contexts."""
    def fits(vs, c, read):
        used = sorted({read[v][0] for v in vs if not free or read[v][1] not in FUN[:2]})
        home = [(vv, cc) for vv, cc in S_ctx if set(used) <= set(vv)]
        if not home:
            return False
        vv, cc = home[0]
        for t in itertools.product((0, 1), repeat=len(vv)):
            if sum(t) % 2 == cc:
                val = dict(zip(vv, t))
                if sum(read[v][1][val.get(read[v][0], 0)] for v in vs) % 2 != c:
                    return False
        return True

    def go(i, read):
        if i == T_var:
            return True
        for r in itertools.product(range(S_var), FUN):
            read[i] = r
            if all(fits(vs, c, read) for vs, c in T_ctx if max(vs) == i) and go(i + 1, read):
                return True
        del read[i]
        return False
    return go(0, {})


def liar(n):
    return [((i, (i + 1) % n), int(i == 0)) for i in range(n)], n


tetra = [(tuple(ctx[v]), int(v == 0)) for v in range(4)], 6
print("5. Liar of n into the tetrahedron:", {n: translate(*liar(n), *tetra) for n in (3, 4, 5)},
      "\n   if constants have to read a variable as well:", {n: translate(*liar(n), *tetra, False) for n in (3, 4, 5)})
print("   tetrahedron into the Liar of n:", {n: translate(*tetra, *liar(n)) for n in (3, 4, 5, 6)})

for bits in itertools.product((1, -1), repeat=6):
    m = {}
    for (a, b), s in zip(TETRA, bits):
        m[a, b], m[b, a] = s, -s
    faces = [(0, 1, 2), (0, 2, 3), (0, 3, 1), (1, 3, 2)]                        # oriented outwards
    c = [m[a, b] + m[b, d] + m[d, a] for a, b, d in faces]
    assert sum(c) == 0 and sum(abs(x) == 3 for x in c) <= 2 and {3, -3} != {x for x in c if x == 3}
    assert c.count(3) <= 1 and c.count(-3) <= 1
print("6. all 64 tournaments: the circulations of the four triples add up to 0; at most one cycle each way")
