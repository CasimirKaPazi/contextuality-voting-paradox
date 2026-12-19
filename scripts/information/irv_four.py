"""Instant runoff with four candidates: what the winner of a poll that confirms itself can lose.

Used in notes/strategy/strategic-information/loss-by-method.md, Section 2a.

Candidates L, R, d, b. The poll expects an order of elimination and that L wins. A ballot matters in a
tie for last place in the first round (weights e1), in the second round after some candidate went
first (e2), and in a tied final (f); it supports its highest candidate still present. The candidate b
is expected to win every final it reaches. Three cases:
  I safe:        b is last in first places and, should another candidate go first, is safe after that;
  I last again:  b is last in first places and would be last again in the second round;
  II:            d goes first, b second; should another candidate go first, d goes second and b wins.
For given weights the largest loss of L against b over all electorates whose best replies confirm the
poll is a linear programme (utilities on a grid).

1. Weights drawn freely, and weights in order: an event that needs b, or another candidate, to have
   passed a tie first is at most as likely as that tie.
2. The same with b at 1 for every voter (everybody's favourite).
3. Case "I last again" with weight only on ties that need nothing to have happened before: no ballot's
   value depends on the utility of b, and L, b, x, y against b, L, x, y for all utilities of the grid.
4. Weights in order taken at their caps (each event as likely as the tie it needs, or much less),
   for one rescue in the first and in the second round; and, for the first round, the largest loss
   against the bound 1/4 + (3/4) psi of Proposition 6, with psi = phi / (1 + phi) and phi twice the
   weight of the later ties and finals of b over the weight of its ties in the first round.
Argument: number of draws for each case (default 400; about a minute). Needs numpy and scipy.
"""
import itertools
import sys

import numpy as np
from scipy.optimize import linprog

L, R, D, B = 0, 1, 2, 3
C = range(4)
RANK = list(itertools.permutations(C))
PAIRS = list(itertools.combinations(C, 2))
GRID = [0, .05, .3, .7, .95, 1.]
key = lambda x, y: (min(x, y), max(x, y))
name = lambda r: "".join("LRdb"[c] for c in r)


def setup(order, safe):
    pos = {c: i for i, c in enumerate(order)}

    def wpair(x, y):
        if B in (x, y):
            return B
        return x if pos[x] > pos[y] else y

    def W3(S):
        S = sorted(S, key=lambda c: pos[c])
        if B in S and (safe == "all" or (safe == "offpath" and set(S) != set(order[1:]))):
            return B
        return wpair(S[1], S[2])
    return wpair, W3


def values(U, e1, e2, f, wpair, W3):
    V = np.zeros((len(U), 24))
    for k, r in enumerate(RANK):
        t = r[0]
        for y in C:
            if y != t:
                V[:, k] += e1[key(t, y)] * (U[:, W3([c for c in C if c != y])] - U[:, W3([c for c in C if c != t])])
        for z in C:
            T = [c for c in C if c != z]
            t2 = next(c for c in r if c != z)
            for y in T:
                if y != t2:
                    c3 = [c for c in T if c not in (t2, y)][0]
                    V[:, k] += e2[z][key(t2, y)] * (U[:, wpair(t2, c3)] - U[:, wpair(y, c3)])
        for x, y in PAIRS:
            s = 1 if r.index(x) < r.index(y) else -1
            V[:, k] += f[(x, y)] * s * (U[:, x] - U[:, y])
    return V


def solve(U, V, order, wpair):
    I, K = np.nonzero(V >= V.max(1, keepdims=True) - 1e-10)
    firstin = lambda S: np.array([[next(c for c in r if c in S) == x for x in C] for r in RANK], float)[K]
    above = lambda x, y: np.array([1. if r.index(x) < r.index(y) else -1. for r in RANK])[K]
    A = []
    S = list(C)
    for step in range(2):                         # the expected eliminations
        out = order[step]
        fi = firstin(S)
        A += [fi[:, out] - fi[:, x] for x in S if x != out]
        S = [c for c in S if c != out]
    for x, y in PAIRS:                            # the expected winners of the finals
        w = wpair(x, y)
        A.append(-above(w, y if w == x else x))
    r = linprog(-(U[I, B] - U[I, order[-1]]), A_ub=np.array(A), b_ub=np.zeros(len(A)),
                A_eq=[np.ones(len(I))], b_eq=[1], bounds=(0, 1), method="highs")
    return (-r.fun, r.x, I, K) if r.status == 0 else None


def draw(rng, order, free):
    lo = rng.choice([-5, -3, -1.5])
    prim = lambda: 10 ** rng.uniform(lo, 0)
    if free:
        return ({p: prim() for p in PAIRS},
                {z: {p: prim() for p in PAIRS if z not in p} for z in C},
                {p: 10 ** rng.uniform(lo, 1) for p in PAIRS})
    frac = lambda: 10 ** rng.uniform(lo, 0)
    o1, o2, o3, o4 = order
    e1, e2, f = {}, {z: {} for z in C}, {}
    for x in C:
        if x != o1:
            e1[key(o1, x)] = prim()
    for x, y in PAIRS:
        if o1 not in (x, y):
            e1[(x, y)] = min(e1[key(o1, x)], e1[key(o1, y)]) * frac()
    e2[o1][key(o2, o3)], e2[o1][key(o2, o4)] = prim(), prim()
    e2[o1][key(o3, o4)] = min(e2[o1][key(o2, o3)], e2[o1][key(o2, o4)]) * frac()
    for z in C:
        if z != o1:
            for p in PAIRS:
                if z not in p:
                    e2[z][p] = e1[key(o1, z)] * frac()
    f[key(o3, o4)] = 10 ** rng.uniform(lo, 1)
    f[key(o2, o3)] = e2[o1][key(o2, o4)] * frac()
    f[key(o2, o4)] = e2[o1][key(o2, o3)] * frac()
    for x in (o2, o3, o4):
        f[key(o1, x)] = max(e1[key(o1, c)] for c in C if c != o1) * frac()
    return e1, e2, f


CASES = (("I safe", [B, D, R, L], "all"), ("I last again", [B, D, R, L], "none"), ("II", [D, B, R, L], "offpath"))
n = int(sys.argv[1]) if len(sys.argv) > 1 else 400
rng = np.random.default_rng(1)
UALL = np.array(list(itertools.product(GRID, repeat=4)))
UFAV = np.array([u + (1.,) for u in itertools.product(GRID, repeat=3)])

for label, U in (("1. all electorates", UALL), ("2. b at 1 for every voter", UFAV)):
    print(label)
    for case, order, safe in CASES:
        wpair, W3 = setup(order, safe)
        out = []
        for free in (True, False):
            best = (0, None)
            for _ in range(n):
                s = solve(U, values(U, *draw(rng, order, free), wpair, W3), order, wpair)
                if s and s[0] > best[0]:
                    best = s
            out.append(best)
        print(f"   {case:13s} largest loss: weights free {out[0][0]:.3f}, weights in order {out[1][0]:.3f}")
        if case == "I last again" and U is UFAV:
            v, x, I, K = out[1]
            for j in np.argsort(-x)[:6]:
                if x[j] > 1e-6:
                    print(f"      share {x[j]:.3f}, utilities of L, R, d, b {U[I[j]]}, ballot {name(RANK[K[j]])}")

# 3. one rescue is not enough
order = [B, D, R, L]
wpair, W3 = setup(order, "none")
ok_L = no_b = True
for _ in range(200):
    e1 = {p: 10 ** rng.uniform(-3, 0) for p in PAIRS}
    e2 = {z: {p: (10 ** rng.uniform(-3, 0) if z == B else 0.) for p in PAIRS if z not in p} for z in C}
    f = {p: (0. if B in p else 10 ** rng.uniform(-3, 1)) for p in PAIRS}
    V = values(UALL, e1, e2, f, wpair, W3)
    for x, y in ((R, D), (D, R)):
        d = V[:, RANK.index((L, B, x, y))] - V[:, RANK.index((B, L, x, y))]
        ok_L &= bool((d[UALL[:, L] > UALL[:, R]] > 1e-12).all())
    # the value of no ballot depends on what b is worth
    W = V.reshape(6, 6, 6, 6, 24)
    no_b &= bool(np.abs(W - W[:, :, :, :1]).max() < 1e-12)
print(f"3. I last again, no weight on events that need a tie to have been passed: the value of a ballot does not depend "
      f"on the utility of b: {no_b}; L, b, x, y is better than b, L, x, y for every voter who prefers L to R: {ok_L}")


# 4. weights in order at their caps, and the bound of Proposition 6
def caps(order):
    o1, o2, o3, o4 = order
    ch = lambda: rng.choice([1, 1, .3, 1e-6])
    e1, e2, f = {}, {z: {} for z in C}, {}
    for x in C:
        if x != o1:
            e1[key(o1, x)] = ch()
    for x, y in PAIRS:
        if o1 not in (x, y):
            e1[(x, y)] = min(e1[key(o1, x)], e1[key(o1, y)]) * ch()
    e2[o1][key(o2, o3)], e2[o1][key(o2, o4)] = ch(), ch()
    e2[o1][key(o3, o4)] = min(e2[o1][key(o2, o3)], e2[o1][key(o2, o4)]) * ch()
    for z in C:
        if z != o1:
            for p in PAIRS:
                if z not in p:
                    e2[z][p] = e1[key(o1, z)] * ch()
    f[key(o3, o4)] = rng.choice([10, 1, .1, 1e-6])
    f[key(o2, o3)] = e2[o1][key(o2, o4)] * ch()
    f[key(o2, o4)] = e2[o1][key(o2, o3)] * ch()
    for x in (o2, o3, o4):
        f[key(o1, x)] = max(e1[key(o1, c)] for c in C if c != o1) * ch()
    return e1, e2, f


def bound(e1, e2, f):
    E = sum(e1[key(B, x)] for x in (L, R, D))
    G = sum(e2[z][key(B, y)] for z in (L, R, D) for y in (L, R, D) if y != z) + sum(f[key(B, x)] for x in (L, R, D))
    phi = 2 * G / E
    return .25 + .75 * phi / (1 + phi)


print("4. weights in order at their caps")
for case, order, safe in (CASES[0], CASES[2]):
    wpair, W3 = setup(order, safe)
    best = 0
    for _ in range(max(n // 3, 1)):
        s = solve(UALL, values(UALL, *caps(order), wpair, W3), order, wpair)
        if s:
            best = max(best, s[0])
    print(f"   {case:13s} largest loss {best:.3f}")
wpair, W3 = setup(CASES[0][1], "all")
above, gaps = 0, []
for i in range(n):
    e1, e2, f = caps(CASES[0][1]) if i % 2 else draw(rng, CASES[0][1], True)
    if not i % 2:
        for z in (L, R, D):
            for y in (L, R, D):
                if y != z:
                    e2[z][key(B, y)] *= 10 ** rng.uniform(-3, 0)
        for x in (L, R, D):
            f[key(B, x)] *= 10 ** rng.uniform(-4, -1)
    s = solve(UALL, values(UALL, e1, e2, f, wpair, W3), CASES[0][1], wpair)
    if s:
        above += s[0] > bound(e1, e2, f) + 1e-7
        gaps.append(bound(e1, e2, f) - s[0])
print(f"   I safe: {len(gaps)} sets of weights; loss above the bound of Proposition 6 in {above};"
      f" nearest to the bound {min(gaps):.3f}")
