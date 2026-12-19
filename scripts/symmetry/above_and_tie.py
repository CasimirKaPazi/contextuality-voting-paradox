"""'Above' and the tie: checks for three alternatives (and the order of
components for four).

Part 1. Heights for the claims of a complete relation ("not below" where the
        margin is not negative): the weak orders that meet them are the
        coarsenings of the order of the strong components; with "above" in
        full they exist exactly when no closed chain has a strict step.
Part 2. Three alternatives, margins (x, y, z) = (ab, bc, ca) on a grid: the
        set B where "above" in full has no heights, the set U where the
        maximal lottery is not unique, and how they lie.
Part 3. Three alternatives: two profiles have the same margins exactly when
        they differ by reversal pairs (all profiles of up to 7 voters).
Part 4. The two ways to answer a cycle with a tie: uniform on the level
        (fails for clones) and a drawn voter's favourite (every cycle is a
        tie in the sense of the criterion, also after one more ballot).
Part 5. The maximal lottery of the signs of the margins: unique in odd
        electorates and independent of clones there (random profiles).
"""
import random
from itertools import permutations, product, combinations_with_replacement
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog


def weak_orders(m):
    """all weak orders on range(m) as tuples of levels (0 is the top)"""
    out = set()
    for h in product(range(m), repeat=m):
        lv = sorted(set(h))
        out.add(tuple(lv.index(v) for v in h))
    return sorted(out)


def components(G, m):
    """levels of the strong components of x R y iff G[x][y] >= 0"""
    reach = [[G[x][y] >= 0 or x == y for y in range(m)] for x in range(m)]
    for k in range(m):
        for i in range(m):
            for j in range(m):
                reach[i][j] = reach[i][j] or (reach[i][k] and reach[k][j])
    # height: number of alternatives that x reaches and that do not reach x
    below = [sum(reach[x][y] and not reach[y][x] for y in range(m)) for x in range(m)]
    lv = sorted(set(below), reverse=True)
    return tuple(lv.index(b) for b in below), reach


def part1():
    for m in (3, 4):
        W = weak_orders(m)
        pairs = [(x, y) for x in range(m) for y in range(x + 1, m)]
        n = 0
        for signs in product((-1, 0, 1), repeat=len(pairs)):
            G = [[0] * m for _ in range(m)]
            for (x, y), s in zip(pairs, signs):
                G[x][y], G[y][x] = s, -s
            comp, reach = components(G, m)
            meet = [w for w in W if all(w[x] <= w[y] for x in range(m) for y in range(m) if x != y and G[x][y] >= 0)]
            # coarsenings of comp: levels of comp are not split and their order is kept
            coars = [w for w in W if all((comp[x] != comp[y] or w[x] == w[y]) and (comp[x] >= comp[y] or w[x] <= w[y])
                                         for x in range(m) for y in range(m))]
            assert meet == coars and comp in meet
            # level in comp iff on a common closed chain
            assert all((comp[x] == comp[y]) == (reach[x][y] and reach[y][x]) for x in range(m) for y in range(m))
            # 'above' in full: strict where the margin is positive, level where it is zero
            full = [w for w in W if all((G[x][y] <= 0 or w[x] < w[y]) and (G[x][y] != 0 or w[x] == w[y])
                                        for x in range(m) for y in range(m) if x != y)]
            strict_in_chain = any(G[x][y] > 0 and reach[y][x] for x in range(m) for y in range(m) if x != y)
            assert bool(full) == (not strict_in_chain)
            n += 1
        print(f"part 1: m = {m}, {n} patterns of signs, {len(W)} weak orders: the orders that meet 'not below' are the coarsenings of the order of components; 'above' in full has heights exactly when no closed chain has a strict step")


def ml_unique(x, y, z):
    """is the maximal lottery of margins ab = x, bc = y, ca = z unique"""
    G = np.array([[0, x, -z], [-x, 0, y], [z, -y, 0]], float)
    # p G >= 0, sum p = 1; range of each coordinate
    lo, hi = [], []
    for i in range(3):
        for sgn in (1, -1):
            c = np.zeros(3); c[i] = sgn
            r = linprog(c, A_ub=-G.T, b_ub=np.zeros(3), A_eq=np.ones((1, 3)), b_eq=[1], bounds=[(0, 1)] * 3)
            assert r.status == 0
            (lo if sgn == 1 else hi).append(sgn * r.fun)
    return max(h - l for l, h in zip(lo, hi)) < 1e-9


def part2():
    counts = {}
    rng = range(-3, 4)
    for x, y, z in product(rng, repeat=3):
        inB = (min(x, y, z) >= 0 or max(x, y, z) <= 0) and (x, y, z) != (0, 0, 0)
        inU = not ml_unique(x, y, z)
        zero = 0 in (x, y, z)
        # a Condorcet winner in the strict sense
        cw = (x > 0 and z < 0) or (y > 0 and x < 0) or (z > 0 and y < 0)
        assert inU == (zero and not cw), (x, y, z)
        strict_cycle = (min(x, y, z) > 0 or max(x, y, z) < 0)
        assert (inB and not inU) == strict_cycle
        two_tied_above = (x, y, z) != (0, 0, 0) and ((x == 0 and y > 0 and z < 0) or (y == 0 and z > 0 and x < 0) or (z == 0 and x > 0 and y < 0))
        assert (inU and not inB) == (two_tied_above or (x, y, z) == (0, 0, 0))
        counts[(inB, inU)] = counts.get((inB, inU), 0) + 1
    print("part 2: margins on the grid -3..3:", {("B" if b else "-") + ("U" if u else "-"): c for (b, u), c in sorted(counts.items())})
    print("        U = some margin zero and no alternative beats both others; B without U = the strict cycles; U without B = two tied above the third, and the full tie")


RANK = list(permutations(range(3)))
REV = {r: tuple(reversed(r)) for r in RANK}


def margins(profile):
    out = []
    for a, b in ((0, 1), (1, 2), (2, 0)):
        out.append(sum(c if r.index(a) < r.index(b) else -c for r, c in profile.items()))
    return tuple(out)


def part3():
    half = [r for r in RANK if r < REV[r]]
    n_prof = 0
    seen = {}
    for n in range(0, 8):
        for combo in combinations_with_replacement(range(6), n):
            prof = {r: 0 for r in RANK}
            for i in combo:
                prof[RANK[i]] += 1
            d = tuple(prof[r] - prof[REV[r]] for r in half)
            mg = margins(prof)
            # same margins <=> same differences d (i.e. equal after adding reversal pairs)
            assert seen.setdefault(mg, d) == d
            n_prof += 1
    assert len(set(seen.values())) == len(seen)
    print(f"part 3: {n_prof} profiles of up to 7 voters, {len(seen)} triples of margins: the margins determine the differences between each ranking and its reverse, and conversely")


def part4():
    # uniform on the level at a cycle: a b c, b c a, c a b, then a replaced by a, a'
    # cycle of three: 1/3 each; after cloning the level has four, the clones get 1/2 together
    print("part 4: uniform on the level: the cycle gives 1/3 each; with a replaced by two clones the level has four members and the clones get", F(2, 4), "in place of", F(1, 3))
    # a drawn voter's favourite on the level: every strict cycle of up to 9 voters is a tie, and with margins >= 3 stays a cycle after any ballot
    cyc = 0
    for n in range(3, 10):
        for combo in combinations_with_replacement(range(6), n):
            prof = {r: 0 for r in RANK}
            for i in combo:
                prof[RANK[i]] += 1
            x, y, z = margins(prof)
            if not (min(x, y, z) > 0 or max(x, y, z) < 0):
                continue
            tops = [sum(c for r, c in prof.items() if r[0] == a) for a in range(3)]
            base = [F(t, n) for t in tops]
            moved = False
            for r in RANK:
                t2 = list(tops); t2[r[0]] += 1; t2[REV[r][0]] += 1
                if [F(t, n + 2) for t in t2] != base:
                    moved = True
            assert moved
            if min(abs(x), abs(y), abs(z)) >= 3:
                for r in RANK:
                    p2 = dict(prof); p2[r] += 1
                    x2, y2, z2 = margins(p2)
                    assert min(x2, y2, z2) > 0 or max(x2, y2, z2) < 0
            cyc += 1
    print(f"        a drawn voter's favourite: all {cyc} strict cycles of 3 to 9 voters are moved by some reversal pair; those with margins of 3 or more remain cycles after any one ballot")


def ml_range(G):
    m = len(G); lo, hi = [], []
    for i in range(m):
        for sgn in (1, -1):
            c = np.zeros(m); c[i] = sgn
            r = linprog(c, A_ub=-G.T, b_ub=np.zeros(m), A_eq=np.ones((1, m)), b_eq=[1], bounds=[(0, 1)] * m)
            assert r.status == 0
            (lo if sgn == 1 else hi).append(sgn * r.fun)
    return np.array(lo), np.array(hi)


def sign_margins(prof, m):
    G = np.zeros((m, m))
    for r in prof:
        for i in range(m):
            for j in range(i + 1, m):
                G[r[i]][r[j]] += 1; G[r[j]][r[i]] -= 1
    return np.sign(G)


def part5(trials=3000):
    random.seed(1)
    for _ in range(trials):
        m = random.choice([3, 4]); n = random.choice([3, 5, 7, 9])
        prof = [random.sample(range(m), m) for _ in range(n)]
        k = random.choice([2, 3]); x = random.randrange(m)
        new = []
        for r in prof:
            cl = [x] + list(range(m, m + k - 1)); random.shuffle(cl)
            new.append([d for c in r for d in (cl if c == x else [c])])
        lo, hi = ml_range(sign_margins(prof, m)); lo2, hi2 = ml_range(sign_margins(new, m + k - 1))
        assert max(hi - lo) < 1e-7 and max(hi2 - lo2) < 1e-7
        merged = np.array([lo2[c] if c != x else lo2[x] + lo2[m:].sum() for c in range(m)])
        assert abs(merged - lo).max() < 1e-6
    print(f"part 5: maximal lottery of the signs, {trials} random profiles of 3 to 9 voters (odd) on 3 or 4 alternatives, one replaced by 2 or 3 clones in random order on each ballot: unique before and after, and the clones together get what the original had")


if __name__ == "__main__":
    part1(); part2(); part3(); part4(); part5()
