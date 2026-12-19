"""Members named by the lottery (Loops of Relations, Section 5b).

Part 1. The channels "challenger w comes and a drawn voter decides" (K_w)
        and "... and the majority decides" (Kmaj_w), on random profiles of
        three and four candidates.  Lotteries left in place by every
        member: for K the sure candidate who is first on every ballot and
        nothing else; for Kmaj exactly the lotteries on the candidates
        that nobody beats.  Left in place by the member it names itself:
        the maximal lotteries of the candidates in its support (of the
        margins for K, of their signs for Kmaj).
Part 2. A naming without a lottery at rest, for the cycle abc, bca, cab:
        name a unless the lottery is a for sure, then name b.  Checked on
        a grid of lotteries; the naming jumps at a.
Part 3. Right, floor and rest are three things: a game of two sides in
        which the lottery at rest does not secure the floor.
"""
import random
from itertools import permutations, product
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog


def shares(prof, m):
    n = len(prof)
    s = [[F(0)] * m for _ in range(m)]
    for r in prof:
        for i in range(m):
            for j in range(i + 1, m):
                s[r[i]][r[j]] += F(1, n)
    return s          # s[y][x]: share preferring y to x


def K(s, m, w, majority):
    """row x: where the holder x goes when w comes"""
    ch = [[F(0)] * m for _ in range(m)]
    for x in range(m):
        if x == w:
            ch[x][x] = F(1)
            continue
        if majority:
            win = F(1) if s[w][x] > s[x][w] else F(0)
        else:
            win = s[w][x]
        ch[x][w] += win
        ch[x][x] += 1 - win
    return ch


def push(mu, ch, m):
    return [sum(mu[x] * ch[x][y] for x in range(m)) for y in range(m)]


def common_support(chs, m):
    """largest weight a lottery left in place by all channels can give each value"""
    A, b = [], []
    for ch in chs:
        for y in range(m):
            A.append([float(ch[x][y]) - (1.0 if x == y else 0.0) for x in range(m)])
            b.append(0.0)
    A.append([1.0] * m); b.append(1.0)
    out = []
    for y in range(m):
        c = np.zeros(m); c[y] = -1
        r = linprog(c, A_eq=np.array(A), b_eq=np.array(b), bounds=[(0, 1)] * m)
        out.append(-r.fun if r.status == 0 else None)
    return out


def part1(trials=400):
    rng = random.Random(3)
    seen = {"first on every ballot": 0, "someone unbeaten": 0}
    for _ in range(trials):
        m = rng.choice([3, 4]); n = rng.choice([1, 2, 3, 4, 5, 6])
        base = list(range(m))
        prof = [rng.sample(base, m) for _ in range(n)]
        if rng.random() < 0.3:                       # make a common favourite likely
            prof = [[0] + [c for c in r if c != 0] for r in prof]
        s = shares(prof, m)
        M = [[s[y][x] - s[x][y] for x in range(m)] for y in range(m)]
        # every member, a drawn voter deciding
        top = [x for x in range(m) if all(r[0] == x for r in prof)]
        sup = common_support([K(s, m, w, False) for w in range(m)], m)
        if top:
            seen["first on every ballot"] += 1
            assert all(abs(sup[x] - (1.0 if x == top[0] else 0.0)) < 1e-7 for x in range(m))
        else:
            assert all(v is None for v in sup)
        # every member, the majority deciding
        unbeaten = [x for x in range(m) if all(M[y][x] <= 0 for y in range(m))]
        sup = common_support([K(s, m, w, True) for w in range(m)], m)
        if unbeaten:
            seen["someone unbeaten"] += 1
            assert all(abs(sup[x] - (1.0 if x in unbeaten else 0.0)) < 1e-7 for x in range(m))
            mu = [F(1, len(unbeaten)) if x in unbeaten else F(0) for x in range(m)]
            assert all(push(mu, K(s, m, w, True), m) == mu for w in range(m))
        else:
            assert all(v is None for v in sup)
        # the member the lottery names: random lotteries and the test p_y (Mp)_y = 0
        for _ in range(20):
            k = rng.randint(1, m)
            S = rng.sample(base, k)
            wts = [F(rng.randint(1, 4)) if x in S else F(0) for x in range(m)]
            p = [w / sum(wts) for w in wts]
            for majority in (False, True):
                ch = [[sum(p[w] * K(s, m, w, majority)[x][y] for w in range(m)) for y in range(m)] for x in range(m)]
                Mx = M if not majority else [[(v > 0) - (v < 0) for v in row] for row in M]
                rest = push(p, ch, m) == p
                assert rest == all(p[y] * sum(Mx[y][x] * p[x] for x in range(m)) == 0 for y in range(m))
    print(f"part 1: {trials} profiles ({seen['first on every ballot']} with a candidate first on every ballot, "
          f"{seen['someone unbeaten']} with an unbeaten candidate): as stated")


def part2(grid=24):
    prof = [(0, 1, 2), (1, 2, 0), (2, 0, 1)]
    s = shares(prof, 3)
    Ks = [K(s, 3, w, False) for w in range(3)]
    n = 0
    for i, j in product(range(grid + 1), repeat=2):
        if i + j > grid:
            continue
        mu = [F(i, grid), F(j, grid), F(grid - i - j, grid)]
        w = 1 if mu == [1, 0, 0] else 0
        assert push(mu, Ks[w], 3) != mu
        n += 1
    print(f"part 2: the naming 'a, unless the lottery is a for sure, then b' leaves none of {n} lotteries of the grid in place")


def part3():
    # rows T, B; columns L, R; payoffs (row, column)
    u = np.array([[1.0, 0.0], [0.0, 1.0]]); v = np.array([[0.0, 1.0], [3.0, 0.0]])
    # lottery at rest: each side makes the other indifferent
    p = 3 / 4                     # weight on T: v(L) = 3 (1 - p), v(R) = p
    q = 1 / 2                     # weight on L
    assert abs(3 * (1 - p) - p) < 1e-12 and abs(q - (1 - q)) < 1e-12
    rest_secures = min(p * u[0, 0] + (1 - p) * u[1, 0], p * u[0, 1] + (1 - p) * u[1, 1])
    floor = max(min(t * u[0, 0] + (1 - t) * u[1, 0], t * u[0, 1] + (1 - t) * u[1, 1]) for t in np.linspace(0, 1, 1001))
    mean_at_rest = p * q * u[0, 0] + (1 - p) * (1 - q) * u[1, 1]
    print(f"part 3: at rest the row side plays T with 3/4 and has mean {mean_at_rest}; that lottery secures {rest_secures}; "
          f"the floor is {floor}, secured by 1/2, which is not at rest; no row is right against both columns")


if __name__ == "__main__":
    part1(); part2(); part3()
