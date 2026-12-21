"""The leader rule with remembered polls, any number of candidates in one component (Proposition 8 of
notes/alignment/leader-rule-fictitious-play.md).

In whole numbers, on random margins (zero margins allowed) with four to seven candidates, random starting scores
near and far, and three rules for ties, the steps of the proof at every round:
  (a) handicap - deficit - start = margins against the past leaders;
  (b) what a handicap rises beyond half the rises of r in the rounds led by others is between 0 and 4 mu for
      every round led, plus 2 mu;
  (c) the rise of r in the rounds that x leads is at most 6 mu for every round led by another, plus 5 mu;
and the largest rise of a handicap per round in windows of growing length, which should fall, over the plays.
Run: python3 leader_converges.py   (under a minute; four processes)
"""
import random
from multiprocessing import Pool


def play(job):
    seed, rounds = job; g = random.Random(seed); n = g.randint(4, 7); M = g.choice((1, 3, 9)); m = [[0] * n for _ in range(n)]
    for x in range(n):
        for y in range(x):
            v = g.randint(-M, M) if seed % 3 == 0 else g.choice((-1, 1)) * (2 * g.randint(0, M) + 1)
            m[x][y], m[y][x] = v, -v
    mu = max(abs(v) for row in m for v in row) or 1; far = g.choice((0, 10, 3000)); tie = seed % 3
    Z = [2 * g.randint(-far, far) for _ in range(n)]; Z0 = Z[:]; prev = -1

    def top():
        key = [(Z[x], [-x, x == prev, g.random()][tie]) for x in range(n)]
        o = sorted(range(n), key=lambda x: key[x], reverse=True); return o[0], o[1]

    L, R = top(); r = Z[L] + Z[R]
    # everything doubled: h2 = twice the handicap
    h2 = [r + (2 * Z[x] - r if x == L else 0) for x in range(n)]; start = h2[:]
    led, own, U = [0] * n, [0] * n, [0] * n; r0 = r; out = []
    for t in range(1, rounds + 1):
        for x in range(n):
            U[x] += m[x][L]; Z[x] += m[x][L]
        Z[L] += m[L][R]; prev = L; led[L] += 1
        L1, R1 = top(); r1 = Z[L1] + Z[R1]; assert r <= r1 <= r + 2 * mu
        own[L] += r1 - r
        for x in range(n):
            if x != L: h2[x] += r1 - r
        if L1 != L:
            h2[L1] += 2 * Z[L1] - r1; h2[L] += r1 - 2 * Z[L]
        L, R, r = L1, R1, r1
        for x in range(n):
            d2 = 0 if x == L else r - 2 * Z[x]
            assert d2 >= 0 and h2[x] - d2 - 2 * Z0[x] == 2 * U[x]
            loss2 = h2[x] - start[x] - (r - r0 - own[x])
            assert 0 <= loss2 <= 2 * (4 * mu * led[x] + 2 * mu)
            assert own[x] <= 6 * mu * (t - led[x]) + 5 * mu
        if t in (100, 1000, 10000, 30000): out.append(max(h2[x] - start[x] for x in range(n)) / 2 / t / mu)
    return n, out


if __name__ == "__main__":
    with Pool(4) as p: res = p.map(play, [(s, 30000) for s in range(72)], chunksize=2)
    print(f"{len(res)} plays of 30000 rounds, 4 to 7 candidates: (a), (b), (c) hold at every round")
    for i, t in enumerate((100, 1000, 10000, 30000)):
        v = sorted(o[i] for _, o in res); print(f"after {t:6d} rounds, largest handicap risen per round, in units of mu: worst {v[-1]:.4f}, median {v[len(v) // 2]:.4f}")
