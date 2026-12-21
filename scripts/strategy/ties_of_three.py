"""Ties of three or more in approval voting: the cut for a candidate behind several others.

Used in notes/strategy/strategic-information/ties-of-three.md. Laslier's model: every mark is lost with probability eps,
independently. A voter who approves one of the two first asks whether to approve a third as well.

1. The exact cut for the third candidate (exact integers, every tie counted): the weight of the
   leader in the weighted mean of the two first that she compares the third with, against the limit
   formula, for several shares and eps = 1/20, 1/100, 1/1000. The cut for a fourth candidate, for a voter who
   approves the leader only, against the mean of the three ahead.
2. The rule of the mean ("approve whoever is better than the mean of those ahead") on a family with
   three and more candidates: the poll rests, and the loss approaches 1 - 1/(2(m - 1)).
3. The exact replies to the poll of that family with three candidates, 1000 voters.
4. A cycle of three camps with middle value v: which ordered polls rest under the rule of the mean,
   for random shares and v below and above one half, and the exact replies for one of them.
5. An electorate with a Condorcet winner and no resting poll under the rule of the mean, and its
   exact replies with and without memory.
6. The second need not fall (rho_2 > 1 at the level): the exact weight of the leader goes to 1 as the
   electorate grows, and at the boundary rho_2 = 1 it goes there slowly.

Needs numpy and scipy. Takes about a minute.
"""
import itertools
import sys
from fractions import Fraction
from math import log

import numpy as np
from scipy.optimize import brentq

sys.path.insert(0, "../information")
import ballot_mistakes as bm


def set_rate(d):
    bm.DEN, bm.KEPT, bm.LOST = d, d - 1, 1


def cut(c, approved, x, high):
    """Utility at which approving x pays, if `high` is worth 1 and the others ahead 0."""
    base = [bm.pmf_lost(n) for n in c]
    W = []
    for z in (0, 1):
        marks = [int(i in approved) for i in range(len(c))]
        marks[x] = z
        W.append(bm.win_numerators([bm.with_own(p, b) for p, b in zip(base, marks)]))
    return float(Fraction(W[0][high] - W[1][high], W[1][x] - W[0][x]))


def rates(shares, eps):
    """rho_y = P(y one below the level) / P(y on it), at the level where all three meet."""
    r = lambda T, t: t * eps / ((T - t) * (1 - eps))
    t = brentq(lambda t: sum(log(r(T, t)) for T in shares), 1e-9, shares[2] - 1e-12)
    return r(shares[0], t), r(shares[1], t)


def leader_weight(r1, r2):
    p = r1 * r2
    w1 = 1 / 6 + p / 3 + r2 * (1 + p) / (2 * (1 - r2))
    w2 = 1 / 6 + p / 3 + r1 * (1 + p) / (2 * (1 - r1))
    return w1 / (w1 + w2)


def part1():
    for d in (20, 100, 1000):
        set_rate(d)
        for sh in ((.55, .45, .35), (.6, .55, .2), (.5, .3, .1), (.55, .45, .43)):
            r = rates(sh, 1 / d)
            ex = []
            for n in (100, 400, 1000):
                c = [round(s * n) for s in sh]
                ex.append((round(cut(c, {0}, 2, 0), 3), round(1 - cut(c, {1}, 2, 1), 3)))
            print(f"1. eps 1/{d}, shares {sh}: weight of the leader, voters of the leader and of the second,"
                  f" 100, 400, 1000 voters {ex}; formula {leader_weight(*r):.3f}, rho {r[0]:.3f} {r[1]:.3f}", flush=True)
        c = [220, 180, 140, 80]
        print(f"1. eps 1/{d}, fourth candidate, tallies {c}: weights of the three ahead",
              [round(cut(c, {0}, 3, h), 3) for h in range(3)], flush=True)


def mean_rule(U, order):
    """Replies to a poll by the rule of the mean."""
    B = np.zeros(U.shape, int)
    B[:, order[0]] = U[:, order[0]] > U[:, order[1]]
    for k in range(1, len(order)):
        B[:, order[k]] = U[:, order[k]] > U[:, order[:k]].mean(1) + 1e-12
    return B


def rests(U, w):
    out = []
    for order in itertools.permutations(range(U.shape[1])):
        T = w @ mean_rule(U, list(order))
        if all(T[order[i]] > T[order[i + 1]] + 1e-12 for i in range(len(order) - 1)):
            out.append((order, T))
    return out


def family(m, d=.002, h=.01):
    """Places 0 (a), 1 (r), 2.. m-2, and b = m-1; camps X (for b), Y (for a), Z (for r)."""
    X, Z, Y = np.zeros(m), np.ones(m), np.zeros(m)
    X[0], X[-1] = h, 1
    Y[0] = 1
    Z[0] = 0
    Z[-1] = (m - 2) / (m - 1) - h
    rows, w = [X, Y], [.5 - m * d, (m + 1) * d]
    # the camp Z in slices: the candidate in place k is dropped by k - 1 slices of weight d
    left = .5 - d
    for k in range(m - 2, 1, -1):
        R = Z.copy()
        R[k:] = 0
        rows.append(R)
        w.append(d)
        left -= d
    rows.append(Z)
    w.append(left)
    return np.array(rows), np.array(w)


def part2():
    for m in range(3, 8):
        U, w = family(m)
        T = w @ mean_rule(U, list(range(m)))
        assert abs(w.sum() - 1) < 1e-12 and (np.diff(T) < 0).all(), (w.sum(), T)
        u = w @ U
        print(f"2. {m} candidates: tallies {T.round(3)} at rest; loss {u.max() - u[0]:.3f}, limit"
              f" {1 - 1 / (2 * (m - 1)):.3f}; b preferred to the leader by {w @ (U[:, -1] > U[:, 0]):.3f}")


def exact(U, size, c):
    total = np.zeros(U.shape[1])
    V = np.rint(U * 10**6).astype(int)
    for row, s in zip(V, size):
        u = [int(x) for x in row]
        B = [b for b in itertools.product((0, 1), repeat=len(u))
             if all(b[i] == 1 for i in range(len(u)) if u[i] == max(u))
             and all(b[i] == 0 for i in range(len(u)) if u[i] == min(u))]
        total += s * np.array(min(bm.best_replies([int(x) for x in c], u, B), key=sum))
    return total


def part3():
    for d, x, z in ((20, .40, .30), (100, .44, .30), (1000, .46, .40)):
        set_rate(d)
        n = 1000
        U = np.array([[.05, 0, 1], [1, 0, .45], [0, 1, z]])
        size = np.array([round(x * n), n - round(x * n) - 480, 480])
        T = np.array([size[0] + size[1], 480, size[0]])
        u = size @ U / n
        M = [size @ np.sign(U[:, 2] - U[:, y]) for y in (0, 1)]
        print(f"3. eps 1/{d}: poll {T}, exact replies {exact(U, size, T)}; loss {u.max() - u[0]:.3f};"
              f" margins of b over a and r {M}", flush=True)


def part4(rng):
    U = lambda v: np.array([[1, v, 0], [0, 1, v], [v, 0, 1]], float)
    for v in (.3, .7):
        count = {}
        for _ in range(2000):
            w = rng.dirichlet([1] * 3)
            if w.max() < .5:
                k = len(rests(U(v), w))
                count[k] = count.get(k, 0) + 1
        print(f"4. cycles of three camps, middle value {v}: number of resting polls {count}")
    set_rate(20)
    for v in (.3, .7):
        size = np.array([176, 136, 88])
        c = np.array([264, 136, 88])
        seen = [tuple(c)]
        for _ in range(8):
            c = exact(U(v), size, [int(x) for x in c])
            seen.append(tuple(int(x) for x in c))
        print(f"4. camps {size}, middle value {v}, exact replies to the latest poll: {seen[:7]}", flush=True)


def part5():
    U = np.array([[1, .9, 0], [1, 0, .9], [0, 1, .6], [0, .6, 1]])
    w = np.array([.3, .3, .2, .2])
    print("5. Condorcet winner c (first) by", [round(float(w @ (U[:, 0] > U[:, y])), 2) for y in (1, 2)],
          "; resting polls under the rule of the mean:", rests(U, w))
    set_rate(20)
    size = np.array([121, 119, 81, 79])
    for memory in (False, True):
        c = np.array([240, 160, 120])
        total, seen = c.astype(float), [tuple(int(x) for x in c)]
        for t in range(60):
            r = exact(U, size, [int(round(x)) for x in c])
            total += r
            c = total / (t + 2) if memory else r
            seen.append(tuple(int(round(x)) for x in c))
        lead = [int(np.argmax(s)) for s in seen[20:]]
        print(f"5. exact replies, memory {memory}: polls {seen[:5]} ... {seen[-2:]}; leaders of the last 41"
              f" polls (c, z, r) {[lead.count(i) for i in range(3)]}", flush=True)


def part6():
    d = 20
    eps = 1 / d
    set_rate(d)
    r = lambda T, t: t * eps / ((T - t) * (1 - eps))
    T1, T3 = .55, .43
    t13 = brentq(lambda t: log(r(T1, t)) + log(r(T3, t)), 1e-9, T3 - 1e-12)
    for sh in ((.55, .44, .43), (.6, .445, .44), (T1, t13 / (1 - eps), T3)):
        print(f"6. eps 1/{d}, shares {tuple(round(x, 4) for x in sh)}, rho_2 at the level {rates(sh, eps)[1]:.3f}:"
              " weight of the leader, voters of the leader and of the second", flush=True)
        for n in (500, 1000, 2000, 4000, 8000):
            c = [round(s * n) for s in sh]
            print(f"   {n} voters: {cut(c, {0}, 2, 0):.4f} {1 - cut(c, {1}, 2, 1):.4f}", flush=True)


if __name__ == '__main__':
    part1()
    part2()
    part3()
    part4(np.random.default_rng(1))
    part5()
    part6()
