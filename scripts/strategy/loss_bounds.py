"""Bounds on the utility lost by the maximal lottery and by the leader rule
without memory, from rankings alone.

Used in notes/alignment/bounds-on-the-loss.md.  Utilities are between 0 and 1,
and the loss of a lottery p is the utility per voter of the candidate with the
largest total less the expected utility per voter under p.  The defeat share
of p is D(p) = max_b sum_x p_x s(b > x), where s(b > x) is the share of voters
who prefer b to x (s(b > b) = 0).

1. Lemma 1: on random profiles and random lotteries, the loss is at most D(p),
   and utilities that are steps at the maximising b give a loss close to it.
2. Proposition 2: on random profiles (strict, and with ties), the maximal
   lottery has D at most one half (exactly: at most (1 - p_b)/2 at the
   maximising b), and the family of Proposition 2 approaches one half.
3. Proposition 3: the family with k factions and a Condorcet winner S ranked
   third by everyone.  Under the leader rule answering only the latest poll,
   S has fewer approvals than x_{j+1} at every poll led by x_j, so it never
   leads after such a poll; the play's loss and that of the maximal lottery.
4. The same family under the other variants of leader_ablation.py, with S
   ranked at depth r + 1: whether S leads, and the loss.

Needs numpy and scipy.  About two minutes.
"""
import itertools
import numpy as np
from leader_history import maximal_lottery
from leader_ablation import tables, play, VARIANTS


def margins(U):
    """M[x, y]: voters who prefer x to y less voters who prefer y to x."""
    return np.array([[(U[:, x] > U[:, y]).sum() - (U[:, y] > U[:, x]).sum()
                      for y in range(U.shape[1])] for x in range(U.shape[1])], dtype=float)


def shares(U):
    """s[b, x]: share of voters who strictly prefer b to x."""
    n, m = U.shape
    return np.array([[(U[:, b] > U[:, x]).mean() for x in range(m)] for b in range(m)])


def loss(U, p):
    return U.mean(axis=0).max() - U.mean(axis=0) @ p


def defeat(U, p):
    s = shares(U)
    v = s @ p
    return v.max(), int(v.argmax())


def part1(rng):
    worst = -1.0
    tight = 1.0
    for _ in range(3000):
        n, m = rng.integers(3, 12), rng.integers(2, 6)
        U = rng.random((n, m))
        p = rng.dirichlet(np.ones(m))
        D, b = defeat(U, p)
        worst = max(worst, loss(U, p) - D)
        # steps at b: 1 for candidates at least as good as b, 0 below, strictness kept by tiny slopes
        V = np.where(U >= U[:, [b]], 1 - 1e-6 * (U.max(axis=1, keepdims=True) - U), 1e-6 * U)
        tight = min(tight, D - loss(V, p))
    print('1. Lemma 1: 3000 random profiles and lotteries; largest loss - D: %.2e (never positive: %s)'
          % (worst, worst <= 1e-12))
    print('   step utilities at the maximising b: loss within %.2e of D' % tight)


def part2(rng):
    worst = 0.0
    worst_b = -1.0
    for ties in (False, True):
        for _ in range(1500):
            n, m = rng.integers(3, 30), rng.integers(2, 7)
            U = rng.random((n, m))
            if ties:
                U = np.round(U * 3) / 3
            p = maximal_lottery(margins(U))
            s = shares(U)
            v = s @ p
            worst = max(worst, v.max())
            worst_b = max(worst_b, max(v[b] - (1 - p[b]) / 2 for b in range(m)))
    print('2. Proposition 2: 3000 random profiles (half with ties), maximal lottery:')
    print('   largest D: %.4f; largest D_b - (1 - p_b)/2: %.2e' % (worst, worst_b))
    for k in (2, 10, 100):
        n = 2 * k + 1
        eps = 1e-3
        U = np.zeros((n, 2))
        U[:k + 1] = (1, 1 - eps)        # a majority prefers c slightly
        U[k + 1:] = (0, 1)              # a minority values b fully
        p = maximal_lottery(margins(U))
        print('   n = %3d: the maximal lottery is c with probability %.3f, loss %.4f'
              % (n, p[0], loss(U, p)))


def family(k, r, delta=1e-3):
    """k voters (factions); candidates x_0..x_{k-1} and S = k.  Voter i ranks
    x_i, x_{i-1}, ..., x_{i-r+1}, then S, then the rest descending."""
    U = np.zeros((k, k + 1))
    for i in range(k):
        for d in range(k):
            x = (i - d) % k
            U[i, x] = 1 - d * delta if d < r else (k - d) * delta / k
        U[i, k] = 1 - r * delta
    return U


def latest_check(k, r=2):
    """At every poll (x_j, R): approvals of S and of x_{j+1} under the leader rule."""
    U = family(k, r)
    ok = True
    for j in range(k):
        for R in range(k + 1):
            if R == j:
                continue
            app = lambda y: (U[:, y] > U[:, j]).sum()
            ok &= app(k) < app((j + 1) % k)
    return ok


def part3():
    print('3. Proposition 3 (latest poll, S ranked third, k factions):')
    for k in (5, 7, 10, 20, 40):
        U = family(k, 2)
        M = margins(U)
        cw = all(M[k, x] > 0 for x in range(k))
        best = int(U.mean(axis=0).argmax())
        S = tables(U)['rule']
        q = play(S, memory='latest', rounds=400)
        p = maximal_lottery(M)
        print('   k = %2d: S Condorcet winner %s, largest total %s, S below x_{j+1} at every poll %s;'
              % (k, cw, best == k, latest_check(k)))
        print('          S leads %.3f; loss %.4f (1 - 2/k = %.4f); maximal lottery loss %.4f'
              % (q[k], loss(U, q), 1 - 2 / k, loss(U, p)))


def part4():
    print('4. The family under every variant: frequency of S over the second half, loss')
    for k, r in ((7, 2), (15, 4), (31, 7), (31, 14)):
        U = family(k, r)
        M = margins(U)
        cw = all(M[k, x] > 0 for x in range(k))
        T = tables(U)
        rng = np.random.default_rng(1)
        row = []
        for name, tab, kw in VARIANTS:
            if name == 'sampled':
                continue
            q = play(T[tab], rng=rng, rounds=2000, **kw)
            row.append('%s %.2f/%.2f' % (name, q[k], loss(U, q)))
        print('   k = %d, r = %d (S Condorcet winner %s):' % (k, r, cw))
        print('     ' + ', '.join(row[:5]))
        print('     ' + ', '.join(row[5:]))


if __name__ == '__main__':
    rng = np.random.default_rng(0)
    part1(rng)
    part2(rng)
    part3()
    part4()
