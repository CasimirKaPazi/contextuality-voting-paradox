"""Lotteries that no coalition can block, from majority to unanimity with a proportional fallback.

Used in notes/alignment/power-and-rest-lotteries.md.  Outcomes are lotteries
over m candidates; n voters have utilities with worst candidate 0 and best 1.
The rule with threshold k: if k voters agree on a lottery it is the outcome,
otherwise a voter is drawn and decides (random ballot).  What a coalition T
of t voters can secure whatever the others do:
  t >= k           any lottery;
  n - k < t < k    the share t/n of the probability, for a lottery r of its
                   choice (the others cannot assemble k voters), which in the
                   worst case is worth (t/n) u_i(r) to its member i;
  t <= n - k       nothing.
A lottery p is blocked by T if T can secure something that every member
strictly prefers to p.  The core is the set of lotteries not blocked.  The
value e(p) is the largest gain that some coalition can secure for all its
members at p; p is in the core exactly when e(p) = 0.

1. k = n (unanimity or the random ballot): the lottery that maximises the
   product of the utilities is in the core (Proposition 1), checked by exact
   linear programs on random electorates.
2. For every k from a bare majority to n: on random electorates, how often
   the core is empty.  e is minimised over a grid of lotteries (with a grid
   for the coalition's lottery), then from the best grid point by a local
   search with exact linear programs.  Empty: the minimum stays above 0.001.
   Also whether the random ballot's lottery and the product-maximising
   lottery are in the core, and the cyclic electorates of three groups.
3. Two candidates: the core for each threshold, by a direct check of every
   kind of coalition (Proposition 2).

Needs numpy and scipy.  Run: python3 lottery_cores.py [electorates per cell,
default 60]; about twelve minutes.
"""
import itertools
import sys
import numpy as np
from scipy.optimize import linprog, minimize


def grid(m, N):
    pts = [c for c in itertools.product(range(N + 1), repeat=m - 1) if sum(c) <= N]
    return np.array([list(c) + [N - sum(c)] for c in pts], float) / N


def coalitions(n, k):
    for t in range(1, n + 1):
        if t >= k:
            c = 1.0
        elif t > n - k:
            c = t / n
        else:
            continue
        for T in itertools.combinations(range(n), t):
            yield list(T), c


def e_grid(U, k, G):
    UG = U @ G.T
    e = np.zeros(len(G))
    for T, c in coalitions(len(U), k):
        A = c * UG[T]
        B = UG[T]
        for s in range(0, len(G), 256):
            g = (A[:, :, None] - B[:, None, s:s + 256]).min(0).max(0)
            e[s:s + 256] = np.maximum(e[s:s + 256], g)
    return e


def e_exact(U, k, p):
    n, m = U.shape
    best = 0.0
    for T, c in coalitions(n, k):
        t = len(T)
        res = linprog(np.r_[np.zeros(m), -1], A_ub=np.hstack([-c * U[T], np.ones((t, 1))]),
                      b_ub=-(U[T] @ p), A_eq=[[1] * m + [0]], b_eq=[1],
                      bounds=[(0, 1)] * m + [(None, None)])
        best = max(best, -res.fun)
    return best


def refine(U, k, p0):
    def f(x):
        p = np.abs(x)
        return e_exact(U, k, p / p.sum())
    res = minimize(f, p0 + 1e-3, method='Nelder-Mead',
                   options={'xatol': 1e-5, 'fatol': 1e-7, 'maxfev': 150, 'initial_simplex':
                            np.vstack([p0 + 1e-3] + [p0 + 1e-3 + 0.02 * np.eye(len(p0))[i] for i in range(len(p0))])})
    return res.fun


def nash(U, iters=5000):
    n, m = U.shape
    p = np.ones(m) / m
    for _ in range(iters):
        p = p * (U / (U @ p)[:, None]).sum(0) / n
        p /= p.sum()
    return p


def normalise(U):
    return (U - U.min(1, keepdims=True)) / (U.max(1, keepdims=True) - U.min(1, keepdims=True))


def part1(rng):
    worst = 0.0
    for n, m in ((5, 3), (7, 3), (6, 4), (9, 5)):
        for _ in range(40):
            U = normalise(rng.random((n, m)))
            worst = max(worst, e_exact(U, n, nash(U)))
    print('1. k = n: largest gain any coalition can secure at the product-maximising lottery,')
    print('   160 electorates: %.1e' % worst)


def part2(rng, K):
    print('2. cores for each threshold k, %d random electorates per cell' % K)
    print('   n  m  k | empty  unclear | random ballot in core | product-maximising lottery in core')
    for n, m, N in ((5, 3, 40), (6, 3, 40), (7, 3, 30), (5, 4, 16)):
        G = grid(m, N)
        cases = [normalise(rng.random((n, m))) for _ in range(K)]
        for k in range(n // 2 + 1, n + 1):
            empty = unclear = rb = na = 0
            for U in cases:
                e = e_grid(U, k, G)
                if e.min() > 1e-9:
                    v = refine(U, k, G[e.argmin()])
                    if v > 1e-3:
                        empty += 1
                    elif v > 1e-6:
                        unclear += 1
                top = np.bincount(U.argmax(1), minlength=m) / n
                rb += e_exact(U, k, top) < 1e-7
                na += e_exact(U, k, nash(U)) < 1e-6
            print('   %d  %d  %d | %5d %8d | %21d | %d' % (n, m, k, empty, unclear, rb, na))
    print('   cyclic electorates (three groups ranking abc, bca, cab, the middle candidate worth v)')
    G = grid(3, 60)
    for sizes in ((1, 1, 1), (2, 2, 1), (2, 2, 2), (3, 2, 2)):
        n = sum(sizes)
        for v in (0.3, 0.7):
            row = []
            for k in range(n // 2 + 1, n + 1):
                U = np.array([np.roll([1, v, 0], g) for g, s in enumerate(sizes) for _ in range(s)], float)
                e = e_grid(U, k, G)
                val = refine(U, k, G[e.argmin()]) if e.min() > 1e-9 else 0.0
                row.append('k=%d %s' % (k, 'empty' if val > 1e-3 else 'not empty'))
            print('      groups %s, v=%.1f: %s' % (sizes, v, '; '.join(row)))


def part3():
    print('3. two candidates, 10 voters, a of them for candidate A: lotteries in the core (chance of A)')
    n = 10
    P = np.linspace(0, 1, 1001)
    for k in (6, 7, 8, 10):
        row = []
        for a in (5, 6, 7, 8, 9):
            ok = []
            for x in P:
                blocked = False
                for i in range(0, a + 1):
                    for j in range(0, n - a + 1):
                        t = i + j
                        if t == 0 or (t < k and t <= n - k):
                            continue
                        c = 1.0 if t >= k else t / n
                        # the coalition's lottery gives A the chance y: members for A need
                        # c y > x, members for B need c (1 - y) > 1 - x
                        lo = x / c if i else -1.0
                        hi = 1 - (1 - x) / c if j else 2.0
                        if lo < 1 - 1e-9 and hi > 1e-9 and lo < hi - 1e-9:
                            blocked = True
                if not blocked:
                    ok.append(x)
            row.append('a=%d: %.2f to %.2f' % (a, min(ok), max(ok)) if ok else 'a=%d: empty' % a)
        print('   k=%-2d %s' % (k, '; '.join(row)))


if __name__ == '__main__':
    rng = np.random.default_rng(0)
    part1(rng)
    part3()
    part2(rng, int(sys.argv[1]) if len(sys.argv) > 1 else 60)
