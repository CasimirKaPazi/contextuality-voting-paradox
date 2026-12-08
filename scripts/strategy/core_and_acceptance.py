"""Unanimity with the random ballot behind it: the core against the acceptable lotteries.

Used in notes/alignment/power-and-rest-lotteries.md, Section 2a.  The setting
and the core are those of lottery_cores.py with threshold k = n: a coalition
of t of the n voters holds the share t/n and blocks a lottery p through a
lottery r if (t/n) u_i(r) > u_i(p) for all its members.  A lottery is
acceptable if every voter likes it at least as much as the random ballot, in
which each voter's favourite has the chance 1/n.

1. The example of four voters and three candidates A, B, C with utilities
   (4/5, 0, 1), (4/5, 1, 0), (4/5, 1, 0), (0, 1/2, 1): the random ballot is
   the only acceptable lottery, and the first three voters block it through A.
2. Random electorates: how often the random ballot is in the core, how often
   it is the only acceptable lottery (in utilities), how often the
   product-maximising lottery is acceptable, and how often no acceptable
   lottery is in the core.  For the last, f(p) is the larger of the largest
   gain a coalition can secure at p and the largest loss of a voter against
   the random ballot; f is minimised over a grid and then by a local search
   with exact linear programs, and the two sets count as disjoint if the
   minimum stays above 0.001.

Needs numpy and scipy.  Run: python3 core_and_acceptance.py [electorates per
cell, default 60]; about three minutes, ten for 200.
"""
import sys
import numpy as np
from scipy.optimize import linprog, minimize
from lottery_cores import e_exact, e_grid, grid, nash, normalise


def ballot(U):
    n, m = U.shape
    return np.bincount(U.argmax(1), minlength=m) / n


def room(U, d):
    """The largest total gain over the random ballot among acceptable lotteries."""
    m = U.shape[1]
    r = linprog(-U.sum(0), A_ub=-U, b_ub=-d, A_eq=[[1] * m], b_eq=[1], bounds=[(0, 1)] * m)
    return -r.fun - d.sum()


def f_exact(U, d, p):
    return max(e_exact(U, len(U), p), (d - U @ p).max())


def least(U, d, G):
    n = len(U)
    f = np.maximum(e_grid(U, n, G), (d[:, None] - U @ G.T).max(0))
    order = np.argsort(f)[:3]
    best = min(f_exact(U, d, G[j]) for j in order)
    if best < 1e-9:
        return 0.0
    for j in order:
        p0 = G[j] + 1e-3

        def h(x):
            p = np.abs(x)
            return f_exact(U, d, p / p.sum())
        simplex = np.vstack([p0] + [p0 + 0.02 * np.eye(len(p0))[i] for i in range(len(p0))])
        res = minimize(h, p0, method='Nelder-Mead',
                       options={'xatol': 1e-6, 'fatol': 1e-8, 'maxfev': 250, 'initial_simplex': simplex})
        best = min(best, res.fun)
    return best


def part1():
    U = np.array([[0.8, 0, 1], [0.8, 1, 0], [0.8, 1, 0], [0, 0.5, 1]])
    rb = ballot(U)
    d = U @ rb
    print('1. four voters: the random ballot is', rb, 'worth', d)
    print('   largest total gain among acceptable lotteries: %.1e' % room(U, d))
    print('   the first three voters with their share 3/4 on A: %s' % (0.75 * U[:3, 0]))
    print('   largest gain a coalition can secure at the random ballot: %.3f' % e_exact(U, 4, rb))


def part2(rng, K):
    print('2. %d random electorates per cell' % K)
    print('   n  m | ballot in core | ballot the only acceptable | product-max. acceptable | '
          'no acceptable lottery in the core')
    for n, m, N in ((3, 3, 40), (4, 3, 40), (5, 3, 40), (6, 3, 40), (4, 4, 16), (5, 4, 16)):
        G = grid(m, N)
        rbc = only = na = disjoint = 0
        for _ in range(K):
            U = normalise(rng.random((n, m)))
            rb = ballot(U)
            d = U @ rb
            in_core = e_exact(U, n, rb) < 1e-7
            rbc += in_core
            only += room(U, d) < 1e-9
            na += (U @ nash(U) - d).min() > -1e-6
            if not in_core and least(U, d, G) > 1e-3:
                disjoint += 1
        print('   %d  %d | %14d | %26d | %23d | %d' % (n, m, rbc, only, na, disjoint))


if __name__ == '__main__':
    part1()
    part2(np.random.default_rng(0), int(sys.argv[1]) if len(sys.argv) > 1 else 60)
