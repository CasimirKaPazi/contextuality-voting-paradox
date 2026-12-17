"""What a leader can lose under plurality and instant runoff.

Used in notes/strategy/strategic-information/loss-by-method.md.

1. Plurality, given tie weights: the largest loss of a leader a with tally t against a last candidate
   b, by linear programs with three and four candidates and utilities on a grid, against 1 - t rho,
   with rho = (A_b + P_ab) / (A_a + P_ab) and A_x the sum of the ties of x.
2. Instant runoff with three candidates, given weights of the ties for elimination and in the finals:
   the largest loss of the winner L against the eliminated b, if b is expected to win its finals,
   against the bound max(1/4 + psi/2, 1/3 + psi/3); and the same without that expectation.
3. Everybody's favourite b left out. Beliefs from a Dirichlet distribution (as in irv_smooth.py): the
   value h of the second choice above which a voter (h, 0, 1) gives L the first place and not b.
4. Play in the smooth model (run of smooth_methods.py): the electorate of everybody's favourite, one in
   which the sincere instant runoff loses much, and random electorates; loss of the winner at resting
   polls under plurality, approval and instant runoff, and of the maximal lottery.

Argument: the part. Parts 1 to 3 take a few minutes, part 4 about ten. Needs numpy and scipy; set
OMP_NUM_THREADS=1 for parts 1 and 2.
"""
import itertools
import sys

import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, "../strategy")

L, R, B = 0, 1, 2
RANK = list(itertools.permutations(range(3)))


def lp(c, A, b, Aeq, beq):
    r = linprog(c, A_ub=np.array(A), b_ub=b, A_eq=np.array(Aeq), b_eq=beq, method="highs-ds")
    return -r.fun if r.status == 0 else None


def part1(rng):
    for m, grid in ((3, np.linspace(0, 1, 41)), (4, np.linspace(0, 1, 11))):
        U = np.array(list(itertools.product(grid, repeat=m)))
        worst, near = -1, 1
        for _ in range(40):
            q = np.sort(10 ** rng.uniform(-2, 0, m))[::-1]          # 0 = leader, last = b
            P = np.outer(q, q)
            np.fill_diagonal(P, 0)
            S = P.sum(1)
            gain = U * S - U @ P
            best = gain >= gain.max(1, keepdims=True) - 1e-12
            I, K = np.nonzero(best)
            t = rng.uniform(1 / m, .6)
            rho = (S[-1] + P[0, -1]) / (S[0] + P[0, -1])
            A = [(K == m - 1).astype(float) - (K == y) for y in range(m - 1)]
            v = lp(-(U[I, -1] - U[I, 0]), A, np.zeros(m - 1), [np.ones(len(I)), (K == 0).astype(float)], [1, t])
            if v is None:
                continue
            worst, near = max(worst, v - (1 - t * rho)), min(near, 1 - t * rho - v)
        print(f"1. plurality, {m} candidates: largest excess over the bound {worst:.4f}, smallest gap {near:.4f}")


def irv_lp(U, e, f, w):
    """Largest loss of L against b; e, f, w: dicts on pairs (tie for elimination, final, its winner)."""
    key = lambda x, y: (min(x, y), max(x, y))
    V = np.zeros((len(U), 6))
    for k, r in enumerate(RANK):
        x = r[0]
        for y in range(3):
            if y != x:
                z = 3 - x - y
                V[:, k] += e[key(x, y)] * (U[:, w[key(x, z)]] - U[:, w[key(y, z)]])
        for i, j in ((0, 1), (0, 2), (1, 2)):
            V[:, k] += f[key(r[i], r[j])] * (U[:, r[i]] - U[:, r[j]])
    I, K = np.nonzero(V >= V.max(1, keepdims=True) - 1e-10)
    first = np.array([[r[0] == c for c in range(3)] for r in RANK], float)[K]
    above = lambda x, y: np.array([1. if r.index(x) < r.index(y) else -1. for r in RANK])[K]
    A = [first[:, B] - first[:, L], first[:, B] - first[:, R], -above(L, R)]
    for x in (L, R):
        A.append(-above(x, B) if w[(x, B)] == x else above(x, B))
    return lp(-(U[I, B] - U[I, L]), A, np.zeros(5), [np.ones(len(I))], [1])


def part2(rng):
    U = np.array(list(itertools.product([0, .02, .1, .25, .5, .75, .9, .98, 1.], repeat=3)))
    excess, top, rest, gaps, other = -1, 0, {}, [], -1
    for wl, wr in ((B, B), (L, R), (L, B), (B, R)):
        for k in range(150):
            e = dict(zip(((L, R), (L, B), (R, B)), 10 ** rng.uniform(-4, 0, 3)))
            f = dict(zip(((L, R), (L, B), (R, B)), 10 ** rng.uniform(-4, 1, 3)))
            v = irv_lp(U, e, f, {(L, R): L, (L, B): wl, (R, B): wr})
            if v is None:
                continue
            if (wl, wr) == (B, B):
                phi = f[(R, B)] / (e[(R, B)] + e[(L, B)] / 2)
                psi = phi / (1 + phi)
                if e[(R, B)] >= e[(L, B)] + 2 * f[(L, R)]:
                    other = max(other, v - max(1 / 4 + psi / 2, 1 / 3 + psi / 3))
                    continue
                gap = v - max(1 / 4 + psi / 2, 1 / 3 + psi / 3)
                excess, top, gaps = max(excess, gap), max(top, v), gaps + [(psi, -gap, v)]
            else:
                rest[(wl, wr)] = max(rest.get((wl, wr), 0), v)
    print(f"2. instant runoff, b expected to win its finals: largest loss {top:.3f}, largest excess over the bound {excess:.4f}")
    print(f"2. where the final of L and R is rarely tied (e_R >= e_L + 2 f_LR): largest excess {other:.4f}")
    half = [v for p, g, v in gaps if p <= 1 / 2]
    print(f"2. smallest gap to the bound {min(g for p, g, v in gaps):.4f}, median {np.median([g for p, g, v in gaps]):.4f};"
          f" with phi at most 1 ({len(half)} cases) largest loss {max(half):.3f}")
    print("2. otherwise, largest loss, by the expected winners of the finals of b with L and with R (0 L, 1 R, 2 b):",
          {k: round(v, 3) for k, v in rest.items()})


def part3(rng, N=10, K=500000):
    from smooth_methods import winners
    import irv_smooth as s0
    ix = {tuple(r): i for i, r in enumerate(s0.RANK)}
    for s in (20, 85):
        for z in (.04, .1, .2):
            for beta in (.05, .1, .15):
                if s == 85 and beta < .15:
                    continue
                v = np.zeros(6)
                v[ix[(0, 2, 1)]] = (1 - z - beta) / 2 + .01
                v[ix[(1, 2, 0)]] = (1 - z - beta) / 2 - .01
                v[ix[(0, 1, 2)]] = v[ix[(1, 0, 2)]] = z / 2
                v[ix[(2, 0, 1)]] = v[ix[(2, 1, 0)]] = beta / 2
                hs = []
                for _ in range(N):
                    W = winners('irv', rng.dirichlet(s * v + .02, K), .004)
                    P = np.array([np.bincount(w, minlength=3) / K for w in W])
                    d = P[ix[(2, 0, 1)]] - P[ix[(0, 2, 1)]]
                    hs.append(d)
                d, se = np.mean(hs, 0), np.std(hs, 0) / np.sqrt(N)
                print(f"3. precision {s}, b last for {z}, b first for {beta}: first place for b and not for L changes"
                      f" the chances of L, R, b by {np.round(d * 1e4, 2)} (standard error {se.max() * 1e4:.2f}) in"
                      f" 10,000; b gets the first place for h below {-d[2] / d[0]:.2f}", flush=True)


def part4(seed, profiles=20):
    from smooth_methods import run
    from irv_smooth import RANK as RK, sincere as rank_sincere, profile
    from additive_smooth import sincere as add_sincere, VEC
    from honest_start import maximal_lottery, margins
    ix = {tuple(r): i for i, r in enumerate(RK)}
    share = lambda b, n: np.bincount(b, minlength=n) / len(b)

    def polls(U):
        return {'plurality': rank_sincere(U, 'plurality'), 'irv': rank_sincere(U, 'irv'),
                'approval': share(np.array([int(np.argmin([np.abs(VEC['approval'][b] - (u > u.mean())).sum()
                                                         for b in range(8)])) for u in U]), 8)}

    def loss(U, w):
        return U.mean(0).max() - U.mean(0)[w]

    def ml(U):
        p = np.array(maximal_lottery(margins(U, np.ones(len(U)))))
        return U.mean(0).max() - p @ U.mean(0)

    for h in (.2, .5, .8):
        U = np.array([[h, 0, 1.]] * 51 + [[0, h, 1.]] * 50)
        for s in (20, 85):
            starts = {'plurality': np.array([.5, .48, .02]),
                      'irv': np.array([{(0, 2, 1): .49, (1, 2, 0): .47}.get(tuple(r), .01) for r in RK])}
            for meth, v in starts.items():
                rest, w, v1 = run(U, meth, v, s, np.random.default_rng(seed))
                print(f"4. everybody's favourite, second choice {h}, precision {s}, {meth} from a poll without b:"
                      f" rest {rest}, winner {'LRb'[w]}, loss {loss(U, w):.3f}", flush=True)
    for d in (.02, .1, .3):
        U = np.array([[0, 1, 1 - d]] * 48 + [[0, 0, 1.]] * 12 + [[.01, 0, 1.]] * 12 + [[1, 0, 0.]] * 29)
        first = np.bincount(U.argmax(1), minlength=3)
        for s in (20, 85):
            rest, w, v1 = run(U, 'irv', polls(U)['irv'], s, np.random.default_rng(seed))
            print(f"4. close to the bound, d = {d}, first places {first}, honest winner L loses"
                  f" {loss(U, 0):.3f}; precision {s}: rest {rest}, winner {'LRb'[w]}, loss {loss(U, w):.3f}", flush=True)
    rng = np.random.default_rng(seed)
    for model in ('ic', 'spatial'):
        out = {m: [] for m in ('plurality', 'approval', 'irv')}
        base, runs = {m: [] for m in out}, 0
        for p in range(profiles):
            U = profile(model, 101, rng)
            U = (U - U.min()) / (U.max() - U.min())
            runs += 1
            P = polls(U)
            for m in out:
                alt = rng.dirichlet(np.ones(len(P[m])))
                for k, v in enumerate((P[m], alt)):
                    rest, w, _ = run(U, m, v, 85, np.random.default_rng(p + 50 * k))
                    if rest:
                        out[m].append(loss(U, w))
                        base[m].append(ml(U))
        for m in out:
            print(f"4. {model}, {runs} electorates, honest and random start, {m}: at rest {len(out[m])} of {2 * runs},"
                  f" mean loss {np.mean(out[m]):.4f}, largest {np.max(out[m]):.3f}; maximal lottery on the same"
                  f" {np.mean(base[m]):.4f}, {np.max(base[m]):.3f}", flush=True)


if __name__ == '__main__':
    part = sys.argv[1]
    {'1': lambda: part1(np.random.default_rng(1)), '2': lambda: part2(np.random.default_rng(2)),
     '3': lambda: part3(np.random.default_rng(3)), '4': lambda: part4(4)}[part]()
