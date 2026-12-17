"""Play with memory under the rule of the mean, three candidates.

Used in notes/strategy/strategic-information/mean-with-memory.md. A voter approves the better of the two
first of the poll, and the last one if it is better than the mean of the two others. The replies
depend only on who is last: if z is last, z gets M_z, the share of the voters who like it better
than the mean of the others, and the others get their shares against each other. A is the matrix of
these tallies, a column for each last candidate. Voters answer the average of all earlier polls.

1. The identity x'Ax = sum over z of x_z^2 (l_z + phi_z - 1/2) for x with sum 0, on random
   electorates (l_z: voters who rank z last; phi_z: voters who have z in the middle and above the
   mean of the two others).
2. Random electorates: how often the form is positive definite, the number of resting polls, where the play
   ends where that is unique (one leader or a tie of three); utility lost there and by the maximal
   lottery; whether a Condorcet winner leads.
3. Play in rounds: the gap V = q'Ax - min against the bound, and who leads how often in a tie of three.
4. Exact replies (marks lost at 1/100, every tie counted) with memory against the prediction.

Needs numpy and scipy. Takes about a minute.
"""
import itertools
import sys

import numpy as np

sys.path.insert(0, "../information")
from ties_of_three import bm, exact, set_rate
from honest_start import maximal_lottery, margins

THIRD = {0: (1, 2), 1: (0, 2), 2: (0, 1)}


def matrix(U, w):
    A = np.zeros((3, 3))
    for z, (x, y) in THIRD.items():
        A[z, z] = w @ (2 * U[:, z] > U[:, x] + U[:, y])
        A[x, z] = w @ (U[:, x] > U[:, y])
        A[y, z] = w @ (U[:, y] > U[:, x])
    return A


def coefficients(U, w):
    out = []
    for z, (x, y) in THIRD.items():
        last = U[:, z] < np.minimum(U[:, x], U[:, y])
        mid = (U[:, z] > np.minimum(U[:, x], U[:, y])) & (U[:, z] < np.maximum(U[:, x], U[:, y]))
        out.append(w @ last + w @ (mid & (2 * U[:, z] > U[:, x] + U[:, y])) - .5)
    return np.array(out)


def equilibria(A):
    """Lotteries q over the last candidate with equal and least tallies on the support."""
    sols = []
    for k in (1, 2, 3):
        for S in itertools.combinations(range(3), k):
            M = np.zeros((k + 1, k + 1))
            M[:k, :k] = A[np.ix_(S, S)]
            M[:k, k] = -1
            M[k, :k] = 1
            b = np.zeros(k + 1)
            b[k] = 1
            try:
                s = np.linalg.solve(M, b)
            except np.linalg.LinAlgError:
                continue
            q = np.zeros(3)
            q[list(S)] = s[:k]
            x = A @ q
            if q.min() > -1e-9 and all(x[z] >= s[k] - 1e-9 for z in range(3)) \
                    and not any(np.allclose(q, p) for p, _ in sols):
                sols.append((q, x))
    return sols


def definite(c):
    return c.sum() > 0 and c[0] * c[1] + c[1] * c[2] + c[2] * c[0] > 0


def run(A, x, rounds=4000):
    x = np.array(x, float)
    q = np.zeros(3)
    lead = np.zeros(3)
    for t in range(1, rounds + 1):
        if t > rounds // 2:
            lead[x.argmax()] += 1
        z = int(x.argmin())
        q[z] += 1
        x += (A[:, z] - x) / (t + 1)
    return x, q / rounds, lead / lead.sum()


def electorate(rng, kind, n=101):
    if kind == 'uniform':
        return rng.random((n, 3))
    U = np.sort(rng.random((n, 3)), axis=1)
    lo, hi = U[:, 0], U[:, 2]
    v = rng.beta(*((3, 1) if kind == 'middle liked' else (1, 3)), n)
    U[:, 1] = lo + v * (hi - lo)
    return rng.permuted(U, axis=1)


def part1(rng):
    worst = 0
    for _ in range(2000):
        U, w = rng.random((31, 3)), rng.dirichlet([1] * 31)
        x = rng.normal(size=3)
        x -= x.mean()
        worst = max(worst, abs(x @ matrix(U, w) @ x - (x**2) @ coefficients(U, w)))
    print(f"1. largest error of the identity {worst:.1e}")


def part2(rng):
    for kind in ('uniform', 'middle liked', 'middle disliked'):
        for n in (101, 15):
            stat = dict(definite=0, unique=0, unique_if_definite=0, rest=0, many=0, tie=0, cw=0, cw_leads=0)
            loss, N = [], 1500
            for _ in range(N):
                U = electorate(rng, kind, n)
                w = np.full(n, 1 / n)
                A, c = matrix(U, w), coefficients(U, w)
                E = equilibria(A)
                D = definite(c)
                stat['definite'] += D
                stat['unique'] += len(E) == 1
                stat['unique_if_definite'] += D and len(E) == 1
                pure = [e for e in E if e[0].max() > 1 - 1e-9]
                stat['rest'] += len(pure) > 0
                stat['many'] += len(pure) > 1
                u = U.mean(0)
                M = margins(U, np.ones(n))
                cw = [x for x in range(3) if all(M[x, y] > 0 for y in range(3) if y != x)]
                q, x = E[0]
                if len(E) == 1:
                    top = np.isclose(x, x.max(), atol=1e-7)
                    stat['tie'] += top.sum() == 3
                    loss.append((u.max() - u[top].mean(), u.max() - np.array(maximal_lottery(M)) @ u))
                    if cw:
                        stat['cw'] += 1
                        stat['cw_leads'] += top[cw[0]] and top.sum() == 1
            print(f"2. {kind}, {n} voters, {N} electorates: { {k: int(v) for k, v in stat.items()} }; where the end is unique, mean and largest loss"
                  f" {np.mean([l[0] for l in loss]):.4f} {np.max([l[0] for l in loss]):.3f},"
                  f" maximal lottery {np.mean([l[1] for l in loss]):.4f} {np.max([l[1] for l in loss]):.3f}", flush=True)


def part3(rng):
    cyc = lambda v: np.array([[1, v, 0], [0, 1, v], [v, 0, 1]], float)
    for w in ([.4, .35, .25], [.45, .45, .1]):
        A = matrix(cyc(.7), np.array(w))
        (q, x), = equilibria(A)
        p = np.array(maximal_lottery(np.array([[0, w[0] + w[2] - w[1], w[0] - w[1] - w[2]],
                                               [w[1] - w[0] - w[2], 0, w[0] + w[1] - w[2]],
                                               [w[1] + w[2] - w[0], w[2] - w[0] - w[1], 0]])))
        for R in (1000, 100000):
            X, Q, L = run(A, [.5, .4, .3], R)
            print(f"3. cycle {w}, middle 0.7: last with frequency {q.round(3)}, tallies {x.round(3)}; {R} rounds:"
                  f" tallies {X.round(4)}, last {Q.round(3)}, leaders {L.round(3)}, gap {Q @ X - X.min():.5f};"
                  f" maximal lottery {p.round(3)}")


def part4():
    set_rate(100)
    cases = {'cycle, middle 0.7': (np.array([[1, .7, 0], [0, 1, .7], [.7, 0, 1]]), [160, 140, 100]),
             'cycle, middle 0.3': (np.array([[1, .3, 0], [0, 1, .3], [.3, 0, 1]]), [160, 140, 100]),
             'Condorcet winner not held': (np.array([[1, .9, 0], [1, 0, .9], [0, 1, .6], [0, .6, 1]]), [121, 119, 81, 79])}
    for name, (U, size) in cases.items():
        size = np.array(size)
        A = matrix(U, size / size.sum())
        print(f"4. {name}: predicted " + '; '.join(f"last {q.round(2)} tallies {(x * size.sum()).round(1)}"
                                                   for q, x in equilibria(A)))
        for start in ([240, 160, 120], [120, 240, 160], [160, 120, 240]):
            total, c, lead, cache = np.array(start, float), np.array(start, float), np.zeros(3), {}
            win = np.zeros(3)
            for t in range(1, 301):
                key = tuple(int(round(v)) for v in c)
                if key not in cache:
                    W = bm.win_numerators([bm.pmf_lost(k) for k in key])
                    cache[key] = exact(U, size, key), np.array([float(v / sum(W)) for v in W])
                if t > 150:
                    win += cache[key][1] / 150
                total += cache[key][0]
                c = total / (t + 1)
            print(f"4.    exact play from {start}: average poll {c.round(1)}, lottery of winners {win.round(3)}", flush=True)


if __name__ == '__main__':
    rng = np.random.default_rng(3)
    part1(rng)
    part2(rng)
    part3(rng)
    part4()
