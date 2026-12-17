"""Two camps: strategic approval voting where a dominated candidate stays in the race.

Used in notes/strategy/strategic-information/loss-under-approval.md, Section 2. Candidates a, b and k others. One camp
values the others at 1, b at k/(k+1) - eps and a at 0; the other values b at 1, a at 1/(k+1) + eps
and the others at 0. Everybody prefers b to a, and b is the Condorcet winner if the second camp is
larger.

1. The exact play of exact_play.py (marks lost with probability 1/20, every tie counted, memory of
   all polls) for 124 voters, the second camp larger by 0, 2, 4 and 8 voters: the poll at the end, whether it was the same in every round, the lottery of winners, the utility lost by it and
   by the maximal lottery (the sure b). From the honest poll, and from starts with the tallies of a and b moved away
   from it.
2. The same with every utility moved at random.
3. Equal normal errors, up to eight candidates: the weights of ties are ordered as the tallies
   (P(x, z) >= P(y, z) if T_x >= T_y), and the two camps reply to a poll led by a, with a few voters
   who approve a alone, by the same poll; the loss of a against 1 - 1/(m-1) and the bound
   1 - 1/(m-1)^2.
4. The bound: for tallies drawn at random and their ties under equal normal errors, the largest loss
   of the leader over electorates with utilities on a grid (linear program), four candidates.

Needs numpy and scipy. Takes under a minute.
"""
import itertools

import numpy as np
from scipy.optimize import linprog
from scipy.stats import norm

from exact_play import replies, winner_lottery

GRID = np.linspace(-12, 12, 2401)


def camps(k, eps, one, two):
    """Rows of utilities; candidate 0 is a, 1 is b."""
    first = [0, k / (k + 1) - eps] + [1] * k
    second = [1 / (k + 1) + eps, 1] + [0] * k
    return np.array([first] * one + [second] * two)


def exact(U, size, start=None, rounds=300):
    """Rows of U are types with size[i] voters each."""
    V = np.rint(U * 10**6).astype(int)
    honest = size @ (U > U.mean(1, keepdims=True)).astype(float)
    total = honest if start is None else np.array(start, float)
    polls, cache, seen = 1, {}, []
    for _ in range(rounds):
        c = tuple(int(round(x)) for x in total / polls)
        if c not in cache:
            cache[c] = sum(s * replies(V[[i]], list(c), 1, 'exact') for i, s in enumerate(size))
        total = total + cache[c]
        polls += 1
        seen.append(c)
    lot = winner_lottery(seen[-1])
    u = size @ U / sum(size)
    return seen[-1], len(set(seen)) == 1, lot, u.max() - lot @ u, u


def ties(T, sd=1.0):
    m = len(T)
    f = norm.pdf(GRID[:, None], T, sd)
    F = norm.cdf(GRID[:, None], T, sd)
    P = np.zeros((m, m))
    for x, y in itertools.combinations(range(m), 2):
        rest = [z for z in range(m) if z not in (x, y)]
        P[x, y] = P[y, x] = (f[:, x] * f[:, y] * F[:, rest].prod(1)).sum()
    return P


def gains(P, u):
    return P.sum(1) * u - P @ u


def largest(P, T, grid, b):
    """Largest loss of the leader 0 against b with the tallies ordered as T."""
    m = len(T)
    c, G = [], []
    order = np.argsort(-T)
    for u in itertools.product(grid, repeat=m):
        d = gains(P, np.array(u))
        opts = [(1,) if x > 1e-9 else (0,) if x < -1e-9 else (0, 1) for x in d]
        for A in itertools.product(*opts):
            c.append(u[0] - u[b])
            G.append([A[order[i + 1]] - A[order[i]] for i in range(m - 1)])
    r = linprog(c, A_ub=np.array(G, float).T, b_ub=np.zeros(m - 1), A_eq=np.ones((1, len(c))), b_eq=[1])
    return -r.fun


if __name__ == '__main__':
    rng = np.random.default_rng(8)
    for k in (1, 2):
        for eps, lead in itertools.product((.1, .25), (0, 2, 4, 8)):
            U = camps(k, eps, 1, 1)
            size = np.array([62 - lead // 2, 62 + lead // 2])
            h = size @ (U > U.mean(1, keepdims=True))
            runs = [exact(U, size)] + [exact(U, size, h + np.array([-d, d] + [0] * k)) for d in (1, 2, 6)]
            p, same, lot, loss, u = runs[0]
            print(f"1. {k + 2} candidates, eps {eps}, camps {size}: last poll {p}, never moved {same};"
                  f" winners {np.round(lot, 2)}; loss {loss:.3f}, maximal lottery"
                  f" {'0 to ' if lead == 0 else ''}{(u.max() - u[2]) if lead == 0 else 0:.3f};"
                  f" loss from starts with a, b moved by 1, 2, 6: {[round(float(r[3]), 3) for r in runs[1:]]}")
    stay, worst = 0, []
    for _ in range(40):
        U = np.clip(np.repeat(camps(1, .1, 1, 1), 5, 0) + rng.uniform(-.05, .05, (10, 3)), 0, 1)
        p, same, lot, loss, u = exact(U, np.array([12, 12, 12, 12, 13, 12, 12, 13, 13, 13]), rounds=60)
        stay += same
        worst.append(loss - (u.max() - u[1]))
    print(f"2. utilities moved by up to 0.05: honest poll confirms itself in {stay} of 40;"
          f" excess over the maximal lottery {min(worst):.3f} to {max(worst):.3f}")
    for m in range(3, 9):
        for _ in range(50):
            T = np.sort(rng.normal(0, 1.5, m))[::-1]
            P = ties(T)
            for z in range(m):
                q = [P[x, z] for x in range(m) if x != z]
                assert all(q[i] >= q[i + 1] - 1e-12 for i in range(len(q) - 1))
        k, eps, extra = m - 2, .01, .002
        one, two = camps(k, eps, 1, 1)
        w = (1 - extra) / 2
        T = np.array([w + extra, w] + [w] * k)
        P = ties(T, .1)
        assert list(gains(P, one) > 0) == [False, False] + [True] * k
        assert list(gains(P, two) > 0) == [True, True] + [False] * k
        loss = w * (one[1] - one[0]) + w * (two[1] - two[0]) - extra
        print(f"3. {m} candidates: self-confirming poll led by a, loss {loss:.3f}; limit of the family"
              f" {1 - 1 / (m - 1):.3f}, bound {1 - 1 / (m - 1) ** 2:.3f}")
    top = np.zeros(4)
    for _ in range(12):
        T = np.sort(rng.normal(0, rng.choice([.01, .5, 2]), 4))[::-1]
        P = ties(T)
        for b in (1, 2, 3):
            top[b] = max(top[b], largest(P, T, [0, .25, 1 / 3, .5, 2 / 3, .75, 1], b))
    print("4. four candidates, largest loss for the best candidate second, third, fourth:",
          np.round(top[1:], 3), "bound", round(1 - 1 / 9, 3))
