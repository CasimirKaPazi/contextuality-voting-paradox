"""Strategists who randomise (working note *Loops inside a System*, Section 10).

Two players. The strategist (rows) plays a lottery beta over its strategies; the opponent (columns)
reads the strategist's program, so it knows beta and not the draw, has von Neumann-Morgenstern
utilities, and answers with a best reply to beta. The lottery beta is a universal fixed point if it
is a best reply to every best reply of the opponent to it; since a lottery is a best reply exactly
when every strategy in its support is one, this means: at every pure best reply c of the opponent
to beta, every strategy in the support of beta gives the strategist its best outcome of column c.
A pure universal fixed point is a strict Nash strategy in Canning's sense, and its absence for some
preferences is the rational diagonal of *Walls and Strategy*.

Part 1 (exact). The form with rows (z, y, y), (y, y, x), (y, y, y) and three outcomes x, y, z: at
        the four pairs of strict preferences at which the row player has no pure universal fixed
        point, y is the opponent's best and the row player's worst outcome, and every proper
        mixture of the first two rows is a universal fixed point, for every utility of the
        opponent: the middle column is then the opponent's only best reply, and all rows give y
        there. At all other pairs a pure one exists.
Part 2 (linear programming). All forms of size 2 x 2, 2 x 3 and 3 x 2 with exactly three outcomes,
        and a sample of 250 forms of size 3 x 3, with three utilities for the opponent's middle
        outcome (near the worst, in the middle, near the best): how many have a rational diagonal
        for the row player, in how many of these it remains against lotteries at some preferences
        and utilities, and in how many a lottery is a universal fixed point where no pure strategy
        is. Takes a few minutes.
"""
import itertools
import random
import sys
from fractions import Fraction

from scipy.optimize import linprog


def col_best(u1, nb, nc):
    return [[u1[b][c] == max(u1[x][c] for x in range(nb)) for c in range(nc)] for b in range(nb)]


def pure_ufp(u1, u2, nb, nc):
    cb = col_best(u1, nb, nc)
    for b in range(nb):
        m = max(u2[b])
        if all(cb[b][c] for c in range(nc) if u2[b][c] == m):
            return True
    return False


def mixed_ufp(u1, u2, nb, nc):
    """A lottery with at least two strategies in its support that is a universal fixed point."""
    cb = col_best(u1, nb, nc)
    for k in range(2, nb + 1):
        for S in itertools.combinations(range(nb), k):
            good = [c for c in range(nc) if all(cb[b][c] for b in S)]
            bad = [c for c in range(nc) if c not in good]
            for cs in good:
                # some lottery on S makes column cs strictly better for the opponent than every
                # column outside `good`: maximise the margin t, with every weight at least t
                A, ub = [], []
                for c in bad:
                    A.append([-(u2[b][cs] - u2[b][c]) for b in S] + [1])
                    ub.append(0)
                for j in range(k):
                    row = [0] * (k + 1)
                    row[j], row[k] = -1, 1
                    A.append(row)
                    ub.append(0)
                r = linprog([0] * k + [-1], A_ub=A, b_ub=ub, A_eq=[[1] * k + [0]], b_eq=[1],
                            bounds=[(0, 1)] * k + [(None, 1)])
                if r.status == 0 and -r.fun > 1e-7:
                    return S, cs
    return None


CARDS = ((0, 1, 10), (0, 5, 10), (0, 9, 10))


def analyse(g, nb, nc):
    diag = survives = helped = False
    for P in itertools.permutations(range(3)):
        u1 = [[P[g[b][c]] for c in range(nc)] for b in range(nb)]
        for Q in itertools.permutations(range(3)):
            if pure_ufp(u1, [[Q[g[b][c]] for c in range(nc)] for b in range(nb)], nb, nc):
                continue
            diag = True
            for v in CARDS:
                u2 = [[v[Q[g[b][c]]] for c in range(nc)] for b in range(nb)]
                if mixed_ufp(u1, u2, nb, nc) is None:
                    survives = True
                else:
                    helped = True
    return diag, survives, helped


def part1():
    x, y, z = 0, 1, 2
    g = [[z, y, y], [y, y, x], [y, y, y]]
    without_pure = []
    for P in itertools.permutations(range(3)):
        u1 = [[P[g[b][c]] for c in range(3)] for b in range(3)]
        for Q in itertools.permutations(range(3)):
            u2 = [[Q[g[b][c]] for c in range(3)] for b in range(3)]
            if not pure_ufp(u1, u2, 3, 3):
                without_pure.append((P, Q))
    assert len(without_pure) == 4
    for P, Q in without_pure:
        assert Q[y] == 2 and P[y] == 0  # y: the opponent's best, the row player's worst
    # with y the opponent's best: against p T + (1 - p) M, 0 < p < 1, the middle column gives y
    # for certain and the other two columns give y with probability less than one, so the middle
    # column is the only best reply for every utility; all three rows give y there.
    for p in (Fraction(1, 100), Fraction(1, 2), Fraction(99, 100)):
        for mid in (Fraction(1, 100), Fraction(1, 2), Fraction(99, 100)):
            for order in ((x, z), (z, x)):
                u = {y: Fraction(1), order[0]: Fraction(0), order[1]: mid}
                ev = [p * u[g[0][c]] + (1 - p) * u[g[1][c]] for c in range(3)]
                assert ev[1] > ev[0] and ev[1] > ev[2]
    assert all(g[b][1] == y for b in range(3))
    print("Part 1: no pure universal fixed point at", len(without_pure),
          "of 36 pairs of preferences; every proper mixture of the first two rows is one there")


def part2():
    for nb, nc in ((2, 2), (2, 3), (3, 2)):
        st = {"no diagonal": 0, "remains, no lottery helps": 0, "remains, a lottery helps somewhere": 0,
              "removed by lotteries": 0}
        for cells in itertools.product(range(3), repeat=nb * nc):
            if len(set(cells)) < 3:
                continue
            g = [list(cells[b * nc:(b + 1) * nc]) for b in range(nb)]
            count(st, analyse(g, nb, nc))
        print("Part 2:", nb, "x", nc, st)
        sys.stdout.flush()
    random.seed(5)
    st = {"no diagonal": 0, "remains, no lottery helps": 0, "remains, a lottery helps somewhere": 0,
          "removed by lotteries": 0}
    for _ in range(250):
        g = [[random.randrange(3) for _ in range(3)] for _ in range(3)]
        if len({v for r in g for v in r}) < 3:
            continue
        count(st, analyse(g, 3, 3))
    print("Part 2: 3 x 3, sample", st)


def count(st, res):
    diag, survives, helped = res
    if not diag:
        st["no diagonal"] += 1
    elif not survives:
        st["removed by lotteries"] += 1
    elif helped:
        st["remains, a lottery helps somewhere"] += 1
    else:
        st["remains, no lottery helps"] += 1


if __name__ == "__main__":
    part1()
    part2()
