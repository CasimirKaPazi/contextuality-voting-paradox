"""Opponents who can vary their answers only jointly (Loops of Relations, Section 5a).

The strategies are divided into cells. The opponents see the cell of a strategy and not the
strategy, so a plan of theirs gives one answer to each cell.

1. For random families that are spliced over cells: every member has a fixed point exactly when
   there is a cell in which every member has one (Proposition 7). Exhaustive over plans.
2. For random families of channels given by a kernel beta(c): a lottery left in place by all plans
   exists exactly when one exists whose flow out of every cell is the same for all answers
   (Proposition 8), by linear programming over all plans against the cell conditions.
3. The guarantee of a randomising strategist is the best value among the cells (Proposition 9),
   by linear programming over all plans against one matrix game for each cell.
4. The majority cycle: what a lottery over alternatives guarantees against a challenger who sees
   the cell, for every partition of three alternatives; and for random majority margins with odd
   entries, that the guarantee is zero exactly when one cell contains the support of the maximal
   lottery (Corollary 10).

Needs numpy and scipy; takes about fifteen seconds.
"""
import itertools
import numpy as np
from scipy.optimize import linprog

rng = np.random.default_rng(1)


def partitions(xs):
    if not xs:
        yield []
        return
    for p in partitions(xs[1:]):
        yield [[xs[0]]] + p
        for i in range(len(p)):
            yield p[:i] + [[xs[0]] + p[i]] + p[i + 1:]


def game_value(u):
    """Largest t with a lottery over the rows that gives at least t in every column."""
    n, m = u.shape
    r = linprog(np.r_[np.zeros(n), -1], A_ub=np.c_[-u.T, np.ones(m)], b_ub=np.zeros(m),
                A_eq=[np.r_[np.ones(n), 0]], b_eq=[1], bounds=[(0, None)] * n + [(None, None)])
    assert r.status == 0
    return -r.fun, r.x[:n]


def part1():
    yes = no = 0
    for _ in range(300):
        n, m = 4, 3
        good = rng.random((n, m)) < rng.choice([.4, .6, .8])  # good[b, c]: b stays under answer c
        for p in partitions(list(range(n))):
            every = all(any(good[b, c] for s, c in zip(p, plan) for b in s)
                        for plan in itertools.product(range(m), repeat=len(p)))
            cell = any(all(any(good[b, c] for b in s) for c in range(m)) for s in p)
            assert every == cell
            yes += every
            no += not every
    print(f"1. fixed points and cells: {yes} cases with, {no} without, no exception")


def feasible(rows, n):
    r = linprog(np.zeros(n), A_eq=np.vstack(rows + [np.ones((1, n))]),
                b_eq=np.r_[np.zeros(sum(len(x) for x in rows)), 1], bounds=[(0, None)] * n)
    return r.status == 0


def part2():
    yes = no = 0
    for _ in range(50):
        n, m = 4, 2
        k = np.zeros((m, n, n))          # k[c, b]: lottery after b under the answer c
        perm = rng.permutation(n)
        for b in range(n):
            k[0, b, rng.integers(n)] = 1
            k[1, b] = k[0, perm[b]] if rng.random() < .8 else np.eye(n)[rng.integers(n)]
        if rng.random() < .5:            # rows exchanged in pairs, so that cells can hide them
            k[1] = k[0][[1, 0, 3, 2]]
        for p in partitions(list(range(n))):
            rows = []
            for plan in itertools.product(range(m), repeat=len(p)):
                kf = np.zeros((n, n))
                for s, c in zip(p, plan):
                    kf[s] = k[c][s]
                rows.append(kf.T - np.eye(n))
            cond = [k[0].T - np.eye(n)]
            for s in p:
                d = np.zeros((n, n))
                d[:, s] = (k[1] - k[0])[s].T
                cond.append(d)
            a, b = feasible(rows, n), feasible(cond, n)
            assert a == b
            yes += a
            no += not a
    print(f"2. common lotteries and cells: {yes} cases with, {no} without, no exception")


def part3():
    worst = 0
    for _ in range(100):
        u = rng.integers(-3, 4, (4, 3)).astype(float)
        for p in partitions(list(range(4))):
            cols = []
            for plan in itertools.product(range(3), repeat=len(p)):
                v = np.zeros(4)
                for s, c in zip(p, plan):
                    v[s] = u[s, c]
                cols.append(v)
            whole = game_value(np.array(cols).T)[0]
            worst = max(worst, abs(whole - max(game_value(u[s])[0] for s in p)))
    assert worst < 1e-7
    print(f"3. guarantee equals the best cell, largest difference {worst:.1e}")


def part4():
    cyc = np.array([[0, 1, -1], [-1, 0, 1], [1, -1, 0]]) / 3
    for p in partitions([0, 1, 2]):
        print("4. Condorcet electorate, cells", ["".join("abc"[i] for i in s) for s in p],
              f"guaranteed margin {max(game_value(cyc[s])[0] for s in p):.4f}")
    zero = pos = 0
    for _ in range(40):
        n = 5
        a = np.triu(2 * rng.integers(-3, 4, (n, n)) + 1, 1)
        u = (a - a.T).astype(float)
        v, x = game_value(u)
        assert abs(v) < 1e-7
        supp = {i for i in range(n) if x[i] > 1e-7}
        assert len(supp) % 2 == 1
        for p in partitions(list(range(n))):
            g = max(game_value(u[s])[0] for s in p)
            inside = any(supp <= set(s) for s in p)
            assert (g > -1e-7) == inside
            zero += inside
            pos += not inside
    print(f"4. odd margins, five alternatives: {zero} partitions with guarantee zero, {pos} below")


for f in (part1, part2, part3, part4):
    f()
