"""Groups that settle before the wider agreement.

Two levels as in notes/consent/consent-across-levels.md, Section 4: every group
adopts a lottery or keeps its random ballot, and the fallback of the whole is
the groups' results mixed by size.

1. An example with exact fractions: four participants in two groups of two;
   each group has a compromise worth 4/5 to its members and -1/2 to the
   others.  What each participant holds at the fallback of the whole, for
   the four cases (each group settles or waits), is a prisoner's dilemma
   among the groups.  After both have settled, the lotteries that all accept
   include the random ballot of the whole, and the most a participant can
   end with rises from 1/4 to 11/20.
2. Random instances: a group that settles on a lottery all its members
   weakly prefer to its random ballot raises what each member holds,
   whatever the other groups do.
3. Outcomes on a line, six participants in three groups of two, every group
   settling on a lottery found by a linear program with a random objective:
   with loss equal to distance nobody is ever below the endowment of the
   whole; with squared distance some are, and how often all are is counted.

Used in notes/consent/consent-across-levels.md, Section 5a.
Needs numpy and scipy. Run time: seconds.
"""
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog


def part1():
    K = F(1, 2)
    outs = ['a1', 'a2', 'a3', 'a4', 'c12', 'c34']
    u = [[F(int(j == i)) for j in range(4)] for i in range(4)]
    for i in range(4):
        u[i] += [F(4, 5) if i < 2 else -K, F(4, 5) if i >= 2 else -K]
    val = lambda i, lot: sum(lot[o] * u[i][o] for o in lot)
    E = [{0: F(1, 2), 1: F(1, 2)}, {2: F(1, 2), 3: F(1, 2)}]
    C = [{4: F(1)}, {5: F(1)}]
    for g in (0, 1):                                   # the compromise is accepted in its group
        assert all(val(i, C[g]) > val(i, E[g]) for i in (2 * g, 2 * g + 1))
    table = {}
    for s0 in (0, 1):
        for s1 in (0, 1):
            L = [C[0] if s0 else E[0], C[1] if s1 else E[1]]
            table[s0, s1] = [F(1, 2) * val(i, L[0]) + F(1, 2) * val(i, L[1]) for i in range(4)]
    R, T, S, P = table[0, 0][0], table[1, 0][0], table[0, 1][0], table[1, 1][0]
    assert (R, T, S, P) == (F(1, 4), F(2, 5), F(0), F(3, 20)) and T > R > P > S
    assert all(x == P for x in table[1, 1])
    print("Part 1: holdings of a member of the first group: both wait %s, it alone settles %s, "
          "the other alone settles %s, both settle %s: a prisoner's dilemma among the groups" % (R, T, S, P))
    # after both have settled: the most participant 1 can end with, all others at least P
    U = np.array([[float(x) for x in row] for row in u])
    for floor, want in ((float(P), 0.55), (0.25, 0.25)):
        res = linprog(-U[0], A_ub=-U[1:], b_ub=-floor * np.ones(3), A_eq=[np.ones(6)], b_eq=[1], bounds=[(0, 1)] * 6)
        assert abs(-res.fun - want) < 1e-9
    res = linprog(-U.sum(axis=0), A_eq=[np.ones(6)], b_eq=[1], bounds=[(0, 1)] * 6)
    assert abs(-res.fun - 1) < 1e-9
    print("        after both have settled the random ballot of the whole is still accepted by all and "
          "has the largest total; the most one participant can end with is 11/20, against 1/4 when both wait")


def ir_lottery(U, members, rng):
    """A lottery that every member weakly prefers to the group's random ballot, extreme in a random direction."""
    m = U.shape[1]
    ideals = [int(U[i].argmax()) for i in members]
    Eg = np.zeros(m)
    for a in ideals:
        Eg[a] += 1 / len(members)
    c = rng.normal(size=m)
    res = linprog(c, A_ub=-U[members], b_ub=-(U[members] @ Eg), A_eq=[np.ones(m)], b_eq=[1], bounds=[(0, 1)] * m)
    return res.x, Eg


def part2(rng):
    worst = 0.0
    for _ in range(300):
        n_g = [int(x) for x in rng.integers(1, 4, size=3)]
        n = sum(n_g); m = 6
        U = rng.random((n, m))
        groups, k = [], 0
        for s in n_g:
            groups.append(list(range(k, k + s))); k += s
        LE = [ir_lottery(U, g, rng) for g in groups]
        for gi, g in enumerate(groups):
            for _ in range(4):
                others = [LE[h][int(rng.integers(2))] if h != gi else None for h in range(3)]
                base = sum(len(groups[h]) / n * others[h] for h in range(3) if h != gi)
                wait = base + len(g) / n * LE[gi][1]
                settle = base + len(g) / n * LE[gi][0]
                worst = min(worst, min(U[i] @ settle - U[i] @ wait for i in g))
    assert worst > -1e-8
    print("Part 2: 300 random instances with three groups: settling never lowers what a member holds, "
          "whatever the other groups do (least change %.1e)" % worst)


def part3(rng):
    grid = np.linspace(0, 1, 21)
    for name, loss in (("distance", lambda d: d), ("squared distance", lambda d: d * d)):
        some = all_ = 0; lowest = 0.0; N = 400
        for _ in range(N):
            peaks = rng.choice(len(grid), size=6, replace=False)
            U = -loss(np.abs(grid[None, :] - grid[peaks][:, None]))
            EV = np.zeros(len(grid)); EV[peaks] += 1 / 6
            F2 = sum(ir_lottery(U, [2 * g, 2 * g + 1], rng)[0] for g in range(3)) / 3
            diff = U @ F2 - U @ EV
            some += diff.min() < -1e-8; all_ += diff.max() < -1e-8; lowest = min(lowest, diff.min())
        print("Part 3: %s, 400 cases, all three groups settle: someone below the endowment of the whole in %d, "
              "everyone in %d, largest shortfall %.3f" % (name, some, all_, -lowest))
        if name == "distance":
            assert some == 0


if __name__ == "__main__":
    rng = np.random.default_rng(11)
    part1()
    part2(rng)
    part3(rng)
    print("all checks passed")
