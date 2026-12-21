"""One game with two divisions into cells: floors, sections and contextuality as cases.

The first side chooses b, the second c; the first gets u(b, c). The first sees the cell of c before it draws
b; the second sees the cell of the b drawn before it settles on c inside the cell it has shown.
1. What the first side can secure is min over cells of c, max over cells of b, of the value of the game
   between the two cells: against a linear programme in which the second side's plans are all listed.
2. The noncontextual fraction of a model e: the first side draws an assignment g, the second names a context
   and values s in it and is paid 1/e(s) if g shows them. The least it can be held to is 1 / fraction.
   Random models of loops of three and four contexts with two values, and the Liar.
3. The same when the drawer is told the cell of the context, for every division of a loop into two cells:
   the payment is held to 1.
4. Joins of electorates (three alternatives, anonymous): the least number k of rules electing Condorcet
   winners such that every join of at most N voters is consistent under one of them, by a SAT solver.
5. The construction with m - 1 rules for m alternatives and any number of voters, on random profiles.
Used in notes/loops/loops-of-relations.md, Section 5c.
Run: python3 what_each_side_sees.py [1|2|4|5]   (all parts under a minute; needs scipy and python-sat)
"""
import itertools
import random
import sys

import numpy as np
from scipy.optimize import linprog


def value(U):
    """value of the matrix game U for the row side, which maximises"""
    U = np.array(U, float); m, n = U.shape
    r = linprog([0] * m + [-1], A_ub=np.c_[-U.T, np.ones(n)], b_ub=np.zeros(n), A_eq=[[1] * m + [0]], b_eq=[1],
                bounds=[(0, None)] * m + [(None, None)])
    return -r.fun


def part1():
    rng = random.Random(1); worst = 0
    for _ in range(200):
        m, n = rng.randint(2, 5), rng.randint(2, 5)
        U = [[rng.randint(-5, 5) for _ in range(n)] for _ in range(m)]
        cb = [rng.randrange(3) for _ in range(m)]; cc = [rng.randrange(2) for _ in range(n)]
        B = [[b for b in range(m) if cb[b] == j] for j in set(cb)]; C = [[c for c in range(n) if cc[c] == i] for i in set(cc)]
        formula = min(max(value([[U[b][c] for c in Ci] for b in Bj]) for Bj in B) for Ci in C)
        direct = min(value([[U[b][plan[next(j for j, Bj in enumerate(B) if b in Bj)]] for plan in itertools.product(Ci, repeat=len(B))]
                            for b in range(m)]) for Ci in C)
        worst = max(worst, abs(formula - direct))
    print(f"1. 200 random games with cells: formula against listed plans, largest difference {worst:.1e}")


def loop_model(n, rng):
    """random model of a loop: channels with a stationary lottery"""
    K = [np.array([[p, 1 - p] for p in (rng.choice((0, 1, rng.random())) for _ in range(2))]) for _ in range(n)]
    P = np.linalg.multi_dot(K); a, b = P[0, 1], P[1, 0]
    pi = np.array([.5, .5]) if a + b < 1e-12 else np.array([b, a]) / (a + b); e = []
    for M in K: e.append(pi[:, None] * M); pi = pi @ M
    return e


def fraction(e, cell):
    n = len(e); G = list(itertools.product((0, 1), repeat=n)); A, r = [], []
    for i in cell:
        for x in (0, 1):
            for y in (0, 1): A.append([int(g[i] == x and g[(i + 1) % n] == y) for g in G]); r.append(e[i][x, y])
    return -linprog([-1] * len(G), A_ub=A, b_ub=r, bounds=(0, None)).fun


def guess(e, cell):
    """least best payment: None if the payment cannot be bounded"""
    n = len(e); G = list(itertools.product((0, 1), repeat=n)); A, z = [], []
    for i in cell:
        for x in (0, 1):
            for y in (0, 1):
                row = [int(g[i] == x and g[(i + 1) % n] == y) for g in G]
                if e[i][x, y] > 1e-12: A.append([v / e[i][x, y] for v in row] + [-1])
                else: z.append(row + [0])
    r = linprog([0] * len(G) + [1], A_ub=A, b_ub=[0] * len(A), A_eq=z + [[1] * len(G) + [0]], b_eq=[0] * len(z) + [1], bounds=(0, None))
    return r.fun if r.status == 0 else None


def part2():
    rng = random.Random(2); worst = cells = 0; strong = contextual = 0
    for _ in range(150):
        n = rng.choice((3, 4)); e = loop_model(n, rng); f, g = fraction(e, range(n)), guess(e, range(n))
        contextual += f < 1 - 1e-7
        if f < 1e-9: strong += 1; assert g is None or g > 1e6
        else: worst = max(worst, abs(f * g - 1))
        for k in range(1, 2 ** (n - 1)):
            S = [i for i in range(n) if k >> i & 1]
            for cell in (S, [i for i in range(n) if i not in S]): cells = max(cells, abs(guess(e, cell) - 1))
    print(f"2. 150 models, {contextual} contextual, {strong} with fraction 0: largest |fraction x payment - 1| = {worst:.1e}")
    same, other = np.array([[.5, 0], [0, .5]]), np.array([[0, .5], [.5, 0]])
    print("   Liar: fraction", abs(fraction([same, same, other], range(3))), "payment", guess([same, same, other], range(3)))
    print(f"3. told in which of two cells the context lies: payment 1, largest difference {cells:.1e}")


def part4():
    from pysat.solvers import Cadical153
    R = list(itertools.permutations(range(3)))
    def cw(p):
        d = lambda x, y: sum(k if r.index(x) < r.index(y) else -k for k, r in zip(p, R))
        return next((x for x in range(3) if all(d(x, y) > 0 for y in range(3) if y != x)), None)
    for k, top in ((1, 9), (2, 11)):
        s = Cadical153(); num = {}; W = {}; X = {}
        for n in range(1, top + 1):
            X[n] = [p for p in itertools.product(range(n + 1), repeat=6) if sum(p) == n]
            for p in X[n]:
                W[p] = cw(p)
                if W[p] is None:
                    for f in range(k):
                        v = [num.setdefault((f, p, a), len(num) + 1) for a in range(3)]; s.add_clause(v)
                        for a, b in itertools.combinations(v, 2): s.add_clause([-a, -b])
            for m in range(1, n // 2 + 1):
                for p in X[m]:
                    for q in X[n - m]:
                        w = tuple(a + b for a, b in zip(p, q))
                        if (2 * m == n and p > q) or None not in (W[p], W[q], W[w]): continue
                        use = []
                        for f in range(k):
                            cl = []
                            for a in range(3):
                                L = [(W[v] == a) if W[v] is not None else num[f, v, a] for v in (p, q, w)]
                                if L[0] is False or L[1] is False or L[2] is True: continue
                                cl.append([-l for l in L[:2] if l is not True] + ([L[2]] if L[2] is not False else []))
                            if k == 1:
                                for c in cl: s.add_clause(c)
                            else:
                                y = num.setdefault((f, p, q), len(num) + 1); use.append(y)
                                for c in cl: s.add_clause([-y] + c)
                        if k > 1: s.add_clause(use)
            if n >= 7:
                r = s.solve(); print(f"4. {k} rule(s), joins of at most {n} voters:", "possible" if r else "impossible", flush=True)
                if not r: break


def part5():
    rng = random.Random(5)
    for m, runs in ((3, 40000), (4, 20000), (5, 8000)):
        R = list(itertools.permutations(range(m))); fails = [0] * (m - 1); both = 0
        def winners(M):
            """the m - 1 rules: the Condorcet winner; otherwise the first x not beaten by the last, turned on by i"""
            c = next((x for x in range(m) if all(M[x][y] > 0 for y in range(m) if y != x)), None)
            if c is not None: return [c] * (m - 1)
            t = next(x for x in range(m - 1) if M[x][m - 1] >= 0)
            return [(t + i) % (m - 1) for i in range(m - 1)]
        def margins(p): return [[sum(1 if r.index(x) < r.index(y) else -1 for r in p) for y in range(m)] for x in range(m)]
        for _ in range(runs):
            p, q = ([rng.choice(R) for _ in range(rng.randint(1, 9))] for _ in range(2))
            a, b, w = winners(margins(p)), winners(margins(q)), winners(margins(p + q))
            bad = [a[i] == b[i] != w[i] for i in range(m - 1)]
            assert not all(bad); fails = [f + x for f, x in zip(fails, bad)]
        print(f"5. {m} alternatives, {runs} random joins of up to 18 voters: no join failed by all {m - 1} rules; failed by each {fails}")


if __name__ == "__main__":
    for name, part in (("1", part1), ("2", part2), ("4", part4), ("5", part5)):
        if len(sys.argv) < 2 or sys.argv[1] == name: part()
