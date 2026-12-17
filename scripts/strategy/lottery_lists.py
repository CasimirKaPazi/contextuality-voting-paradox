"""Which forms keep the rational diagonal against strategists who randomise (Loops inside a
System, Section 10a).

Two players, the strategist chooses the row, the opponent the column, strict preferences P and Q.
By Theorem 10a.1 a lottery that is a best reply to every best reply of the opponent exists for
every utility of the opponent that fits Q exactly when there are an outcome y and a list of rows
such that in every column either the first entry of the list different from y is worse than y for
the opponent, or all entries are y and y is the strategist's best outcome in the column, with the
second case occurring at least once. The list can be built greedily.

1. The criterion against linear programming on random forms, at the extreme utilities of the proof
   (a list is missing exactly when no lottery works) and at random ones (a list gives a lottery).
2. The form "strike out one outcome, then choose": rows bbc, cac, cba, baa. The pairs of
   preferences without a pure solution, and the list at each.
3. Minimality with three outcomes: no form with at most three rows and any number of columns, and
   none with at most two columns and any number of rows, has a diagonal that lotteries remove, unless
   the opponent can impose an outcome; and all forms of size 4 x 3.

Needs scipy for part 1; takes a few seconds.
"""
import itertools
import random

PERMS = list(itertools.permutations(range(3)))


def rows_list(g, P, Q):
    """A pair (y, list of rows) as in the criterion, or None. P, Q: larger is better."""
    R, C = range(len(g)), range(len(g[0]))
    for c0 in C:
        y = max((g[b][c0] for b in R), key=lambda o: P[o])
        opened, used = set(C), []
        new = True
        while new:
            new = False
            for b in R:
                if b not in used and g[b][c0] == y and all(Q[g[b][c]] <= Q[y] for c in opened):
                    used.append(b)
                    opened -= {c for c in opened if Q[g[b][c]] < Q[y]}
                    new = True
        if used and all(P[g[x][c]] <= P[y] for c in opened for x in R):
            return y, used
    return None


def pure(g, P, Q):
    R, C = range(len(g)), range(len(g[0]))
    for b in R:
        top = max(Q[o] for o in g[b])
        if all(P[g[x][c]] <= P[g[b][c]] for c in C if Q[g[b][c]] == top for x in R):
            return b
    return None


def lottery(g, P, v):
    """By linear programming: a lottery that is right at every best reply to it, at utilities v."""
    import numpy as np
    from scipy.optimize import linprog
    R, C = range(len(g)), range(len(g[0]))
    for k in range(1, len(g) + 1):
        for S in itertools.combinations(R, k):
            good = [c for c in C if all(P[g[x][c]] <= P[g[b][c]] for b in S for x in R)]
            for cs in good:
                A = [[v[g[b][c]] - v[g[b][cs]] for b in S] + [0 if c in good else 1]
                     for c in C if c != cs]
                A += [[-(j == i) for j in range(k)] + [1] for i in range(k)]
                s = max(1, max(abs(x) for r in A for x in r))
                r = linprog(np.r_[np.zeros(k), -1], A_ub=np.array(A, float), b_ub=np.zeros(len(A)),
                            A_eq=[[1] * k + [0]], b_eq=[1], bounds=[(0, 1)] * k + [(None, 1)])
                if r.status == 0 and -r.fun > 1e-6 / s:
                    return True
    return False


def part1():
    random.seed(3)
    yes = no = 0
    for _ in range(250):
        nb, nc = random.choice([(2, 3), (3, 3), (4, 3)])
        g = [[random.randrange(3) for _ in range(nc)] for _ in range(nb)]
        if random.random() < .5:
            g[0] = [random.randrange(2) for _ in range(nc)]
        P, Q = random.choice(PERMS), random.choice(PERMS)
        M = nb + 1
        L = rows_list(g, P, Q)
        assert (L is not None) == lottery(g, P, [M ** q for q in Q])
        if L:
            v = sorted(random.random() for _ in range(3))
            assert lottery(g, P, [v[q] for q in Q]) or min(v[1] - v[0], v[2] - v[1]) < .05
        yes += L is not None
        no += L is None
    print(f"1. criterion and linear programming agree: {yes} with a list, {no} without")


def word(p):
    return "".join("abc"[o] for o in sorted(range(3), key=lambda o: -p[o]))


def part2():
    g = [[1, 1, 2], [2, 0, 2], [2, 1, 0], [1, 0, 0]]
    names = ["bbc", "cac", "cba", "baa"]
    for P in PERMS:
        for Q in PERMS:
            L = rows_list(g, P, Q)
            assert L
            if pure(g, P, Q) is None:
                print("2. no pure solution at P", word(P), "Q", word(Q), ": y =", "abc"[L[0]],
                      "list", [names[b] for b in L[1]])


def loses(g):
    return all(rows_list(g, P, Q) for P in PERMS for Q in PERMS)


def has_pure(g):
    return all(pure(g, P, Q) is not None for P in PERMS for Q in PERMS)


def constant(line):
    return len(set(line)) == 1


def part3():
    # three rows, any columns that are not constant: for each pair of preferences and each list the
    # columns allowed, and those of which one must occur; intersect over the 36 pairs
    cols = [c for c in itertools.product(range(3), repeat=3) if not constant(c)]
    options = []
    for P in PERMS:
        for Q in PERMS:
            opt = set()
            for k in (1, 2, 3):
                for lst in itertools.permutations(range(3), k):
                    for y in range(3):
                        allowed = star = 0
                        for i, c in enumerate(cols):
                            first = next((c[b] for b in lst if c[b] != y), None)
                            if first is None:
                                if all(P[o] <= P[y] for o in c):
                                    allowed |= 1 << i
                                    star |= 1 << i
                            elif Q[first] < Q[y]:
                                allowed |= 1 << i
                        if star:
                            opt.add((allowed, star))
            options.append(opt)
    states = {((1 << len(cols)) - 1)}
    for opt in options:
        states = {s & a for s in states for a, t in opt if s & a & t}
    found = 0
    for s in states:
        g = list(zip(*[c for i, c in enumerate(cols) if s >> i & 1]))
        if g and loses(g) and not {o for r in g if constant(r) for o in r} == {0, 1, 2} \
                and {o for r in g for o in r} == {0, 1, 2}:
            found += 1
    print("3. at most three rows, any columns, opponent imposes nothing, no dictator:", found)
    found = already = 0
    rows = list(itertools.product(range(3), repeat=2))
    for k in range(1, len(rows) + 1):
        for g in itertools.combinations(rows, k):
            if {o for r in g for o in r} == {0, 1, 2} and loses(g) \
                    and not any(constant(c) for c in zip(*g)) \
                    and {r[0] for r in g if constant(r)} != {0, 1, 2}:
                found += 1
                already += has_pure(g)
    print("3. at most two columns, any rows, the same:", found,
          "of which without a diagonal already for pure strategies:", already)
    rows = list(itertools.product(range(3), repeat=3))
    found = []
    for g in itertools.combinations(rows, 4):
        if {o for r in g for o in r} == {0, 1, 2} and not any(constant(c) for c in zip(*g)) \
                and loses(g) and not has_pure(g):
            found.append(g)
    classes = {min(tuple(sorted(tuple(p[r[i]] for i in s) for r in g))
                   for p in PERMS for s in itertools.permutations(range(3))) for g in found}
    print("3. four rows, three columns, opponent imposes nothing, diagonal only without lotteries:",
          len(found), "sets of rows,", len(classes), "up to renaming:",
          [" ".join("".join("abc"[o] for o in r) for r in g) for g in classes])


if __name__ == "__main__":
    part1()
    part2()
    part3()
