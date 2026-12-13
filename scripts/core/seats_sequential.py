"""The second stage of a two-level procedure as CORE's sequential variant.

Every group G has adopted a lottery L_G and holds one seat for each member.
A call removes one seat, drawn uniformly; a group without seats is out of the
deliberation; when only one group has seats left its lottery is enacted.  At
a state k (the numbers of seats left) the groups present may agree on a
lottery that all their members weakly prefer to a call.

1. Holdings.  For any such behaviour, the value at the start is
       the fallback  sum_G (n_G / n) u(L_G)
       + sum over states k with two or more groups present of
         P(k) * (surplus at k over its call),
   with P(k) = prod_G C(n_G, k_G) / C(n, |k|), the probability that the
   removals pass through k.  Checked on random instances with random
   individually rational agreements.
2. Being represented.  With m seats left a participant's group is without
   seats with probability C(n - n_G, m) / C(n, m), against (n - m)/n for a
   single participant in the sequential variant of the whole.
3. A line with loss equal to distance.  Whatever the groups adopt at the
   first stage and at the lower states, an agreement at the start that is
   efficient for all gives every participant the value of the mean of all
   peaks: the result of the one-shot variant and of the sequential variant
   of the whole.

Used in notes/consent/consent-across-levels.md, Section 5b.
Needs numpy and scipy. Run time: under a minute.
"""
import itertools
from math import comb
import numpy as np
from scipy.optimize import linprog


def ir(U, members, call, c):
    """A lottery all members weakly prefer to `call`, extreme in direction c (minimised)."""
    m = U.shape[1]
    res = linprog(c, A_ub=-U[members], b_ub=-(U[members] @ call) + 1e-11, A_eq=[np.ones(m)], b_eq=[1],
                  bounds=[(0, 1)] * m)
    return res.x if res.status == 0 else call


def run(U, groups, rng, top=None):
    """Returns the lottery at the start, the groups' lotteries, and the surpluses by state."""
    m = U.shape[1]
    sizes = [len(g) for g in groups]
    L = []
    for g in groups:
        Eg = np.zeros(m)
        for i in g:
            Eg[int(U[i].argmax())] += 1 / len(g)
        L.append(ir(U, g, Eg, rng.normal(size=m)))
    h, sur = {}, {}
    full = tuple(sizes)
    for k in sorted(itertools.product(*[range(s + 1) for s in sizes]), key=sum):
        present = [gi for gi, x in enumerate(k) if x]
        if not present:
            continue
        if len(present) == 1:
            h[k] = L[present[0]]
            continue
        tot = sum(k)
        call = sum(k[gi] / tot * h[k[:gi] + (k[gi] - 1,) + k[gi + 1:]] for gi in present)
        mem = [i for gi in present for i in groups[gi]]
        c = top(mem) if (top is not None and k == full) else rng.normal(size=m)
        h[k] = ir(U, mem, call, c)
        sur[k] = U @ (h[k] - call)
    return h[full], L, sur


def part1(rng):
    worst = 0.0
    for _ in range(60):
        sizes = [int(x) for x in rng.integers(1, 4, size=3)]
        n = sum(sizes); m = 5
        U = rng.random((n, m))
        groups, a = [], 0
        for s in sizes:
            groups.append(list(range(a, a + s))); a += s
        M, L, sur = run(U, groups, rng)
        rhs = sum(s / n * (U @ L[gi]) for gi, s in enumerate(sizes))
        for k, sv in sur.items():
            rhs = rhs + np.prod([comb(s, x) for s, x in zip(sizes, k)]) / comb(n, sum(k)) * sv
        worst = max(worst, np.abs(U @ M - rhs).max())
    assert worst < 1e-7
    print("Part 1: holdings = fallback + surpluses of the states weighted by the probability of passing "
          "through them, 60 random instances: largest difference %.1e" % worst)


def part2():
    for n, ng in ((6, 2), (9, 3), (12, 4)):
        for mm in range(2, n - ng + 1):
            assert comb(n - ng, mm) / comb(n, mm) <= (n - mm) / n + 1e-15
        row = ", ".join("%d seats left: %.2f against %.2f" % (mm, comb(n - ng, mm) / comb(n, mm), (n - mm) / n)
                        for mm in (2, n // 2))
        print("Part 2: n = %d, group of %d: without a seat with probability %s" % (n, ng, row))


def part3(rng):
    grid = np.linspace(0, 1, 13)
    worst = 0.0
    for _ in range(40):
        sizes = [int(x) for x in rng.integers(1, 4, size=3)]
        n = sum(sizes)
        peaks = rng.choice(len(grid), size=n, replace=False)
        U = -np.abs(grid[None, :] - grid[peaks][:, None])
        groups, a = [], 0
        for s in sizes:
            groups.append(list(range(a, a + s))); a += s
        M, _, _ = run(U, groups, rng, top=lambda mem: -U[mem].sum(axis=0))
        mu = grid[peaks].mean()
        worst = max(worst, np.abs(U @ M - (-np.abs(mu - grid[peaks]))).max())
    assert worst < 1e-6
    print("Part 3: line with distance, 40 random instances with arbitrary individually rational agreements "
          "below the start and an efficient one at the start: everyone gets the value of the mean of all peaks "
          "(largest difference %.1e)" % worst)


if __name__ == "__main__":
    rng = np.random.default_rng(5)
    part1(rng)
    part2()
    part3(rng)
    print("all checks passed")
