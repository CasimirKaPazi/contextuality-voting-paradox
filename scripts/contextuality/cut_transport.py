"""The cut as the context that carries the monodromy: the transport of a
loop of one-to-one steps (Where the Fixed Point Goes, Section 3c).

A loop has variables v_0 .. v_{n-1} with values 0 .. m-1 and contexts C_i
that ask v_{i+1} = g_i(v_i).  The transport T pushes every value one step
on: (T a)_{i+1} = g_i(a_i).  Checked on random loops:

 1. T carries the assignments that meet C_i onto those that meet C_{i+1};
    its fixed points are the sections; T^n is the monodromy at every
    variable, so T has order n times the order of the monodromy.
 2. Every model whose contexts show only allowed pairs is a lottery q on
    v_0 left in place by the monodromy, and T leaves the model in place.
 3. The law that gives up context j is carried by T to the law that gives
    up context j + 1, and what the one shows at a context, pushed on, is
    what the other shows at the next; the chance that such a law meets the
    context it gives up is the weight q gives to the values that the
    monodromy leaves in place, the same for every j.
 4. The mean of a lottery over the powers of the monodromy is left in
    place, and no value is unless the loop has a section.
"""
import random
from itertools import product
from fractions import Fraction as F
from math import lcm


def cycles(perm):
    seen, out = set(), []
    for s in range(len(perm)):
        if s not in seen:
            c, x = [], s
            while x not in seen:
                seen.add(x); c.append(x); x = perm[x]
            out.append(c)
    return out


def check(n, m, rng):
    g = [rng.sample(range(m), m) for _ in range(n)]
    A = list(product(range(m), repeat=n))

    def T(a):
        b = [None] * n
        for i in range(n):
            b[(i + 1) % n] = g[i][a[i]]
        return tuple(b)

    def meets(a, i):
        return a[(i + 1) % n] == g[i][a[i]]

    def mono(i):  # monodromy at v_i
        p = list(range(m))
        for s in range(n):
            p = [g[(i + s) % n][x] for x in p]
        return p

    M = [mono(i) for i in range(n)]
    # 1
    for i in range(n):
        assert {T(a) for a in A if meets(a, i)} == {a for a in A if meets(a, (i + 1) % n)}
    sections = [a for a in A if all(meets(a, i) for i in range(n))]
    assert sorted(sections) == sorted(a for a in A if T(a) == a)
    for a in A:
        b = a
        for _ in range(n):
            b = T(b)
        assert b == tuple(M[i][a[i]] for i in range(n))
    k = 1
    for c in cycles(M[0]):
        k = lcm(k, len(c))
    orders = set()
    for a in A:
        b, r = T(a), 1
        while b != a:
            b, r = T(b), r + 1
        orders.add(r)
    assert lcm(*orders) == n * k
    assert len(sections) == sum(1 for x in range(m) if M[0][x] == x)
    # 2: an invariant lottery, random weights on the orbits of M_0
    q0 = [F(0)] * m
    w = [F(rng.randint(0, 3)) for _ in cycles(M[0])]
    if sum(w) == 0:
        w[0] = F(1)
    for c, wc in zip(cycles(M[0]), w):
        for x in c:
            q0[x] = wc / len(c) / sum(w)
    q = [q0]
    for i in range(n - 1):
        nxt = [F(0)] * m
        for x in range(m):
            nxt[g[i][x]] += q[i][x]
        q.append(nxt)
    back = [F(0)] * m
    for x in range(m):
        back[g[n - 1][x]] += q[n - 1][x]
    assert back == q[0]                      # the model is consistent

    def e(i):                                # the model at C_i
        return {(x, g[i][x]): q[i][x] for x in range(m) if q[i][x]}

    for i in range(n):                       # T leaves the model in place
        j = (i + 1) % n
        assert {(g[i][x], g[j][y]): p for (x, y), p in e(i).items()} == e(j)

    # 3: the law that gives up context j: v_{j+1} drawn from q, the rest follows
    def cut_law(j):
        law = {}
        for x in range(m):
            if q[(j + 1) % n][x]:
                a = [None] * n
                a[(j + 1) % n] = x
                for s in range(1, n):
                    a[(j + 1 + s) % n] = g[(j + s) % n][a[(j + s) % n]]
                law[tuple(a)] = q[(j + 1) % n][x]
        return law

    def marg(law, i):
        out = {}
        for a, p in law.items():
            key = (a[i], a[(i + 1) % n])
            out[key] = out.get(key, 0) + p
        return out

    hits = set()
    for j in range(n):
        lj, lj1 = cut_law(j), cut_law((j + 1) % n)
        assert {T(a): p for a, p in lj.items()} == lj1
        for i in range(n):
            assert all(meets(a, i) for a in lj) or i == j
            # what the law shows at C_i, pushed on, is what the next law shows at C_{i+1}
            assert {(g[i][x], g[(i + 1) % n][y]): p for (x, y), p in marg(lj, i).items()} == marg(lj1, (i + 1) % n)
        hits.add(sum(p for a, p in lj.items() if meets(a, j)))
    assert len(hits) == 1                    # the chance of meeting the context given up
    fixed_weight = sum(q0[x] for x in range(m) if M[0][x] == x)
    assert hits.pop() == fixed_weight
    # 4: the mean over the powers of the monodromy
    r = [F(rng.randint(0, 5)) for _ in range(m)]
    if sum(r) == 0:
        r[0] = F(1)
    r = [x / sum(r) for x in r]
    mean, cur = [F(0)] * m, r
    for _ in range(k):
        mean = [a + b / k for a, b in zip(mean, cur)]
        nxt = [F(0)] * m
        for x in range(m):
            nxt[M[0][x]] += cur[x]
        cur = nxt
    assert cur == r
    pushed = [F(0)] * m
    for x in range(m):
        pushed[M[0][x]] += mean[x]
    assert pushed == mean
    return len(sections) > 0


if __name__ == "__main__":
    rng = random.Random(7)
    total = with_section = 0
    for n in (2, 3, 4, 5):
        for m in (2, 3, 4, 5):
            if m ** n > 4000:
                continue
            for _ in range(60):
                with_section += check(n, m, rng)
                total += 1
    print(f"{total} random loops of 2 to 5 contexts on 2 to 5 values ({with_section} with a section): all four points hold")
