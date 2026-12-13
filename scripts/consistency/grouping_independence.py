"""Rules that give the same lottery under every grouping of the voters.

A rule assigns to every profile of votes for m alternatives (only the counts matter) a lottery
over the alternatives that were voted for. It is independent of the grouping if, for every
partition of the voters into groups, the following gives the same lottery: draw a result in every
group independently by the rule, let every member of a group vote for the result of the group,
and apply the rule again.

The values q_xy on the profiles of two voters, one for x and one for y, determine such a rule
(a mixed pair as a group gives a recurrence along every line), so the rules can be searched
through these values.

Part 1: three alternatives, q_xy on a grid including 0 and 1, every partition of up to five
        voters, exact arithmetic. The values that pass are compared with the claim of the note:
        either one alternative beats both others for certain and the remaining pair is free, or
        the three pairs carry one common ratio r = (1 - q)/q or its inverse along a strict order.
Part 2: the closed form of the geometric rule (voters lined up by a strict order of their
        alternatives, the position i drawn with weight r^i) against the recurrence and against
        every partition, four alternatives and up to six voters.
Part 3: two alternatives, 2k + 1 voters in districts: how often the majority of district
        majorities differs from the overall majority, against the rules above, which never do.
Part 4: dependent draws, two alternatives. Two mixed groups whose results are correlated, the
        other voters fixed: the probability of the favoured alternative changes by the
        covariance of the two results times a second difference of the rule, which is negative
        for every r < 1 and zero for r = 1. The example of four voters in two mixed pairs.
Part 5: groups that count once each, whatever their size. The priority rule passes for every
        partition of up to six voters; the random ballot and a geometric rule fail.
Used in notes/consistency/consistency-as-extension.md, Section 3g.
A few seconds.
"""
import itertools
import math
from fractions import Fraction as F

def partitions(items):
    # all set partitions of a list of labelled voters
    if not items: yield []; return
    first, rest = items[0], items[1:]
    for p in partitions(rest):
        yield [[first]] + p
        for i in range(len(p)):
            yield p[:i] + [[first] + p[i]] + p[i+1:]

def solve(m, q, N):
    """q[(x,y)] = prob x wins in profile {x,y}, x<y. Build p by recurrence, then test all partitions up to N voters.
       Returns (ok, p)."""
    p = {}
    def get(k):
        if k in p: return p[k]
        present = [x for x in range(m) if k[x]]
        if len(present) == 1:
            v = tuple(F(int(x == present[0])) for x in range(m)); p[k] = v; return v
        x, y = present[0], present[1]; qq = q[(x, y)]
        # line: k_x + k_y = s, others fixed; unknown f(i) with i = k_x, 0..s ; f(i)=qq f(i+1)+(1-qq) f(i-1)
        s = k[x] + k[y]
        def at(i):
            kk = list(k); kk[x] = i; kk[y] = s - i; return tuple(kk)
        f0, fs = get(at(0)), get(at(s))
        if qq == 0: w = [F(0)] * s + [F(1)]
        elif qq == 1: w = [F(0)] + [F(1)] * s
        elif qq == F(1, 2): w = [F(i, s) for i in range(s + 1)]
        else:
            r = (1 - qq) / qq; w = [(1 - r**i) / (1 - r**s) for i in range(s + 1)]
        for i in range(1, s):
            p[at(i)] = tuple(w[i] * fs[z] + (1 - w[i]) * f0[z] for z in range(m))
        return p[k]
    for n in range(1, N + 1):
        for prof in itertools.combinations_with_replacement(range(m), n):
            k = tuple(prof.count(x) for x in range(m)); direct = get(k)
            for part in partitions(list(range(n))):
                if len(part) in (1, n): continue
                # distribution over top-level profiles
                dist = {tuple([0] * m): F(1)}
                for g in part:
                    kg = tuple(sum(1 for v in g if prof[v] == x) for x in range(m)); pg = get(kg)
                    nd = {}
                    for kk, pr in dist.items():
                        for x in range(m):
                            if pg[x]:
                                k2 = list(kk); k2[x] += len(g); k2 = tuple(k2); nd[k2] = nd.get(k2, 0) + pr * pg[x]
                    dist = nd
                res = [sum(pr * get(kk)[z] for kk, pr in dist.items()) for z in range(m)]
                if tuple(res) != direct: return False, (prof, part)
    return True, p


def passes_equal_count(rule, m, N):
    """rule(k) -> lottery; every group counts as one vote for its result."""
    for n in range(2, N + 1):
        for prof in itertools.combinations_with_replacement(range(m), n):
            direct = rule(tuple(prof.count(x) for x in range(m)))
            for part in partitions(list(range(n))):
                if len(part) in (1, n): continue
                dist = {tuple([0] * m): F(1)}
                for g in part:
                    pg = rule(tuple(sum(1 for v in g if prof[v] == x) for x in range(m))); nd = {}
                    for kk, pr in dist.items():
                        for x in range(m):
                            if pg[x]:
                                k2 = list(kk); k2[x] += 1; k2 = tuple(k2); nd[k2] = nd.get(k2, 0) + pr * pg[x]
                    dist = nd
                res = tuple(sum(pr * rule(kk)[z] for kk, pr in dist.items()) for z in range(m))
                if res != direct: return False
    return True


def predicted(qa, qb, qc):
    """(q_ab, q_ac, q_bc) for alternatives 0, 1, 2."""
    q = {(0, 1): qa, (1, 0): 1 - qa, (0, 2): qb, (2, 0): 1 - qb, (1, 2): qc, (2, 1): 1 - qc}
    for x in range(3):
        y, z = [v for v in range(3) if v != x]
        if q[(x, y)] == 1 and q[(x, z)] == 1: return True
    for order in itertools.permutations(range(3)):
        a, b, c = order
        if 0 < q[(a, b)] < 1 and q[(a, b)] >= F(1, 2) and q[(a, b)] == q[(a, c)] == q[(b, c)]: return True
    return False


def geometric(order, r, k):
    """Closed form: order lists the alternatives from the favoured one down; 0 < r <= 1."""
    m = len(k); n = sum(k); out = [F(0)] * m; pos = 0
    tot = sum(r**i for i in range(n))
    for x in order:
        out[x] = sum(r**i for i in range(pos, pos + k[x])) / tot; pos += k[x]
    return tuple(out)


def main():
    vals = [F(0), F(1, 5), F(1, 3), F(1, 2), F(2, 3), F(4, 5), F(1)]
    agree = True; count = 0
    for qa in vals:
        for qb in vals:
            for qc in vals:
                ok, _ = solve(3, {(0, 1): qa, (0, 2): qb, (1, 2): qc}, 5)
                count += ok; agree &= ok == predicted(qa, qb, qc)
    print(f"Part 1: {count} of {len(vals)**3} triples of pair values pass; the same as predicted: {agree}")
    ok_all = True
    for r in (F(1), F(1, 2), F(1, 3)):
        qq = 1 / (1 + r)
        ok, p = solve(4, {(x, y): qq for x in range(4) for y in range(x + 1, 4)}, 6)
        same = all(v == geometric(range(4), r, k) for k, v in p.items())
        ok_all &= ok and same
    print(f"Part 2: geometric rule, four alternatives, up to six voters, r = 1, 1/2, 1/3: independent of the grouping and equal to the closed form: {ok_all}")
    for k, d in ((1, 3), (2, 3), (2, 5)):
        n = (2 * k + 1) * d; bad = tot = 0
        # d districts of 2k + 1 voters; count profiles by district counts of supporters of A
        for c in itertools.product(range(2 * k + 2), repeat=d):
            w = 1
            for ci in c: w *= math.comb(2 * k + 1, ci)
            overall = 2 * sum(c) > n; indirect = 2 * sum(ci > k for ci in c) > d
            tot += w; bad += w * (overall != indirect)
        print(f"Part 3: {d} districts of {2 * k + 1}: the majority of district majorities differs from the overall majority in {bad / tot:.3f} of all profiles")

    def phi(r, k, n):
        return F(k, n) if r == 1 else (1 - r**k) / (1 - r**n)
    neg = True; zero = True
    for n in range(4, 11):
        for g1 in range(2, n - 1):
            for g2 in range(2, n - g1 + 1):
                for s in range(n - g1 - g2 + 1):      # votes for the favoured alternative among the others
                    for r in (F(1, 2), F(1, 3), F(9, 10), F(1)):
                        d = phi(r, s + g1 + g2, n) - phi(r, s + g1, n) - phi(r, s + g2, n) + phi(r, s, n)
                        if r == 1: zero &= d == 0
                        else: neg &= d < 0
    print(f"Part 4: second difference negative for r < 1: {neg}; zero for r = 1: {zero}")
    for r in (F(1, 2), F(1, 3)):
        q = 1 / (1 + r)
        print(f"        two mixed pairs, r = {r}: favoured alternative wins with {phi(r, 2, 4)} directly and with independent draws, "
              f"with {q} when the two pairs draw the same, with {2 * (1 - q) * 0 + (2 * q - 1) * 1 + 2 * (1 - q) * phi(r, 2, 4)} when they draw as differently as possible")

    def priority(k):
        top = min(x for x in range(len(k)) if k[x]); return tuple(F(int(x == top)) for x in range(len(k)))
    print(f"Part 5: groups counted once each, three alternatives, up to six voters: priority rule passes: {passes_equal_count(priority, 3, 6)}; "
          f"random ballot passes: {passes_equal_count(lambda k: geometric(range(3), F(1), k), 3, 4)}; "
          f"geometric rule with r = 1/2 passes: {passes_equal_count(lambda k: geometric(range(3), F(1, 2), k), 3, 4)}")


if __name__ == "__main__":
    main()
