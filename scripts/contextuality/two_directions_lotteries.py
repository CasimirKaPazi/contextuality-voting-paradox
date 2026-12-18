"""Electorates and agendas for rules that give lotteries (Electorates and Agendas, Section 5a).

Three alternatives. A rule gives every electorate, every agenda and every profile of strict rankings a
lottery on the agenda. In the direction of agendas the full condition asks that the lotteries of one
profile on all agendas are those of the first alternative under one lottery over rankings; in the
direction of voters, that the lottery of a union of two disjoint electorates lies between theirs.

1. Two voters: over all faithful rules with both conditions (a linear programme, since "between" two
   single voters is a condition on the support), the chance of the first voter's top is the same number
   at every profile and agenda at which the tops differ.
2. Voters with weights, a voter drawn with chances in proportion to the weights of those present: both
   conditions hold. With weights that are not in proportion across electorates "between" fails.
3. Three voters with different tops: the three lines from a voter's top to the lottery of the other two
   meet in one point exactly when the weights of the pairs come from one weight for each voter (Ceva).
4. Maximal lotteries: an electorate at which the lottery of the union is not between those of two parts,
   and the majority cycle, whose lotteries on the pairs come from no lottery over rankings.
5. Three voters and three alternatives: the rule that draws with equal chances among the first
   alternatives named satisfies both conditions and is not a drawn voter; with four voters it is not
   between. A linear programme over all rules for three voters whose pairs have equal weights gives
   the range of the chance of an alternative that two of the three put first.
Run: python3 two_directions_lotteries.py   (numpy, scipy; about two minutes)
"""
import itertools
import numpy as np
from scipy.optimize import linprog

ALT = (0, 1, 2)
ORD = list(itertools.permutations(ALT))
AG = [(0, 1), (0, 2), (1, 2), (0, 1, 2)]


def top(r, B):
    return next(x for x in r if x in B)


# 1. two voters
profiles = list(itertools.product(ORD, repeat=2))
col = {(p, o): i for i, (p, o) in enumerate(itertools.product(range(len(profiles)), range(6)))}
nv = len(col)


def chance(pi, B, x):
    """Row of the chance that x is first in B under the lottery over rankings of profile pi."""
    row = np.zeros(nv)
    for o, r in enumerate(ORD):
        if top(r, B) == x:
            row[col[(pi, o)]] = 1
    return row


A_eq, b_eq = [], []
for pi, P in enumerate(profiles):
    A_eq.append(sum(chance(pi, AG[3], x) for x in ALT)); b_eq.append(1)
    for B in AG:
        for x in B:
            if x not in (top(P[0], B), top(P[1], B)):       # between the two voters: nothing else is chosen
                A_eq.append(chance(pi, B, x)); b_eq.append(0)
# the lottery on a pair depends on the rankings of the pair only
for B in AG[:3]:
    seen = {}
    for pi, P in enumerate(profiles):
        key = tuple(top(r, B) for r in P)
        for x in B:
            if (key, x) in seen:
                A_eq.append(chance(pi, B, x) - chance(seen[(key, x)], B, x)); b_eq.append(0)
            else:
                seen[(key, x)] = pi
A_eq, b_eq = np.array(A_eq), np.array(b_eq)
cases = [(pi, B) for pi, P in enumerate(profiles) for B in AG if top(P[0], B) != top(P[1], B)]
ref = chance(*cases[0], top(profiles[cases[0][0]][0], cases[0][1]))
spread = 0
for pi, B in cases:
    row = chance(pi, B, top(profiles[pi][0], B)) - ref
    for s in (1, -1):
        r = linprog(s * row, A_eq=A_eq, b_eq=b_eq, bounds=(0, 1), method="highs")
        spread = max(spread, abs(r.fun))
lo = linprog(ref, A_eq=A_eq, b_eq=b_eq, bounds=(0, 1), method="highs").fun
hi = -linprog(-ref, A_eq=A_eq, b_eq=b_eq, bounds=(0, 1), method="highs").fun
print(f"1. two voters: {len(cases)} cases with different tops; the first voter's chance differs between them by at most {spread:.1e}; "
      f"it can be any number from {lo:.2f} to {hi:.2f}")

# 2. weighted voters
rng = np.random.default_rng(2)
V = range(4)
SUB = [N for k in range(1, 5) for N in itertools.combinations(V, k)]


def rd(w, N, P, B):
    """Lottery on B when a voter of N is drawn with chances w."""
    out = np.zeros(3)
    for i in N:
        out[top(P[i], B)] += w[i]
    return out / sum(w[i] for i in N)


def between(c, a, b, tol=1e-9):
    if np.allclose(a, b, atol=tol):
        return np.allclose(c, a, atol=1e-7)
    t = (c - b) @ (a - b) / ((a - b) @ (a - b))
    return -tol <= t <= 1 + tol and np.allclose(c, t * a + (1 - t) * b, atol=1e-7)


omega = rng.random(4) + 0.1
ok = True
for _ in range(300):
    P = [ORD[i] for i in rng.integers(0, 6, 4)]
    for N in SUB:
        if len(N) < 2:
            continue
        for k in range(1, len(N)):
            for N1 in itertools.combinations(N, k):
                N2 = tuple(i for i in N if i not in N1)
                for B in AG:
                    ok &= between(rd(omega, N, P, B), rd(omega, N1, P, B), rd(omega, N2, P, B))
print(f"2. a voter drawn in proportion to fixed weights: the union is between the parts in all cases tried: {ok}; "
      "the lotteries on the agendas are those of the drawn voter's ranking")
# weights of the pairs not in proportion
lam = {(0, 1): 0.5, (0, 2): 0.5, (1, 2): 0.8}       # chance of the first of the pair; the product of ratios is 4
P = [(0, 1, 2), (1, 2, 0), (2, 0, 1)]
e = np.eye(3)
pair = {k: lam[k] * e[top(P[k[0]], ALT)] + (1 - lam[k]) * e[top(P[k[1]], ALT)] for k in lam}
found = False
for t in np.linspace(0, 1, 2001):
    c = t * e[0] + (1 - t) * pair[(1, 2)]
    if between(c, e[1], pair[(0, 2)], 1e-6) and between(c, e[2], pair[(0, 1)], 1e-6):
        found = True
print(f"   pairs with the chances {lam}: a lottery for the three voters between all parts exists: {found}")

# 3. Ceva
def meet(l01, l02, l12):
    """Do the three lines meet? Voters 0, 1, 2 with tops e0, e1, e2."""
    p12 = l12 * e[1] + (1 - l12) * e[2]; p02 = l02 * e[0] + (1 - l02) * e[2]; p01 = l01 * e[0] + (1 - l01) * e[1]
    M = np.array([e[0] - p12, -(e[1] - p02)]).T
    s = np.linalg.lstsq(M, e[1] - e[0], rcond=None)[0]
    c = e[0] - s[0] * (p12 - e[0])
    return between(c, e[2], p01, 1e-7), c


agree = True
for _ in range(2000):
    w = rng.random(3) + 0.05
    good, c = meet(w[0] / (w[0] + w[1]), w[0] / (w[0] + w[2]), w[1] / (w[1] + w[2]))
    agree &= good and np.allclose(c, w / w.sum(), atol=1e-7)
    l = rng.random(3) * 0.9 + 0.05
    good, _ = meet(*l)
    ceva = abs(l[0] / (1 - l[0]) * l[2] / (1 - l[2]) * (1 - l[1]) / l[1] - 1) < 1e-6
    agree &= good == ceva
print(f"3. the three lines meet exactly when the weights of the pairs come from one weight per voter, and then at that lottery: {agree}")

# 4. maximal lotteries
def maximal(profile, B):
    B = list(B)
    M = np.array([[sum(np.sign(r.index(y) - r.index(x)) for r in profile) for y in B] for x in B], float)
    k = len(B)
    r = linprog(np.zeros(k), A_ub=-M.T, b_ub=np.zeros(k), A_eq=np.ones((1, k)), b_eq=[1], bounds=(0, 1), method="highs")
    # uniqueness: the range of every coordinate
    rng_ = [(linprog(s * np.eye(k)[j], A_ub=-M.T, b_ub=np.zeros(k), A_eq=np.ones((1, k)), b_eq=[1], bounds=(0, 1), method="highs").fun) for j in range(k) for s in (1, -1)]
    unique = all(abs(rng_[2 * j] + rng_[2 * j + 1]) < 1e-9 for j in range(k))
    out = np.zeros(3); out[B] = r.x
    return out, unique


example = None
for _ in range(4000):
    n1, n2 = rng.integers(1, 4), rng.integers(1, 4)
    P1 = [ORD[i] for i in rng.integers(0, 6, n1)]; P2 = [ORD[i] for i in rng.integers(0, 6, n2)]
    a, u1 = maximal(P1, ALT); b, u2 = maximal(P2, ALT); c, u3 = maximal(P1 + P2, ALT)
    if u1 and u2 and u3 and not between(c, a, b):
        if example is None or len(P1) + len(P2) < len(example[0]) + len(example[1]):
            example = (P1, P2, a, b, c)
P1, P2, a, b, c = example
print(f"4. maximal lotteries: {P1} gives {np.round(a, 3)}, {P2} gives {np.round(b, 3)}, together {np.round(c, 3)}, not between them")
cyc = [(0, 1, 2), (1, 2, 0), (2, 0, 1)]
pairs = [maximal(cyc, B)[0] for B in AG[:3]]
total = pairs[0][0] + pairs[2][1] + pairs[1][2]
print(f"   the majority cycle: chances of a over b, b over c, c over a add up to {total:.0f}; a lottery over rankings gives at most 2")


# 5. three alternatives: a fair draw among the first alternatives named
def named(N, P, B):
    tops = {top(P[i], B) for i in N}
    out = np.zeros(3)
    for x in tops:
        out[x] = 1 / len(tops)
    return out


def named_ok(n):
    for P in itertools.product(ORD, repeat=n):
        for N in [N for k in range(2, n + 1) for N in itertools.combinations(range(n), k)]:
            for k in range(1, len(N)):
                for N1 in itertools.combinations(N, k):
                    N2 = tuple(i for i in N if i not in N1)
                    for B in AG:
                        if not between(named(N, P, B), named(N1, P, B), named(N2, P, B)):
                            return False
            full = named(N, P, ALT)
            for B in AG[:3]:                       # a chance does not rise when the agenda grows
                if any(full[x] > named(N, P, B)[x] + 1e-12 for x in B):
                    return False
    return True


P = [(0, 1, 2), (0, 1, 2), (1, 0, 2)]
print(f"5. a fair draw among the first alternatives named: both conditions for three voters: {named_ok(3)}; "
      f"two voters for a and one for b give {named(range(3), P, ALT)[:2]}; between for four voters: {named_ok(4)}")

profs3 = list(itertools.product(ORD, repeat=3))
idx = {}
rows, rhs = [], []


def var(k):
    return idx.setdefault(k, len(idx))


def ch3(pi, B, x):
    return {var(("r", pi, o)): 1.0 for o, r in enumerate(ORD) if top(r, B) == x}


seen = {}
for pi, P in enumerate(profs3):
    rows.append({var(("r", pi, o)): 1.0 for o in range(6)}); rhs.append(1)
    for bi, B in enumerate(AG):
        tops = [top(r, B) for r in P]
        if len(B) == 2:
            key = (bi, tuple(tops))
            if key in seen:
                d = ch3(pi, B, B[0])
                for k, v in ch3(seen[key], B, B[0]).items():
                    d[k] = d.get(k, 0) - v
                rows.append(d); rhs.append(0)
            else:
                seen[key] = pi
        for k in range(3):
            l, m = [i for i in range(3) if i != k]
            q = np.zeros(3); q[tops[l]] += 0.5; q[tops[m]] += 0.5
            ek = np.zeros(3); ek[tops[k]] = 1
            t = var(("t", pi, bi, k))
            for x in B:
                d = ch3(pi, B, x); d[t] = d.get(t, 0) - (ek[x] - q[x])
                rows.append(d); rhs.append(q[x])
M = np.zeros((len(rows), len(idx)))
for i, d in enumerate(rows):
    for k, v in d.items():
        M[i, k] = v
pi = profs3.index(((0, 1, 2), (0, 1, 2), (1, 0, 2)))
c = np.zeros(len(idx))
for k, v in ch3(pi, ALT, 0).items():
    c[k] = v
lo = linprog(c, A_eq=M, b_eq=np.array(rhs), bounds=(0, 1), method="highs").fun
hi = -linprog(-c, A_eq=M, b_eq=np.array(rhs), bounds=(0, 1), method="highs").fun
print(f"   all rules for three voters whose pairs have equal weights: the chance of the alternative of two voters lies between {lo:.4f} and {hi:.4f}")
