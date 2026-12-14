"""The pair lottery and the least defeat (notes/alignment/pair-lottery.md).

Voters have strict rankings of m candidates.  M is the matrix of margins as shares of the
electorate: M[a, b] = share preferring a to b minus share preferring b to a.

  defeat share   D(p) = max_b sum_x p_x * (share strictly preferring b to x)
                      = max_b (1 - p_b + (M p)_b) / 2
  least defeat   a lottery minimising D (linear programme)
  pair lottery   the lottery p with (M p)_b - p_b <= -|p|^2 for every b, equality where
                 p_b > 0: the symmetric equilibrium of the game with payoffs M - I, and the
                 resting point of an urn from which a voter is shown two different draws

Checked here, with the number of the statement in the note:

 1. (Prop. 1) D(p) = (1 - |p|^2)/2 at the pair lottery; p is the projection of M p on the
    simplex; the least defeat is at most (m - 1)/(2m), with equality on the cyclic profile.
 2. (Sect. 5) How often the pair lottery has the least defeat, and mean defeat shares of the
    least-defeat lottery, the pair lottery, the maximal lottery and the random ballot.
 3. (Prop. 2) The urn with two different draws comes to rest at the pair lottery on a
    Condorcet cycle; the urn with any two draws circles the maximal lottery.
 4. (Prop. 3) Two candidates, three rotations of a cycle, one candidate ahead of the rest.
 5. (Prop. 4) Consistency on all electorates of three candidates with up to four voters;
    Pareto; the odds of a raised candidate against the one it passes.
 6. (Sect. 5) Monotonicity and misreports that are better for all utilities: all
    electorates of three candidates with up to six voters, random ones with four, and the
    two electorates of four candidates given in the note.
 7. (Sect. 4) Clones; K different draws from the urn.

Needs numpy and scipy.  Takes about half a minute.
"""
import itertools
import math
import numpy as np
from scipy.optimize import linprog

L = "abcde"


def margins(prof, m):
    M = np.zeros((m, m))
    for r in prof:
        pos = np.empty(m, int)
        pos[list(r)] = np.arange(m)
        M += np.sign(pos[None, :] - pos[:, None])
    return M / len(prof)


def defeat(M, p):
    return ((1 - p + M @ p) / 2).max()


def lp_min(A):
    m = A.shape[1]
    res = linprog(np.r_[np.zeros(m), 1], A_ub=np.c_[A, -np.ones(len(A))], b_ub=np.zeros(len(A)),
                  A_eq=[np.r_[np.ones(m), 0]], b_eq=[1], bounds=[(0, 1)] * m + [(None, None)],
                  method="highs")
    return res.x[:m]


def least_defeat(M):
    return lp_min(M - np.eye(len(M)))


def maximal(M):
    return lp_min(M)


def random_ballot(prof, m):
    p = np.zeros(m)
    for r in prof:
        p[r[0]] += 1
    return p / len(prof)


def pair(M):
    """Symmetric equilibrium of M - I, by trying supports; it is unique."""
    m = len(M)
    for k in range(1, m + 1):
        for S in itertools.combinations(range(m), k):
            S = list(S)
            try:
                x = np.linalg.solve(np.eye(k) - M[np.ix_(S, S)], np.ones(k))
            except np.linalg.LinAlgError:
                continue
            if x.sum() <= 0:
                continue
            x = x / x.sum()
            if (x < -1e-10).any():
                continue
            p = np.zeros(m)
            p[S] = x
            if ((M - np.eye(m)) @ p <= -(p @ p) + 1e-9).all():
                return p
    raise RuntimeError("no equilibrium found")


def project(v):
    u = np.sort(v)[::-1]
    css = np.cumsum(u)
    k = np.arange(1, len(v) + 1)
    rho = np.nonzero(u * k > css - 1)[0][-1]
    return np.maximum(v - (css[rho] - 1) / (rho + 1), 0)


def dominates(p, q, r):
    """p is at least as good as q for every utility that fits the ranking r."""
    cp = cq = 0.0
    for c in r[:-1]:
        cp += p[c]
        cq += q[c]
        if cp < cq - 1e-9:
            return False
    return True


def name(r):
    return "".join(L[c] for c in r)


def show(p):
    return "(" + ", ".join(f"{x:.4f}" for x in p) + ")"


def part1(rng):
    print("1. loss of the pair lottery, projection, bound")
    for m in (2, 3, 4, 5):
        worst = form = proj = 0.0
        for _ in range(1000):
            prof = [tuple(rng.permutation(m)) for _ in range(int(rng.choice([3, 5, 7, 9, 11])))]
            M = margins(prof, m)
            p = pair(M)
            form = max(form, abs(defeat(M, p) - (1 - p @ p) / 2))
            proj = max(proj, np.abs(project(M @ p) - p).max())
            worst = max(worst, defeat(M, least_defeat(M)))
        cyc = [tuple((i + j) % m for j in range(m)) for i in range(m)]
        Mc = margins(cyc, m)
        print(f"   m={m}: |D - (1-|p|^2)/2| <= {form:.0e}; |p - proj(Mp)| <= {proj:.0e}; "
              f"bound {(m - 1) / (2 * m):.4f}, largest least defeat found {worst:.4f}, "
              f"cyclic profile {defeat(Mc, least_defeat(Mc)):.4f} (pair lottery {defeat(Mc, pair(Mc)):.4f})")


def part2(rng):
    print("2. pair lottery against least defeat, maximal lottery, random ballot (1500 profiles each)")
    for m in (3, 4, 5):
        same = 0
        gap = 0.0
        acc = np.zeros(4)
        N = 1500
        for _ in range(N):
            prof = [tuple(rng.permutation(m)) for _ in range(int(rng.choice([5, 7, 9, 11])))]
            M = margins(prof, m)
            d = [defeat(M, least_defeat(M)), defeat(M, pair(M)), defeat(M, maximal(M)),
                 defeat(M, random_ballot(prof, m))]
            acc += d
            same += abs(d[0] - d[1]) < 1e-8
            gap = max(gap, d[1] - d[0])
        print(f"   m={m}: pair lottery has the least defeat in {same / N:.0%}, largest excess {gap:.3f}; "
              f"mean defeat: least {acc[0] / N:.3f}, pair {acc[1] / N:.3f}, maximal {acc[2] / N:.3f}, "
              f"random ballot {acc[3] / N:.3f}")


def part3():
    print("3. mean motion of the urn on the cycle 4 abc, 3 bca, 2 cab")
    prof = [(0, 1, 2)] * 4 + [(1, 2, 0)] * 3 + [(2, 0, 1)] * 2
    M = margins(prof, 3)
    for start in ([0.8, 0.1, 0.1], [0.1, 0.1, 0.8]):
        for different in (True, False):
            p = np.array(start)
            late = []
            for t in range(200000):
                if different:   # favourite of two different draws, minus the urn
                    g = p * (M @ p - p + p @ p) / (1 - p @ p)
                else:           # favourite of any two draws, minus the urn
                    g = p * (M @ p)
                p = np.maximum(p + 0.01 * g, 1e-15)
                p /= p.sum()
                if t >= 180000:
                    late.append(p.copy())
            late = np.array(late)
            swing = (late.max(0) - late.min(0)).max()
            kind = "two different draws" if different else "any two draws      "
            print(f"   start {start}, {kind}: ends at {show(p)}, swing over the last tenth {swing:.2f}")
    print(f"   pair lottery {show(pair(M))}, maximal lottery {show(maximal(M))}, "
          f"random ballot {show(random_ballot(prof, 3))}")


def part4(rng):
    print("4. special cases")
    worst = 0.0
    for _ in range(500):
        n = int(rng.integers(2, 30))
        k = int(rng.integers(1, n))
        prof = [(0, 1)] * k + [(1, 0)] * (n - k)
        worst = max(worst, np.abs(pair(margins(prof, 2)) - random_ballot(prof, 2)).max())
    print(f"   two candidates: largest distance to the random ballot {worst:.0e}")
    worst = 0.0
    for _ in range(500):
        c = rng.integers(1, 9, size=3)
        prof = [(0, 1, 2)] * int(c[0]) + [(1, 2, 0)] * int(c[1]) + [(2, 0, 1)] * int(c[2])
        worst = max(worst, np.abs(pair(margins(prof, 3)) - random_ballot(prof, 3)).max())
    print(f"   three rotations of abc: largest distance to the random ballot {worst:.0e}")
    worst = 0.0
    for m in (3, 4, 5, 6):
        for d in np.linspace(0, 1, 11):
            M = np.zeros((m, m))
            M[0, 1:] = d
            M[1:, 0] = -d
            worst = max(worst, abs(pair(M)[0] - (1 / m + (1 - 1 / m) * d)))
    print(f"   one candidate ahead of each other by d, the others level: "
          f"largest distance of its chance to 1/m + (1 - 1/m) d: {worst:.0e}")


def part5(rng):
    print("5. consistency, Pareto, odds")
    ranks = list(itertools.permutations(range(3)))
    small = [c for n in range(1, 5) for c in itertools.combinations_with_replacement(range(6), n)]
    cache = {}

    def rule(c, f):
        if (c, f) not in cache:
            cache[(c, f)] = f(margins([ranks[i] for i in c], 3))
        return cache[(c, f)]

    for f, label in ((pair, "pair lottery"), (least_defeat, "least defeat")):
        pairs = bad = 0
        for i, a in enumerate(small):
            for b in small[i:]:
                if np.abs(rule(a, f) - rule(b, f)).max() < 1e-7:
                    pairs += 1
                    if np.abs(rule(tuple(sorted(a + b)), f) - rule(a, f)).max() > 1e-6:
                        bad += 1
        print(f"   {label}: {pairs} pairs of electorates with the same lottery, union differs in {bad}")
    bad = cases = 0
    for _ in range(2000):
        m = int(rng.choice([3, 4, 5]))
        prof = [tuple(rng.permutation(m)) for _ in range(int(rng.choice([2, 3, 4])))]
        p = pair(margins(prof, m))
        for a in range(m):
            for b in range(m):
                if a != b and all(r.index(a) < r.index(b) for r in prof):
                    cases += 1
                    bad += p[b] > 1e-9
    print(f"   a candidate that all rank below another has a positive chance in {bad} of {cases}")


def manipulation(profiles, m):
    ranks = list(itertools.permutations(range(m)))
    better = cases = falls = raises = odds = 0
    for prof in profiles:
        p = pair(margins(prof, m))
        for r in set(prof):
            i = prof.index(r)
            for alt in ranks:
                if alt != r:
                    q = pair(margins(prof[:i] + [alt] + prof[i + 1:], m))
                    cases += 1
                    better += dominates(q, p, r) and np.abs(q - p).max() > 1e-8
            for j in range(1, m):
                a, b = r[j - 1], r[j]
                s = list(r)
                s[j - 1], s[j] = b, a
                q = pair(margins(prof[:i] + [tuple(s)] + prof[i + 1:], m))
                raises += 1
                falls += q[b] < p[b] - 1e-8
                odds += p[a] * q[b] < p[b] * q[a] - 1e-9
    return better, cases, falls, raises, odds


def part6(rng):
    print("6. monotonicity and misreports")
    ranks = list(itertools.permutations(range(3)))
    for n in range(2, 7):
        profs = [[ranks[i] for i in c] for c in itertools.combinations_with_replacement(range(6), n)]
        b, c, f, r, o = manipulation(profs, 3)
        print(f"   three candidates, all {len(profs)} electorates of {n}: misreports better for all "
              f"utilities {b} of {c}; raised candidate's chance falls {f} of {r}; its odds fall {o}")
    profs = [[tuple(rng.permutation(4)) for _ in range(int(rng.choice([3, 5, 7, 9])))] for _ in range(150)]
    b, c, f, r, o = manipulation(profs, 4)
    print(f"   four candidates, 150 random electorates: misreports better for all utilities {b} of {c}; "
          f"raised candidate's chance falls {f} of {r}; its odds fall {o}")
    for label, prof, i, new in EXAMPLES:
        prof = [tuple(L.index(ch) for ch in r) for r in prof]
        new = tuple(L.index(ch) for ch in new)
        p = pair(margins(prof, 4))
        q = pair(margins(prof[:i] + [new] + prof[i + 1:], 4))
        print(f"   {label}: {[name(r) for r in prof]}, voter {name(prof[i])} reports {name(new)}: "
              f"{show(p)} -> {show(q)}; better for all her utilities: {dominates(q, p, prof[i])}")


EXAMPLES = [
    ("misreport", ["abcd", "cdba"], 1, "dcab"),
    ("raised candidate", ["dbca", "cabd", "dacb", "bcad", "dcab"], 2, "dcab"),
]


def part7():
    print("7. clones; more different draws")
    E = [(0, 1)] * 5 + [(1, 0)] * 5
    print(f"   a against b, five voters each: {show(pair(margins(E, 2)))}")
    E = [(0, 1, 2)] * 3 + [(0, 2, 1)] * 2 + [(1, 2, 0)] * 3 + [(2, 1, 0)] * 2
    print(f"   b replaced by b and c, all voters divided on their order: {show(pair(margins(E, 3)))}, "
          f"random ballot {show(random_ballot(E, 3))}")
    E = [(0, 1, 2)] * 5 + [(1, 2, 0)] * 5
    print(f"   c below b for everyone: {show(pair(margins(E, 3)))}")
    prof = [(0, 1, 2, 3)] * 4 + [(1, 2, 3, 0)] * 3 + [(2, 3, 0, 1)] * 2 + [(3, 1, 0, 2)] * 2
    M = margins(prof, 4)

    def favourite(p, K):
        out = np.zeros(4)
        total = 0.0
        for S in itertools.combinations(range(4), K):
            w = math.prod(p[list(S)])
            total += w
            for r in prof:
                out[next(c for c in r if c in S)] += w / len(prof)
        return out / total

    for K in (2, 3, 4):
        p = np.ones(4) / 4
        for _ in range(4000):
            p = p + 0.2 * (favourite(p, K) - p)
            p /= p.sum()
        print(f"   {K} different draws, 4 abcd, 3 bcda, 2 cdab, 2 dbac: rests at {show(p)}")
    print(f"   pair lottery {show(pair(M))}, random ballot {show(random_ballot(prof, 4))}, "
          f"maximal lottery {show(maximal(M))}")


if __name__ == "__main__":
    rng = np.random.default_rng(0)
    part1(rng)
    part2(rng)
    part3()
    part4(rng)
    part5(rng)
    part6(rng)
    part7()
