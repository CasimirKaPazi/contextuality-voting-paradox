"""Widening the majority cycle (notes/loops/widening-the-majority-cycle.md).

1. One place read coarsely: views "x_1 > x_2", ..., "x_n > x_1" on heights 0..H-1, all places sharp but the
   first, which both its views read through a channel. Linear program for a whole. If some score of the
   reports has a mean that rises with the height, there should be none; for a reading without noise there
   should be one exactly when two heights at least n apart are read alike.
2. Shares: the factor by which all margins can be sharpened before no electorate has them, by linear
   program over rankings, against min over triples of 1/(sum of margins) (three to five alternatives).
3. What is left of the comparisons on random electorates: blocs, an even threshold, the weakest claims only,
   and the order kept while sharpening.
"""
import itertools
import numpy as np
from scipy.optimize import linprog

rng = np.random.default_rng(1)


def feasible(A, b):
    return linprog(np.zeros(A.shape[1]), A_eq=A, b_eq=b, bounds=(0, None), method="highs").status == 0


def whole(n, H, K):
    """A joint lottery P over (report r, places 2..n) such that each view that contains the coarse place
    is a lottery over sharp heights that fits its claim, read through K. View 1 is mu(x, x_2) with
    x > x_2, view n is nu(y, x_n) with y < x_n. Unknowns: P, mu, nu."""
    R = K.shape[1]
    mids = [p for p in itertools.product(range(H), repeat=n - 1) if all(p[i] > p[i + 1] for i in range(n - 2))]
    up = [(x, u) for u in range(H) for x in range(u + 1, H)]
    dn = [(y, v) for v in range(H) for y in range(v)]
    cols = [(r, p) for p in mids for r in range(R)]
    if not (cols and up and dn):
        return False
    N = len(cols) + len(up) + len(dn)
    rows = [np.concatenate([np.ones(len(cols)), np.zeros(N - len(cols))])]
    for h in range(H):
        for r in range(R):
            a = np.zeros(N); b = np.zeros(N)
            for j, (q, p) in enumerate(cols):
                if q == r:
                    a[j] = p[0] == h; b[j] = p[-1] == h
            for j, (x, u) in enumerate(up):
                if u == h: a[len(cols) + j] = -K[x, r]
            for j, (y, v) in enumerate(dn):
                if v == h: b[len(cols) + len(up) + j] = -K[y, r]
            rows += [a, b]
    return feasible(np.array(rows), np.append(1.0, np.zeros(len(rows) - 1)))


def rising_score(K):
    """Is there a score of the reports whose mean rises with the height read?"""
    r = linprog(np.zeros(K.shape[1]), A_ub=K[:-1] - K[1:], b_ub=-np.ones(len(K) - 1),
                bounds=(None, None), method="highs")
    return r.status == 0


def part1():
    count = rise = bad = other = 0
    for _ in range(400):
        n, H, R = 3, int(rng.integers(4, 7)), int(rng.integers(2, 5))
        K = rng.dirichlet(np.ones(R) * 0.7, size=H)
        if rng.random() < 0.5:                       # push reports upwards with the height
            K = K * np.exp(np.outer(np.arange(H), np.arange(R)) * rng.random() * 2)
            K /= K.sum(1, keepdims=True)
        w = whole(n, H, K)
        count += 1
        if rising_score(K):
            rise += 1; bad += w
        else:
            other += w
    print(f"1. noisy readings: {count} cases; {rise} with a rising mean, {bad} of them with a whole; "
          f"{other} of the other {count - rise} with a whole")
    bad = count = 0
    for n in (3, 4):
        for H in range(n + 1, 7):
            for g in itertools.product(range(3), repeat=H):
                if rng.random() > 60 / 3 ** min(H, 5):
                    continue
                w = whole(n, H, np.eye(3)[list(g)])
                want = any(g[x] == g[y] for x in range(H) for y in range(H) if x >= y + n)
                count += 1; bad += w != want
    print(f"   sharp readings: {count} cases, {bad} against 'two heights n apart are read alike'")


def margins(m, votes):
    M = np.zeros((m, m))
    for r in votes:
        for i, j in itertools.combinations(range(m), 2):
            M[r[i], r[j]] += 1; M[r[j], r[i]] -= 1
    return M / len(votes)


def part2():
    for m in (3, 4, 5):
        ranks = list(itertools.permutations(range(m)))
        pairs = list(itertools.combinations(range(m), 2))
        S = np.array([[1 if r.index(i) < r.index(j) else -1 for r in ranks] for i, j in pairs], float)
        bad = 0; least = 9e9
        for _ in range(60):
            k = int(rng.integers(3, 12))
            M = margins(m, [ranks[t] for t in rng.integers(0, len(ranks), size=k)])
            v = np.array([M[p] for p in pairs])
            # maximise lam: S w = lam v, sum w = 1
            A = np.vstack([np.hstack([S, -v[:, None]]), np.append(np.ones(len(ranks)), 0)])
            r = linprog(np.append(np.zeros(len(ranks)), -1.0), A_eq=A, b_eq=np.append(np.zeros(len(pairs)), 1.0),
                        bounds=[(0, None)] * len(ranks) + [(0, 1e3)], method="highs")
            s = max([M[a, b] + M[b, c] + M[c, a] for a, b, c in itertools.permutations(range(m), 3)] + [np.abs(v).max()])
            want = min(1e3, 1 / s) if s > 0 else 1e3
            bad += abs(-r.fun - want) > 1e-6 * want
            least = min(least, want)
        print(f"2. {m} alternatives: 60 electorates, {bad} against the formula, least factor {least:.3f}")


def reach(E):
    R = E.copy()
    for k in range(len(R)):
        R |= R[:, [k]] & R[[k], :]
    return R


def kept(M):
    m = len(M)
    E = M > 0
    R = reach(E)
    blocs = R & ~R.T
    lv = sorted(set(M[E]))
    even = next(M > t for t in [0] + lv if not np.any(np.diag(reach(M > t))))
    P = np.where(np.eye(m, dtype=bool), 0, np.maximum(M, 0))
    for k in range(m):
        P = np.maximum(P, np.minimum(P[:, [k]], P[[k], :]))
    split = E & (M > P.T)
    first = P > P.T
    return E, blocs, even, split, first


def part3():
    print("3. comparisons left, among random electorates with a cycle (mean share of all pairs)")
    for m, k in ((3, 25), (4, 25), (6, 25), (8, 25)):
        tot = np.zeros(4); cyc = 0; bad = 0
        for _ in range(4000 if m < 8 else 1500):
            M = margins(m, [rng.permutation(m) for _ in range(k)])
            E, b, e, s, f = kept(M)
            if not np.any(np.diag(reach(E))):
                continue
            cyc += 1
            tot += [x.sum() / (m * (m - 1) / 2) for x in (b, e, s, f)]
            bad += np.any(b & ~s & E) or np.any(e & ~s) or np.any(s & ~f) or np.any(np.diag(reach(s)))
        print(f"   m={m}: {cyc} with a cycle; blocs {tot[0]/cyc:.3f}, even threshold {tot[1]/cyc:.3f}, "
              f"weakest only {tot[2]/cyc:.3f}, first seen {tot[3]/cyc:.3f}; {bad} against the inclusions")


if __name__ == "__main__":
    part1(); part2(); part3()
