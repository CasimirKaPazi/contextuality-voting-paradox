"""An urn with K draws: between the random ballot and the maximal lottery.

A lottery mu over the alternatives (the urn).  At each step a voter drawn at
random is shown K draws from nu = lam * mu + (1 - lam) * uniform and takes the
one she likes best; that is the decision, and the urn moves towards it.  In
the mean the urn follows  mu' = F_K(nu) - mu,  where F_K(p)_a is the chance
that the favourite among K draws from p is a.

Checked here (see notes/alignment/urn-with-samples.md):

1.  F_K(p)_a = K p_a W_a(p), with W_a(p) the chance that a wins for one who
    names a against K - 1 names drawn from p (equal names share).  So at
    lam = 1 the mean dynamics is  mu_a' = mu_a (K W_a(mu) - 1).
2.  The lotteries p with W_a(p) <= 1/K for every a (the symmetric equilibria
    of the game of K namers): one is found at every profile tried; for K = 2
    it is the maximal lottery; K - 1 draws from it are a stable lottery, that
    is, no alternative is preferred to all of them by more than 1/K of the
    voters in expectation; for large K it is the random ballot.
3.  With memory lam < 1 the resting point is unique in the search and runs,
    for K = 2, from the proportional Borda lottery (lam = 0) to the maximal
    lottery (lam -> 1).
4.  For K >= 3 the equilibrium attracts in the mean dynamics at lam = 1 in
    most profiles tried, where for K = 2 it is neutral; the count is printed.
5.  A finite urn of balls, simulated, stays near the resting point.

Needs numpy and scipy.
"""
import itertools
import random
import numpy as np
from scipy.optimize import fsolve, linprog


def F(p, prof, K):
    m = len(p)
    out = np.zeros(m)
    for r in prof:
        tail = 0.0
        for j in range(m - 1, -1, -1):
            a = r[j]
            out[a] += (tail + p[a]) ** K - tail ** K
            tail += p[a]
    return out / len(prof)


def W(p, prof, K):
    m = len(p)
    out = np.zeros(m)
    for r in prof:
        tail = 0.0
        for j in range(m - 1, -1, -1):
            a = r[j]
            if p[a] > 1e-12:
                out[a] += ((tail + p[a]) ** K - tail ** K) / (K * p[a])
            else:
                out[a] += tail ** (K - 1)
            tail += p[a]
    return out / len(prof)


def beats_all(p, prof, K):
    """Expected share of voters who prefer a to each of K - 1 draws from p."""
    m = len(p)
    out = np.zeros(m)
    for r in prof:
        tail = 0.0
        for j in range(m - 1, -1, -1):
            out[r[j]] += tail ** (K - 1)
            tail += p[r[j]]
    return out / len(prof)


def maximal_lottery(prof, m):
    M = np.zeros((m, m))
    for r in prof:
        for i in range(m):
            for j in range(i + 1, m):
                M[r[i], r[j]] += 1
                M[r[j], r[i]] -= 1
    res = linprog(np.zeros(m), A_ub=-M.T, b_ub=np.zeros(m),
                  A_eq=[np.ones(m)], b_eq=[1], bounds=[(0, 1)] * m)
    return res.x, M


def random_ballot(prof, m):
    v = np.zeros(m)
    for r in prof:
        v[r[0]] += 1
    return v / len(prof)


def equilibria(prof, K, m):
    """Lotteries p with W_a = 1/K on the support and W_a <= 1/K off it."""
    eqs = []
    rng = np.random.default_rng(1)
    for s in range(1, m + 1):
        for S in itertools.combinations(range(m), s):
            S = list(S)

            def lot(y):
                p = np.zeros(m)
                if s > 1:
                    p[S[:-1]] = y
                p[S[-1]] = 1 - np.sum(y)
                return p

            cands = [np.array([])] if s == 1 else []
            for _ in range(25 if s > 1 else 0):
                y0 = rng.dirichlet(np.ones(s))[:-1]
                z, _, ier, _ = fsolve(lambda y: (W(lot(y), prof, K)[S] - 1 / K)[:-1],
                                      y0, full_output=True, xtol=1e-13)
                if ier == 1:
                    cands.append(z)
            for z in cands:
                p = lot(z)
                if p[S].min() < 1e-7:
                    continue
                w = W(p, prof, K)
                if np.abs(w[S] - 1 / K).max() < 1e-9 and w.max() <= 1 / K + 1e-9:
                    if not any(np.abs(p - q).max() < 1e-6 for q in eqs):
                        eqs.append(p)
    return eqs


def resting(prof, K, lam, m, tries=40):
    """Resting points of mu' = F_K(lam mu + (1 - lam) u) - mu, with the largest
    real part of the eigenvalues of the linearisation on the simplex."""
    u = np.ones(m) / m
    full = lambda y: np.append(y, 1 - y.sum())

    def G(y):
        mu = full(y)
        return (F(lam * mu + (1 - lam) * u, prof, K) - mu)[:-1]

    sols = []
    rng = np.random.default_rng(0)
    for _ in range(tries):
        z, _, ier, _ = fsolve(G, rng.dirichlet(np.ones(m))[:-1], full_output=True, xtol=1e-13)
        mu = full(z)
        if ier == 1 and mu.min() > -1e-9 and np.abs(G(z)).max() < 1e-10:
            if not any(np.abs(mu - q).max() < 1e-6 for q, _ in sols):
                e = 1e-6
                J = np.array([(G(z + e * d) - G(z - e * d)) / (2 * e) for d in np.eye(m - 1)]).T
                sols.append((mu, np.linalg.eigvals(J).real.max()))
    return sols


def simulate(prof, K, r, m, balls=3000, steps=600000, seed=5):
    """A finite urn: K balls drawn, a random voter's favourite among them is the
    decision, and a ball drawn afresh from the whole urn is relabelled with it;
    with chance r a random ball gets a random label instead.  Returns the
    shares of decisions."""
    rng = random.Random(seed)
    urn = [i % m for i in range(balls)]
    pos = [{a: j for j, a in enumerate(rk)} for rk in prof]
    wins = np.zeros(m)
    for t in range(steps):
        if rng.random() < r:
            urn[rng.randrange(balls)] = rng.randrange(m)
            continue
        pv = pos[rng.randrange(len(prof))]
        w = min((urn[rng.randrange(balls)] for _ in range(K)), key=lambda a: pv[a])
        urn[rng.randrange(balls)] = w
        if t > steps // 5:
            wins[w] += 1
    return wins / wins.sum()


def main():
    np.set_printoptions(precision=4, suppress=True)
    ok = True

    cyc = [(0, 1, 2)] * 4 + [(1, 2, 0)] * 3 + [(2, 0, 1)] * 2
    cw = [(0, 1, 2)] * 4 + [(2, 1, 0)] * 3 + [(1, 0, 2)] * 2
    for name, prof in (("a cycle (4 abc, 3 bca, 2 cab)", cyc),
                       ("a Condorcet winner with fewest first places (4 abc, 3 cba, 2 bac)", cw)):
        m = 3
        ml, _ = maximal_lottery(prof, m)
        print(name)
        print("  maximal lottery", ml, " random ballot", random_ballot(prof, m),
              " proportional Borda", F(np.ones(m) / m, prof, 2))
        print("  equilibrium of K namers:")
        for K in (2, 3, 4, 5, 8, 20, 60):
            e = equilibria(prof, K, m)
            print("    K = %2d" % K, e)
            ok &= len(e) == 1
        ok &= np.abs(equilibria(prof, 2, m)[0] - ml).max() < 1e-6
        ok &= np.abs(equilibria(prof, 60, m)[0] - random_ballot(prof, m)).max() < 1e-3
        print("  resting point with memory lam (largest eigenvalue in brackets):")
        for K in (2, 3, 5):
            for lam in (0, 0.5, 0.9, 0.99, 0.999):
                s = resting(prof, K, lam, m)
                ok &= len(s) == 1
                print("    K = %d lam = %5.3f" % (K, lam), s[0][0], "(%.4f)" % s[0][1])

    # identity 1 and statements 2, 4 on random profiles
    random.seed(3)
    counts = {}
    worst_id = worst_ml = worst_stable = 0.0
    for _ in range(200):
        m = random.choice([3, 4])
        n = random.choice([3, 5, 7, 9])
        prof = [tuple(random.sample(range(m), m)) for _ in range(n)]
        p = np.random.default_rng(_).dirichlet(np.ones(m))
        ml, M = maximal_lottery(prof, m)
        for K in (2, 3, 4, 6):
            worst_id = max(worst_id, np.abs(F(p, prof, K) - K * p * W(p, prof, K)).max())
            e = equilibria(prof, K, m)
            key = (K, len(e))
            if len(e) == 1:
                q = e[0]
                worst_stable = max(worst_stable, beats_all(q, prof, K).max() - 1 / K)
                if K == 2:
                    worst_ml = max(worst_ml, -(q @ M).min())
                # stability at lam = 1 on the face of the support
                S = [a for a in range(m) if q[a] > 1e-7]
                if len(S) > 1:
                    def G(y):
                        mu = np.zeros(m); mu[S[:-1]] = y; mu[S[-1]] = 1 - y.sum()
                        return (F(mu, prof, K) - mu)[S][:-1]
                    z = q[S][:-1]; h = 1e-6
                    J = np.array([(G(z + h * d) - G(z - h * d)) / (2 * h) for d in np.eye(len(S) - 1)]).T
                    ev = np.linalg.eigvals(J).real.max()
                    key = (K, 1, "attracts" if ev < -1e-6 else ("neutral" if ev < 1e-6 else "repels"))
                else:
                    key = (K, 1, "one alternative")
            counts[key] = counts.get(key, 0) + 1
    print("200 random profiles (3 or 4 alternatives, 3 to 9 voters):")
    print("  F_K = K p W, largest error %.1e" % worst_id)
    print("  K = 2: equilibrium is a maximal lottery, largest violation %.1e" % worst_ml)
    print("  stable lottery condition, largest excess over 1/K %.1e" % worst_stable)
    for k in sorted(counts, key=str):
        print("  ", k, counts[k])
    ok &= worst_id < 1e-12 and worst_ml < 1e-7 and worst_stable < 1e-8
    ok &= all(k[1] == 1 for k in counts)

    print("finite urn of 3000 balls on the cycle, shares of decisions:")
    for K, r in ((2, 0.02), (3, 0.0), (5, 0.0)):
        sim = simulate(cyc, K, r, 3)
        eq = equilibria(cyc, K, 3)[0]
        print("    K = %d, mutation %.2f:" % (K, r), sim, " equilibrium", eq)
        ok &= np.abs(sim - eq).max() < (0.06 if K == 2 else 0.03)
    print("all checks passed" if ok else "A CHECK FAILED")


if __name__ == "__main__":
    main()
