"""The urn with two draws when the draws come from where the urn is heading
(An Urn with K Draws, Section 5).

M is the matrix of margins of a random electorate with an odd number of voters, as shares
in [-1, 1]; g = M mu is the score of each candidate from the urn mu.  The mean motion of
the urn with two draws is mu' = mu * g (the plain urn).  Here the two draws come from
nu = mu * (1 + delta g), the urn moved for a time delta along its own motion, and the urn
moves towards the decision:  mu' = F(nu) - mu,  F(p) = p * (1 + M p).

Checked on random electorates, with D the divergence of the urn from the maximal lottery p,
D(mu) = sum_y p_y log(p_y / mu_y):

1.  the identity  dD/dt = -(delta p.g + p.M nu + delta sum_y p_y g_y (M nu)_y);
2.  for 0 < delta < sqrt(least weight of p): dD/dt <= -delta (1 - delta/sqrt(least weight))
    sum_y p_y g_y^2 at random lotteries;
3.  the motion from random starts, in electorates without a Condorcet winner: with
    delta > 0 the divergence falls, with delta = 0 it stays (in steps it grows slowly),
    with delta < 0 (draws from where the urn was) it grows;
4.  steps of size eps near p: the change of D in one step is close to
    (eps^2/2 - eps delta) sum p g^2, so that looking ahead by more than half a step is
    what is needed.

Needs numpy and scipy.  Takes about three minutes.
"""
import numpy as np
from scipy.optimize import linprog

rng = np.random.default_rng(7)


def margins(n, m):
    M = np.zeros((m, m))
    for _ in range(n):
        r = rng.permutation(m)
        pos = np.empty(m, int)
        pos[r] = np.arange(m)
        M += np.sign(pos[None, :] - pos[:, None])
    return M / n


def maximal(M):
    m = len(M)
    # p with M p <= 0, sum p = 1 (unique for an odd number of voters)
    res = linprog(np.zeros(m), A_ub=M, b_ub=np.zeros(m), A_eq=np.ones((1, m)), b_eq=[1],
                  bounds=[(0, 1)] * m, method="highs")
    # the vertex returned is the lottery; polish
    return np.clip(res.x, 0, None) / np.clip(res.x, 0, None).sum()


def div(p, mu):
    s = p > 1e-12
    return float(np.sum(p[s] * np.log(p[s] / mu[s])))


def motion(M, mu, delta):
    g = M @ mu
    nu = mu * (1 + delta * g)
    return nu * (1 + M @ nu) - mu, g, nu


def run(M, mu, delta, eps, steps):
    for _ in range(steps):
        d, _, _ = motion(M, mu, delta)
        mu = mu + eps * d
        mu = np.clip(mu, 1e-300, None)
        mu /= mu.sum()
    return mu


worst_id = 0.0
worst_bound = -np.inf
worst_other = -np.inf
cases = 0
for trial in range(400):
    m = int(rng.integers(3, 7))
    M = margins(int(rng.choice([5, 7, 9, 11, 101])), m)
    p = maximal(M)
    assert np.all(M @ p <= 1e-9)
    supp = p > 1e-9
    least = p[supp].min()
    for _ in range(20):
        mu = rng.dirichlet(np.ones(m))
        delta = rng.uniform(0, np.sqrt(least))
        d, g, nu = motion(M, mu, delta)
        dD = -np.sum(p[supp] * d[supp] / mu[supp])
        formula = -(delta * p @ g + p @ M @ nu + delta * np.sum(p * g * (M @ nu)))
        worst_id = max(worst_id, abs(dD - formula))
        bound = -delta * (1 - delta / np.sqrt(least)) * np.sum(p * g * g)
        if supp.all():
            worst_bound = max(worst_bound, dD - bound)
        else:
            worst_other = max(worst_other, dD - bound)
        cases += 1
print("1. identity for dD/dt: largest error %.1e over %d cases" % (worst_id, cases))
print("2. dD/dt minus the bound, maximal lottery on all candidates: largest value %.1e" % worst_bound)
print("   the same where some candidate has no weight (not proved): largest value %.1e" % worst_other)

ends = {0.5: [], 0.0: [], -0.5: []}
second = []
found = 0
while found < 20:
    m = int(rng.integers(3, 6))
    M = margins(int(rng.choice([3, 5, 7])), m)
    p = maximal(M)
    supp = p > 1e-9
    if supp.sum() < 3:
        continue
    found += 1
    least = p[supp].min()
    mu0 = rng.dirichlet(np.ones(m))
    D0 = div(p, mu0)
    for delta in ends:
        mu = run(M, mu0, delta * np.sqrt(least), 0.02, 150000)
        ends[delta].append((D0, div(p, mu), np.abs(mu - p).max()))
    if supp.all():
        mu = p * (1 + 0.01 * rng.standard_normal(m))
        mu /= mu.sum()
        g = M @ mu
        S = np.sum(p * g * g)
        for eps, dl in ((0.05, 0.0), (0.05, 0.05), (0.05, 0.025), (0.05, 0.1)):
            d, _, _ = motion(M, mu, dl)
            step = div(p, mu + eps * d) - div(p, mu)
            second.append((eps, dl, step / S))
for delta, rows in ends.items():
    rows = np.array(rows)
    print("3. delta = %+.1f sqrt(least weight): D at the start (mean) %.3f, at the end (mean) %.2e, "
          "largest distance from p at the end %.1e, D grew in %d of %d"
          % (delta, rows[:, 0].mean(), rows[:, 1].mean(), rows[:, 2].max(),
             int((rows[:, 1] > rows[:, 0] + 1e-9).sum()), len(rows)))
second = np.array(second)
for eps, dl in ((0.05, 0.0), (0.05, 0.025), (0.05, 0.05), (0.05, 0.1)):
    r = second[(second[:, 0] == eps) & (second[:, 1] == dl), 2]
    print("4. eps = %.2f, delta = %.3f: step of D over sum p g^2 from %+.5f to %+.5f; "
          "eps^2/2 - eps delta = %+.5f (%d cases)"
          % (eps, dl, r.min(), r.max(), eps * eps / 2 - eps * dl, len(r)))
