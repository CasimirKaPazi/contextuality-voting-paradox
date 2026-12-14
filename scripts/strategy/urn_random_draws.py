"""An urn with a random number of draws (An Urn with K Draws, Proposition 3).

K names are given, K drawn from a distribution rho that the namers know; a voter drawn at
random takes her favourite among the names, and equal names share.  W_a(p) is the chance of
winning for one who names a when the other K - 1 names are drawn from p.

Checked here on random profiles:

1.  sum_a p_a W_a(p) = E[1/K] for every lottery p.
2.  A symmetric equilibrium, W_a(p) <= E[1/K] for every a, is found by the mean motion of
    the urn, and D = K - 1 draws from it satisfy the inequality of a random-size stable
    lottery: for every a, the expected share of voters who prefer a to each of D draws is
    at most E[1/(D + 1)].
3.  The urn in which a voter is shown K draws with chances pi(K) rests there when
    rho(K) is proportional to K pi(K).

The distribution used is that of Shah (2026): D = 1, 2, 32 with chances 19/73, 35/146, 1/2.

Needs numpy.  Takes about a second.
"""
import numpy as np

KS = np.array([2, 3, 33])
RHO = np.array([19 / 73, 35 / 146, 1 / 2])


def tails(p, prof):
    """For each voter and alternative, the weight under p of what she ranks below it."""
    m = len(p)
    out = np.zeros((len(prof), m))
    for i, r in enumerate(prof):
        tail = 0.0
        for j in range(m - 1, -1, -1):
            out[i, r[j]] = tail
            tail += p[r[j]]
    return out


def W(p, prof, K):
    w = tails(p, prof)
    safe = np.maximum(p, 1e-300)
    win = np.where(p > 1e-14, ((w + p) ** K - w ** K) / (K * safe), w ** (K - 1))
    return win.mean(axis=0)


def F(p, prof, K):
    w = tails(p, prof)
    return ((w + p) ** K - w ** K).mean(axis=0)


def alone(p, prof, D):
    return (tails(p, prof) ** D).mean(axis=0)


def main():
    rng = np.random.default_rng(0)
    target = float((RHO / KS).sum())
    pi = RHO / KS
    pi /= pi.sum()
    worst_identity = worst_eq = worst_urn = 0.0
    worst_stable = -1.0
    profiles = 40
    for _ in range(profiles):
        m = int(rng.choice([3, 4, 5]))
        n = int(rng.choice([5, 7, 9]))
        prof = [tuple(rng.permutation(m)) for _ in range(n)]
        q = rng.dirichlet(np.ones(m))
        worst_identity = max(worst_identity, abs(q @ sum(r * W(q, prof, K) for r, K in zip(RHO, KS)) - target))
        p = np.ones(m) / m
        for step in range(60000):
            w = sum(r * W(p, prof, K) for r, K in zip(RHO, KS))
            p = p * (1 + 0.5 * (w - target) / target)
            p /= p.sum()
            if step % 200 == 0 and (w - target).max() < 1e-9:
                break
        w = sum(r * W(p, prof, K) for r, K in zip(RHO, KS))
        worst_eq = max(worst_eq, (w - target).max())
        share = sum(r * alone(p, prof, K - 1) for r, K in zip(RHO, KS))
        worst_stable = max(worst_stable, (share - target).max())
        moved = sum(c * F(p, prof, K) for c, K in zip(pi, KS)) - p
        worst_urn = max(worst_urn, np.abs(moved).max())
    print(f"{profiles} profiles, K = {[int(k) for k in KS]} with chances {np.round(RHO, 4)}; E[1/K] = {target:.5f}")
    print(f"1. largest error of the identity sum_a p_a W_a(p) = E[1/K]: {worst_identity:.1e}")
    print(f"2. at the resting point, largest W_a - E[1/K]: {worst_eq:.1e}")
    print(f"   largest (share preferring a to D draws) - E[1/(D+1)]: {worst_stable:.1e}")
    print(f"3. chances with which the voter is shown 2, 3, 33 draws: {np.round(pi, 3)}; "
          f"largest mean motion of that urn at the resting point: {worst_urn:.1e}")


if __name__ == "__main__":
    main()
