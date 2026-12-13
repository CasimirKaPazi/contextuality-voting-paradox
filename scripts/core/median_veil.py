"""Private ideals on a line: lotteries over order statistics, judged before the others' ideals are known.

n members have ideals on a line, drawn independently from a prior, and loss equal to the distance
from the ideal. A rank rule draws a rank j with fixed probabilities w_j and enacts the j-th
smallest ideal. Every rank rule is strategy-proof. The random ballot is the rank rule with uniform
weights; the median puts all weight on the middle rank and minimises the total loss.

Each member knows only its own ideal p. d_j(p) is its expected loss when the j-th smallest ideal
is enacted.

Part 1, uniform prior: d_j(p) by the closed form (given b of the others below p, the loss is
        p (b + 1 - j)/(b + 1) for j <= b and (1 - p)(j - b - 1)/(n - b) for j > b + 1) against
        simulation; d_j(p) is convex in j; the median is weakly better than the random ballot
        for every type, with equality only at the two ends.
Part 2, other priors, by simulation: the least and largest type that weakly prefers the median to
        the random ballot. With more mass in the middle than the uniform prior has, types in
        the tails prefer the random ballot.
Part 3, uniform prior: expected loss of a member under the random ballot, the median, and the
        mean of the ideals (the agreement under complete information).
Used in notes/consent/core-connection.md, Section 3h. Needs numpy, scipy. Under a minute.
"""
import numpy as np
from scipy.stats import binom

rng = np.random.default_rng(11)


def d_uniform(n, p):
    """d_j(p), j = 1..n, for the uniform prior on [0, 1]."""
    d = np.zeros(n)
    for b in range(n):
        j = np.arange(1, n + 1)
        v = np.where(j <= b, p * (b + 1 - j) / (b + 1), (1 - p) * (j - b - 1) / (n - b))
        d += binom.pmf(b, n - 1, p) * v
    return d


def d_sim(n, p, draw, N=200000):
    Y = draw((N, n - 1))
    X = np.sort(np.concatenate([np.full((N, 1), p), Y], axis=1), axis=1)
    return np.abs(X - p).mean(0)


def main():
    worst = 0; convex = True; better = True; strict = True
    for n in (3, 5, 7, 9):
        for p in np.linspace(0, 1, 21):
            d = d_uniform(n, p)
            if n <= 5 and p in (0.0, 0.25, 0.5):
                worst = max(worst, np.abs(d - d_sim(n, p, rng.random)).max())
            convex &= bool((np.diff(d, 2) >= -1e-12).all())
            gap = d.mean() - d[n // 2]
            better &= gap >= -1e-12
            strict &= (gap > 1e-9) == (0 < p < 1)
    print(f"Part 1: closed form against simulation, largest difference {worst:.4f}; convex in the rank: {convex}; "
          f"median weakly better for every type: {better}; equality exactly at the two ends: {strict}")
    priors = {
        "uniform": rng.random,
        "triangular, peak in the middle": lambda s: rng.triangular(0, 0.5, 1, s),
        "beta(2, 2)": lambda s: rng.beta(2, 2, s),
        "beta(1/2, 1/2), mass at the ends": lambda s: rng.beta(0.5, 0.5, s),
        "two groups at 0.2 and 0.8": lambda s: np.where(rng.random(s) < 0.5, 0.2, 0.8) + rng.normal(0, 0.05, s),
    }
    print("Part 2: types (from 0 to 1 in steps of 0.05) that weakly prefer the median to the random ballot")
    for name, draw in priors.items():
        for n in (3, 5):
            ok = []
            for p in np.linspace(0, 1, 21):
                d = d_sim(n, p, draw, 100000)
                ok.append(d[n // 2] <= d.mean() + 2e-3)
            ps = np.linspace(0, 1, 21)[np.array(ok)]
            print(f"  {name:34s} n = {n}: " + ("all" if all(ok) else f"{ps.min():.2f} to {ps.max():.2f}" if len(ps) else "none"))
    for n in (3, 5):
        P = np.sort(rng.random((400000, n)), axis=1)
        rb = np.abs(P[:, :, None] - P[:, None, :]).mean()
        med = np.abs(P - P[:, [n // 2]]).mean()
        mean = np.abs(P - P.mean(1, keepdims=True)).mean()
        print(f"Part 3: n = {n}, expected loss of a member: random ballot {rb:.4f}, median {med:.4f}, mean of the ideals {mean:.4f}")


if __name__ == "__main__":
    main()
