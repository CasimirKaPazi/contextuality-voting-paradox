"""What a threat and a believed lie can do in the one-shot call game on a line.

Members have ideals p on a line and loss |x - p|^power. The fallback is the random ballot: a
uniformly drawn member enacts a point. A uniformly drawn proposer offers the lottery that is best
for itself among those every member weakly prefers to the fallback (CORE and the Formal Results,
Section 3g), and it is enacted.

Three cases for the member i with the rightmost ideal, with xhat beyond that ideal:
  truth       everyone would enact their ideal;
  commitment  i is bound to enact xhat if drawn, and everyone knows it (a threat);
  lie         the others believe i would enact xhat, but i would enact its ideal.
In each case every member judges a proposal by its own true utility against the fallback as that
member sees it.

Part 1 (power 1): the means of the lotteries all members accept, among lotteries between the
        extreme ideals, fill exactly {mu}, [mu - d, mu + d] and [mu, mu + d], with mu the mean of
        the ideals and d = (xhat - p_i)/n, cut off at the extreme ideals.
Part 2: the gain of i from a commitment and from a believed lie, over random instances.
Part 3: declarations that bind, squared distance: with probability eps the fallback is carried
        out with the declared points, otherwise the mean of the declarations is enacted. Best
        replies converge to the ideals stretched about their mean by 1/eps; the agreement is the
        true mean, and everyone's expected loss exceeds that of the plain random ballot.
Used in notes/consent/core-connection.md, Section 3h. Needs numpy, scipy. About a minute.
"""
import numpy as np
from scipy.optimize import linprog

X = np.linspace(0, 1, 201)


def play(p, seen, power):
    """seen[m]: the points member m expects the drawn member to enact. Returns the members'
    expected true utilities, and the least and largest mean of an acceptable lottery."""
    n = len(p)
    U = -np.abs(p[:, None] - X[None, :])**power
    fb = np.array([-np.mean(np.abs(p[m] - seen[m])**power) for m in range(n)])
    tot = np.zeros(len(X))
    for k in range(n):
        r = linprog(-U[k], A_ub=-U, b_ub=-fb + 1e-12, A_eq=np.ones((1, len(X))), b_eq=[1], bounds=(0, 1), method="highs")
        tot += r.x / n
    inside = (X >= p.min() - 1e-12) & (X <= p.max() + 1e-12)
    ends = []
    for sign in (1, -1):
        r = linprog(sign * X[inside], A_ub=-U[:, inside], b_ub=-fb + 1e-12, A_eq=np.ones((1, inside.sum())),
                    b_eq=[1], bounds=(0, 1), method="highs")
        ends.append(sign * r.fun)
    return U @ tot, ends


def instance(rng):
    n = int(rng.integers(3, 7))
    p = np.sort(np.round(rng.uniform(0.2, 0.6, n) * 200) / 200)
    xhat = np.round(min(1.0, p[-1] + rng.uniform(0.05, 0.4)) * 200) / 200
    truth = np.tile(p, (n, 1))
    pts = p.copy(); pts[-1] = xhat
    commit = np.tile(pts, (n, 1))
    lie = commit.copy(); lie[-1] = p
    return p, xhat, truth, commit, lie


def main():
    rng = np.random.default_rng(3)
    worst = 0
    gains = {1: [], 2: []}
    for _ in range(200):
        p, xhat, truth, commit, lie = instance(rng)
        n = len(p); mu = p.mean(); d = (xhat - p[-1]) / n
        for power in (1, 2):
            u0, e0 = play(p, truth, power); u1, e1 = play(p, commit, power); u2, e2 = play(p, lie, power)
            gains[power].append((u1[-1] - u0[-1], u2[-1] - u0[-1], d,
                                 (u1[:-1] - u0[:-1]).mean(), (u2[:-1] - u0[:-1]).mean()))
            if power == 1:
                lo, hi = max(mu - d, p.min()), min(mu + d, p.max())
                worst = max(worst, abs(e0[0] - mu), abs(e0[1] - mu), abs(e1[0] - lo), abs(e1[1] - hi),
                            abs(e2[0] - mu), abs(e2[1] - hi))
    print(f"Part 1: largest deviation of the ends of the acceptable means from {{mu}}, [mu - d, mu + d], [mu, mu + d]: {worst:.1e}")
    for power in (1, 2):
        g = np.array(gains[power])
        print(f"Part 2, loss = distance^{power}: commitment gains in {np.mean(g[:, 0] > 1e-9):.2f} of cases and loses in "
              f"{np.mean(g[:, 0] < -1e-9):.2f}, mean gain {g[:, 0].mean():+.4f}; a believed lie gains in "
              f"{np.mean(g[:, 1] > 1e-9):.2f} and loses in {np.mean(g[:, 1] < -1e-9):.2f}, mean gain {g[:, 1].mean():+.4f}; "
              f"mean d {g[:, 2].mean():.4f}; mean change for another member: {g[:, 3].mean():+.4f} and {g[:, 4].mean():+.4f}")
    worst = 0; worse_than_ballot = True
    for _ in range(200):
        n = int(rng.integers(3, 8)); p = rng.uniform(0, 1, n); eps = rng.uniform(0.1, 0.9)
        x = p.copy()
        for _ in range(2000):   # best replies, one member at a time
            for i in range(n):
                rest = x.sum() - x[i]
                # minimise (1 - eps)(m - p_i)^2 + eps (x_i - p_i)^2 / n with m = (rest + x_i)/n
                x[i] = ((1 - eps) * (p[i] - rest / n) / n + eps * p[i] / n) / ((1 - eps) / n**2 + eps / n)
        mu = p.mean()
        worst = max(worst, np.abs(x - (mu + (p - mu) / eps)).max())
        loss = (1 - eps) * (x.mean() - p)**2 + eps * np.mean((x[None, :] - p[:, None])**2, axis=1)
        ballot = np.mean((p[None, :] - p[:, None])**2, axis=1)
        worse_than_ballot &= bool((loss >= ballot - 1e-9).all())
    print(f"Part 3: largest distance of the equilibrium declarations from mu + (p - mu)/eps: {worst:.1e}; "
          f"everyone at least as badly off as under the random ballot: {worse_than_ballot}")


if __name__ == "__main__":
    main()
