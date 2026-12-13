"""Drift of a body whose seats can be passed on.

A seat starts with a uniformly drawn member.  Every holder serves with
probability a and otherwise passes the seat by a rule P.  The final holder
has the distribution pi = a u + (1 - a) pi P (the PageRank vector of
notes/alignment/refusing-takeover.md, Proposition 6).  Members hold views;
the drift D is the total variation distance between the views of the final
holders and the views of the members.

1. D is the largest change of anyone's endowment, the value of the random
   ballot, per unit of the range of their utilities: compared with the
   largest change over all utilities with values 0 and 1 on the views.
2. D <= 1 - a, approached when all pass to one member: there the distance
   between holders and members is (1 - a)(1 - 1/n).
3. No drift among the members exactly when every member is passed, in total,
   as much as one member passes (the columns of P add up to one); no drift
   among the views when seats are passed only within a view.
4. An example: passing in proportion to a fixed standing, for some a.

Used in notes/consent/consent-across-levels.md, Section 5c.
Needs numpy. Run time: seconds.
"""
import itertools
import numpy as np


def final(P, a):
    n = len(P)
    u = np.ones(n) / n
    return a * u @ np.linalg.inv(np.eye(n) - (1 - a) * P)


def views_of(x, view, m):
    return np.array([x[view == b].sum() for b in range(m)])


def main():
    rng = np.random.default_rng(2)
    w1 = w2 = 0.0
    for _ in range(300):
        n, m = int(rng.integers(4, 9)), 3
        view = rng.integers(0, m, size=n)
        P = rng.random((n, n)) ** 3
        P /= P.sum(axis=1, keepdims=True)
        a = rng.uniform(0.05, 0.95)
        pi = final(P, a); u = np.ones(n) / n
        assert abs(pi.sum() - 1) < 1e-10 and np.abs(pi - (a * u + (1 - a) * pi @ P)).max() < 1e-12
        d = views_of(pi, view, m) - views_of(u, view, m)
        D = np.abs(d).sum() / 2
        best = max(d @ np.array(f) for f in itertools.product((0, 1), repeat=m))
        w1 = max(w1, abs(D - best))
        assert D <= np.abs(pi - u).sum() / 2 + 1e-12 <= 1 - a + 1e-12
        w2 = max(w2, np.abs(pi - u).sum() / 2 - (1 - a))
    print("1. drift = largest change of an endowment per unit of range, 300 random cases: difference %.1e" % w1)
    print("2. distance between holders and members at most 1 - a (largest excess %.1e);" % w2)
    for n, a in ((10, 0.5), (100, 0.5), (100, 0.1)):
        P = np.zeros((n, n)); P[:, 0] = 1
        tv = np.abs(final(P, a) - 1 / n).sum() / 2
        assert abs(tv - (1 - a) * (1 - 1 / n)) < 1e-12
        print("   all pass to one member, n = %d, a = %.1f: %.3f" % (n, a, tv))
    worst = 0.0
    for _ in range(100):
        n = 6
        P = sum(c * np.eye(n)[list(p)] for c, p in zip(rng.dirichlet(np.ones(4)), [rng.permutation(n) for _ in range(4)]))
        worst = max(worst, np.abs(final(P, rng.uniform(0.1, 0.9)) - 1 / n).max())
        view = rng.integers(0, 2, size=n)
        Q = rng.random((n, n)) * (view[:, None] == view[None, :])
        Q /= Q.sum(axis=1, keepdims=True)
        pi = final(Q, 0.3)
        worst = max(worst, np.abs(views_of(pi, view, 2) - views_of(np.ones(n) / n, view, 2)).max())
    assert worst < 1e-10
    print("3. columns of P adding up to one: holders distributed as members; passing within views: "
          "views of holders as of members (100 cases each, largest difference %.1e)" % worst)
    n = 30
    standing = np.arange(1, n + 1) ** 2.0
    P = np.tile(standing / standing.sum(), (n, 1))
    row = []
    for a in (0.9, 0.5, 0.1):
        pi = final(P, a)
        row.append("a = %.1f: distance %.2f, the top tenth holds %.2f" % (a, np.abs(pi - 1 / n).sum() / 2, pi[-3:].sum()))
    print("4. thirty members, seats passed in proportion to the square of a standing 1..30: " + "; ".join(row))
    print("all checks passed")


if __name__ == "__main__":
    main()
