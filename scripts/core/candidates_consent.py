"""Consent over the random ballot when the options are a few candidates.

Everything is known. Each of n participants values each of m candidates at
lam * c + (1 - lam) * e, where c is a value common to all, e is her own, both
uniform on [0, 1]; lam is the common share of interests. Welfare is 0 for a
random candidate and 1 for the candidate with the highest total.

1. One-shot consent, 31 participants: the random ballot, and the lottery of
   highest total utility among those that no participant finds worse than the
   random ballot. Also how often the random ballot cannot be improved at all.
2. Sequential variant, 7 participants: every group, if reached, adopts the
   lottery of highest total utility for its members among those none of them
   finds worse than the group's call (the average over removing one member).
   Welfare at the full group, and the share of participants who end below
   their random-ballot value.
3. The maximal lottery in the same electorates: its welfare, and the share of
   participants who are below their random-ballot value under it.

Used in notes/alignment/refusing-takeover.md, Section 5.
Needs numpy and scipy. Run time: under a minute.
"""
import itertools
import sys

import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, "../strategy")
from leader_history import margins, maximal_lottery


def best_acceptable(U, members, reference):
    """Highest total for `members` among lotteries none of them finds worse."""
    m = U.shape[1]
    V = U[members]
    res = linprog(-V.sum(axis=0), A_ub=-V, b_ub=-(V @ reference) + 1e-10,
                  A_eq=[np.ones(m)], b_eq=[1], bounds=[(0, None)] * m)
    return res.x if res.success else reference


def random_ballot(U):
    return np.bincount(np.argmax(U, axis=1), minlength=U.shape[1]) / len(U)


def sequential(U):
    n, m = U.shape
    held = {}
    for i in range(n):
        held[frozenset([i])] = np.eye(m)[np.argmax(U[i])]
    for k in range(2, n + 1):
        for S in map(frozenset, itertools.combinations(range(n), k)):
            call = np.mean([held[S - {j}] for j in S], axis=0)
            held[S] = best_acceptable(U, sorted(S), call)
    return held[frozenset(range(n))]


def draw(rng, n, m, lam):
    return lam * rng.random(m) + (1 - lam) * rng.random((n, m))


def welfare(p, U):
    W = U.sum(axis=0)
    return (p @ W - W.mean()) / (W.max() - W.mean())


def lottery(U):
    n, m = U.shape
    return maximal_lottery(margins([(tuple(np.argsort(-U[i])), 1) for i in range(n)], m))


if __name__ == "__main__":
    shares = (0, 0.25, 0.5, 0.75)
    print("1. one-shot consent, 31 participants, 150 electorates per row")
    print("   m  share  random ballot  consent  maximal lottery"
          "  cannot be improved  below share under the maximal lottery")
    rng = np.random.default_rng(1)
    for m in (3, 5):
        for lam in shares:
            rows = []
            for _ in range(150):
                U = draw(rng, 31, m, lam)
                b = random_ballot(U)
                p = best_acceptable(U, list(range(31)), b)
                q = lottery(U)
                rows.append([welfare(b, U), welfare(p, U), welfare(q, U),
                             float(np.abs(p - b).max() < 1e-6),
                             np.mean(U @ q < U @ b - 1e-9)])
            r = np.mean(rows, axis=0)
            print(f"   {m}  {lam:<5}  {r[0]:.3f}          {r[1]:.3f}    {r[2]:.3f}"
                  f"            {r[3]:.2f}                {r[4]:.2f}")

    print("2. sequential variant, 7 participants, 4 candidates, 60 electorates per row")
    print("   share  random ballot  one-shot  sequential  maximal lottery"
          "  below share: sequential / maximal lottery")
    rng = np.random.default_rng(2)
    for lam in shares:
        rows = []
        for _ in range(60):
            U = draw(rng, 7, 4, lam)
            b = random_ballot(U)
            one = best_acceptable(U, list(range(7)), b)
            seq = sequential(U)
            q = lottery(U)
            rows.append([welfare(b, U), welfare(one, U), welfare(seq, U), welfare(q, U),
                         np.mean(U @ seq < U @ b - 1e-7), np.mean(U @ q < U @ b - 1e-9)])
        r = np.mean(rows, axis=0)
        print(f"   {lam:<5}  {r[0]:.3f}          {r[1]:.3f}     {r[2]:.3f}"
              f"       {r[3]:.3f}            {r[4]:.2f} / {r[5]:.2f}")
