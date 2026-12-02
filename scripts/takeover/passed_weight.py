"""Weight that is passed on: seats under delegation, and named credibility.

A walk starts at a member, and at each step the current holder either keeps
the weight (with probability keep[i]) or passes it on according to a row of
the matrix P. The weight a member ends with is the probability that the walk
stops there.

1. Seats. Start uniform. If every holder keeps with the same probability a,
   the final distribution equals the PageRank vector of P with damping 1 - a
   and uniform restart (compared with power iteration on random examples).
2. Rings. Start at one observer. A set R of members who pass only among
   themselves ends with exactly the probability that the walk ever enters R.
   Rewiring inside R, or adding members to R, does not change that total.

3. Seats when nobody receives a seat twice (a chain of distinct people, as
   in the delegation rules of the CORE paper): the holder passes only to
   members not yet in the chain, and serves if there is no such member. Exact
   distribution for one seat by recursion over chains, compared with 1.

Used in notes/alignment/refusing-takeover.md, Section 6.
Needs numpy. Run time: seconds.
"""
import numpy as np


def final_weight(start, keep, P):
    """Distribution of where the walk stops: start (I - Q)^-1 diag(keep)."""
    Q = (1 - keep)[:, None] * P
    return np.linalg.solve((np.eye(len(keep)) - Q).T, start) * keep


def pagerank(P, damping, iterations=2000):
    n = len(P)
    r = np.full(n, 1 / n)
    for _ in range(iterations):
        r = (1 - damping) / n + damping * (r @ P)
    return r


def distinct_chain(a, P):
    """Final holder of one seat, uniform start, when chains do not repeat."""
    n = len(P)
    out = np.zeros(n)

    def go(i, seen, pr):
        free = [j for j in range(n) if j not in seen and P[i, j] > 0]
        if not free:
            out[i] += pr
            return
        out[i] += pr * a
        total = sum(P[i, j] for j in free)
        for j in free:
            go(j, seen | {j}, pr * (1 - a) * P[i, j] / total)

    for i in range(n):
        go(i, {i}, 1 / n)
    return out


def random_passing(n, rng):
    P = rng.random((n, n)) * (rng.random((n, n)) < 0.4)
    np.fill_diagonal(P, 0)
    for i in range(n):
        if P[i].sum() == 0:
            P[i, (i + 1) % n] = 1
    return P / P.sum(axis=1, keepdims=True)


if __name__ == "__main__":
    rng = np.random.default_rng(0)
    print("1. seats against PageRank: largest difference")
    for n, a in ((6, 0.5), (20, 0.3), (50, 0.15)):
        P = random_passing(n, rng)
        s = final_weight(np.full(n, 1 / n), np.full(n, a), P)
        print(f"   n={n} keep={a}: {np.abs(s - pagerank(P, 1 - a)).max():.2e}"
              f"   (total {s.sum():.6f})")

    print("2. a ring seen from observer 0")
    n, a = 8, 0.4
    ring = [5, 6, 7]
    P = random_passing(n, rng)
    for i in ring:                       # the ring passes only inside itself
        P[i] = 0
        P[i, ring] = 1
        P[i, i] = 0
        P[i] /= P[i].sum()
    start = np.zeros(n); start[0] = 1
    keep = np.full(n, a)
    w = final_weight(start, keep, P)
    absorbed = keep.copy(); absorbed[ring] = 1       # stop on entering
    enter = final_weight(start, absorbed, P)[ring].sum()
    print(f"   weight of the ring {w[ring].sum():.6f},"
          f" chance of entering it {enter:.6f}")
    P2 = P.copy()                         # rewire inside the ring
    P2[5] = 0; P2[5, 6] = 1
    P2[6] = 0; P2[6, 5] = 1
    print(f"   after rewiring inside     {final_weight(start, keep, P2)[ring].sum():.6f}")
    m = n + 4                             # four new members inside the ring
    P3 = np.zeros((m, m)); P3[:n, :n] = P
    for i in ring + list(range(n, m)):
        P3[i] = 0
        P3[i, ring + list(range(n, m))] = 1
        P3[i, i] = 0
        P3[i] /= P3[i].sum()
    start3 = np.zeros(m); start3[0] = 1
    w3 = final_weight(start3, np.full(m, a), P3)
    print(f"   after adding four members {w3[ring + list(range(n, m))].sum():.6f}")

    print("3. chains of distinct people against PageRank: largest difference")
    for n, a in ((6, 0.5), (8, 0.3), (9, 0.15)):
        P = random_passing(n, rng)
        d = distinct_chain(a, P)
        r = pagerank(P, 1 - a)
        print(f"   n={n} keep={a}: {np.abs(d - r).max():.3f}"
              f"   (largest share {d.max():.3f} against {r.max():.3f})")
