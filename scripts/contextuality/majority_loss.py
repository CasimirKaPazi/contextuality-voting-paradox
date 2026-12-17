"""The loss of a majority relation (How Cycles Compose, Section 4a).

Every comparison of a tournament is claimed with certainty; a whole is an electorate, a lottery over
rankings. Loss = least sum over the pairs of -log of the share of voters who agree (nats).
  1. all tournaments with three to six alternatives, and the tournament of seven in which every two
     have a common superior: the loss, the least loss allowed by the condition on triples alone, and
     the number of cycles of three;
  2. shares for six alternatives that satisfy the condition on every triple and belong to no
     electorate, with their loss.
Run: python3 majority_loss.py   (numpy, scipy; a few minutes)
"""
import itertools
import math
import numpy as np
from scipy.optimize import linprog, minimize


def setting(n):
    P = list(itertools.combinations(range(n), 2))
    R = np.array(list(itertools.permutations(range(n))))      # R[r, x] = place of x
    up = np.array([R[:, a] < R[:, b] for a, b in P], float)   # up[pair, r]
    return P, up


def nearest(E, e, rounds=20000, tol=1e-7):
    """Maximise sum of e log(E p); E has a row for each claimed statement, e its weight."""
    p = np.full(E.shape[1], 1 / E.shape[1])
    tot = e.sum()
    for _ in range(rounds):
        g = E.T @ (e / (E @ p)) / tot
        if math.log(g.max()) * tot < tol:
            break
        p = p * g
    return E @ p, math.log(g.max()) * tot


def triples_only(n, T, P, cyclic=False):
    """Least loss over shares s (of agreement with T) that satisfy the condition on every triple,
    or only on the cycles of three of T."""
    idx = {p: i for i, p in enumerate(P)}
    rows, rhs = [], []
    for a, b, c in itertools.permutations(range(n), 3):
        if a < b and a < c and (not cyclic or T[a][b] and T[b][c] and T[c][a]):   # each cyclic order once
            r, k = np.zeros(len(P)), 2.0
            for x, y in ((a, b), (b, c), (c, a)):
                i = idx[min(x, y), max(x, y)]
                if T[x][y]:
                    r[i] += 1
                else:
                    r[i] -= 1
                    k -= 1
            rows.append(r)
            rhs.append(k)
    if not rows:
        return 0.0
    M, k = np.array(rows), np.array(rhs)
    best = minimize(lambda s: -np.log(s).sum(), np.full(len(P), .5), jac=lambda s: -1 / s,
                    bounds=[(1e-3, 1)] * len(P), method="SLSQP",
                    constraints=[{"type": "ineq", "fun": lambda s: k - M @ s, "jac": lambda s: -M}],
                    options={"maxiter": 500, "ftol": 1e-12})
    assert best.success
    return best.fun


def canonical(n, T):
    return min(tuple(T[p[a]][p[b]] for a in range(n) for b in range(n)) for p in itertools.permutations(range(n)))


def tournaments(n):
    """One from each class, built by adding an alternative."""
    if n == 1:
        return [((0,),)]
    seen = {}
    for T in tournaments(n - 1):
        for bits in itertools.product((0, 1), repeat=n - 1):
            U = [list(T[a]) + [1 - bits[a]] for a in range(n - 1)] + [list(bits) + [0]]
            scores = sorted(map(sum, U))
            c = canonical(n, U)
            seen.setdefault(c, U)
    return [tuple(tuple(c[a * n:(a + 1) * n]) for a in range(n)) for c in sorted(seen)]


def cycles(n, T):
    return [t for t in itertools.combinations(range(n), 3)
            if len({sum(T[x][y] for y in t) for x in t}) == 1]


def strong(n, T):
    M = np.linalg.matrix_power(np.eye(n, dtype=int) + np.array(T), n)
    return bool((M > 0).all())


def solve(n, T, P, up):
    E = np.array([up[i] if T[a][b] else 1 - up[i] for i, (a, b) in enumerate(P)])
    s, gap = nearest(E, np.ones(len(P)))
    return s, gap


if __name__ == "__main__":
    for n in (3, 4, 5, 6):
        P, up = setting(n)
        worst, only, N, out = 0.0, 0.0, 0, {}
        for T in tournaments(n):
            s, gap = solve(n, T, P, up)
            L, t = -np.log(s).sum(), triples_only(n, T, P)
            N += 1
            worst = max(worst, L - gap - t)
            only = max(only, L - gap - triples_only(n, T, P, True))
            if strong(n, T):
                out.setdefault((len(cycles(n, T)), tuple(sorted(map(sum, T)))), []).append(round(float(L), 4))
        print(f"n={n}: {N} tournaments; loss above the bound from triples by at most {worst:.1e}, "
              f"from its cycles of three alone by at most {only:.1e}")
        for key in sorted(out):
            print("   cycles, scores", *key, ":", sorted(out[key]))
    P, up = setting(7)
    T = [[int((b - a) % 7 in (1, 2, 4)) for b in range(7)] for a in range(7)]
    s, gap = solve(7, T, P, up)
    print(f"n=7, 1-2-4: loss {-np.log(s).sum():.4f} (gap {gap:.0e}), shares {s.min():.4f} to {s.max():.4f}, "
          f"from triples {triples_only(7, T, P):.4f}, cycles {len(cycles(7, T))}")

    # Alternatives 0,1,2 = a1,a2,a3 and 3,4,5 = b1,b2,b3. Every voter puts b_j over a_i for i != j,
    # and every other pair is tied.
    n = 6
    P, up = setting(n)
    x = np.full((n, n), .5)
    for i, j in itertools.permutations(range(3), 2):
        x[3 + j, i], x[i, 3 + j] = 1, 0
    top = max(x[a, b] + x[b, c] + x[c, a] for a, b, c in itertools.permutations(range(n), 3))
    e1 = np.array([x[p] for p in P])
    feasible = linprog(np.zeros(up.shape[1]), A_eq=np.vstack([up, np.ones(up.shape[1])]), b_eq=np.append(e1, 1)).status == 0
    E, e = np.vstack([up, 1 - up]), np.concatenate([e1, 1 - e1])
    on = e > 0
    s, gap = nearest(E[on], e[on])
    L = float(np.sum(e[on] * np.log(e[on] / s)))
    print(f"six alternatives, b_j over a_i for i != j, the rest tied: largest sum on a triple {top}, "
          f"electorate exists: {feasible}, loss {L:.4f} (gap {gap:.0e})")
    gone = [linprog(np.zeros(120), A_eq=np.vstack([setting(5)[1], np.ones(120)]),
                    b_eq=np.append([x[q[a], q[b]] for a, b in setting(5)[0]], 1)).status == 0
            for q in itertools.combinations(range(6), 5)]
    print("   an electorate exists for every five of the six:", all(gone))
