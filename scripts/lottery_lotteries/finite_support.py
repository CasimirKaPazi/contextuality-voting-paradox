"""Search for a finitely supported maximal lottery-lottery.
For a lottery-lottery mu supported on a finite set P, the margin of mu against a lottery B is constant on the
faces of the arrangement of the indifference lines through the points of P.  So mu is maximal exactly when the
margin is >= 0 at one point of every face: a finite check.  The search maximises the least margin by a linear
programme; value 0 means a maximal lottery-lottery was found, up to the tolerance of floating point (not confirmed in
exact arithmetic).  Where none is found, the certificate search of certificates.py is run.
Run: python3 finite_support.py SEED COUNT   (default 1 40; about a minute)"""
import sys, random
import numpy as np
from scipy.optimize import linprog
sys.path.insert(0, ".")
from certificates import grads, test_points, representatives, lines_through, search

def support_search(U, W, depth=2, cap=30, interior=False):
    G, _ = grads(U); W = np.asarray(W, float)
    P = test_points(G, depth, cap, interior)
    B = representatives(lines_through(G, P))
    diff = (P @ G.T)[:, None, :] - (B @ G.T)[None, :, :]                 # P x B x voters
    M = (np.sign(np.where(np.abs(diff) < 1e-8, 0, diff)) @ W) / W.sum()  # margin of the point of P against the face of B
    k = len(P)
    res = linprog(c=[0] * k + [-1], A_ub=np.hstack([-M.T, np.ones((len(B), 1))]), b_ub=np.zeros(len(B)),
                  A_eq=[[1] * k + [0]], b_eq=[1], bounds=[(0, None)] * k + [(None, None)], method="highs")
    mu = res.x[:k]
    return res.x[-1], [(tuple(np.round(P[i], 6)), round(float(mu[i]), 6)) for i in np.nonzero(mu > 1e-9)[0]], len(P), len(B)

if __name__ == "__main__":
    U = [(1, 0, 0), (1, 0, 1), (0, 1, .5), (0, 0, 1)]; W = [10, 10, 10, 1]
    for depth in (1, 2, 3):
        v, mu, k, f = support_search(U, W, depth=depth, interior=(depth < 3), cap=60)
        print(f"counterexample electorate, depth {depth}: {k} points, {f} faces, best least margin {v:+.6f}")
    from electorates import electorate
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1); stats = {"exists": 0, "certificate": 0, "undecided": 0}
    for t in range(int(sys.argv[2]) if len(sys.argv) > 2 else 40):
        U, W = electorate(rng, rng.choice((3, 4, 4, 5)))
        out = "undecided"; info = ""
        for depth, interior, cap in ((1, False, 30), (2, False, 40), (2, True, 60), (3, False, 60)):
            v, mu, k, f = support_search(U, W, depth, cap, interior)
            if v > -1e-9: out = "exists"; info = f"support {len(mu)} of {k} points (depth {depth}{', interior' if interior else ''})"; break
        if out == "undecided":
            c, cert = search(U, W, depth=3, cap=40)
            if c < -1e-7: out = "certificate"
            info = f"best least margin {v:+.5f}; certificate search {c:+.6f}"
        stats[out] += 1
        print(t, len(U), out, info, flush=True)
    print(stats)
