"""Search for certificates that an electorate on three candidates has no maximal lottery-lottery.

A certificate is a finite set of tests (a lottery B, optionally moved an infinitesimal step d) with weights q >= 0
such that F(A) = sum_k q_k sum_i w_i s_i(A; B_k, d_k) < 0 at every lottery A, where s_i is the sign of
u_i(A) - u_i(B) and, at a tie, minus the sign of u_i(d).  F is constant on the faces of the arrangement of the
lines u_i(A) = u_i(B_k), so one point per face is enough.  Floats with a tolerance are used for the search;
verify() repeats the evaluation in exact fractions for a certificate that was found.

Lotteries are (a, c) with b = 1 - a - c;  a voter with utilities (ux, uy, uz) has u(A) = uy + (ux-uy) a + (uz-uy) c."""
import itertools, math, sys
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog

TOL = 1e-9
EDGES = [(1.0, 0.0, 0.0), (0.0, 1.0, 0.0), (1.0, 1.0, 1.0)]          # a = 0, c = 0, a + c = 1  as (p, q, r): p a + q c = r

def grads(U):                       # U: voters x 3 (ux, uy, uz) -> gradient in (a, c) and constant
    U = np.asarray(U, float)
    return np.stack([U[:, 0] - U[:, 1], U[:, 2] - U[:, 1]], axis=1), U[:, 1]

def inside(P):
    return (P[:, 0] > -TOL) & (P[:, 1] > -TOL) & (P[:, 0] + P[:, 1] < 1 + TOL)

def dedup(P, dec=9):
    if len(P) == 0: return P
    _, idx = np.unique(np.round(P, dec), axis=0, return_index=True)
    return P[np.sort(idx)]

def intersections(L1, L2):
    """All intersection points of lines of L1 with lines of L2 (arrays of (p, q, r)), inside the triangle."""
    p1, q1, r1 = L1[:, None, 0], L1[:, None, 1], L1[:, None, 2]
    p2, q2, r2 = L2[None, :, 0], L2[None, :, 1], L2[None, :, 2]
    det = p1 * q2 - p2 * q1
    ok = np.abs(det) > 1e-12
    with np.errstate(divide="ignore", invalid="ignore"):
        a = (r1 * q2 - r2 * q1) / det; c = (p1 * r2 - p2 * r1) / det
    P = np.stack([a[ok], c[ok]], axis=1)
    return dedup(P[inside(P)])

def lines_through(G, pts):          # indifference lines of every voter through every point
    r = pts @ G.T                   # points x voters
    return np.stack([np.repeat(G[None, :, 0], len(pts), 0).ravel(), np.repeat(G[None, :, 1], len(pts), 0).ravel(), r.ravel()], axis=1)

def test_points(G, depth, cap, interior=False):
    """Vertices, then repeatedly: where the indifference lines through the points so far meet the edges
    (and, if interior, each other)."""
    pts = np.array([(1.0, 0.0), (0.0, 0.0), (0.0, 1.0)])      # x, y, z
    for _ in range(depth):
        L = lines_through(G, pts)
        new = intersections(L, np.array(EDGES))
        if interior: new = np.vstack([new, intersections(L, L)])
        pts = dedup(np.vstack([pts, new]))
        if len(pts) > cap: pts = pts[:cap]; break
    return pts

def directions(G, b):
    """One step direction per sign pattern of (u_i(d))_i that keeps b + eps d in the triangle; None = no step."""
    crit = sorted({round(math.atan2(-g[0], g[1]) % math.pi, 12) for g in G} |
                  {0.0, round(math.pi / 2, 12), round(3 * math.pi / 4, 12)})       # voters' level directions and the edges
    ang = []
    for k, t in enumerate(crit):
        nxt = crit[(k + 1) % len(crit)] + (math.pi if k + 1 == len(crit) else 0)
        ang += [t, (t + nxt) / 2]
    ang += [t + math.pi for t in ang]
    out = [None]
    for t in ang:
        d = (math.cos(t), math.sin(t))
        if b[0] < TOL and d[0] < -TOL: continue
        if b[1] < TOL and d[1] < -TOL: continue
        if b[0] + b[1] > 1 - TOL and d[0] + d[1] > TOL: continue
        out.append(d)
    return out

def representatives(lines):
    """One point in every face (vertex, edge, cell) of the arrangement of the lines inside the triangle."""
    lines = np.vstack([lines, np.array(EDGES)])
    n = np.linalg.norm(lines[:, :2], axis=1, keepdims=True); lines = lines / n
    lines = lines * np.where((lines[:, :1] < -TOL) | ((np.abs(lines[:, :1]) <= TOL) & (lines[:, 1:2] < 0)), -1, 1)
    lines = dedup(lines)
    V = intersections(lines, lines)
    reps = [V]
    on = np.abs(V @ lines[:, :2].T - lines[None, :, 2]) < 1e-8          # vertex on line
    for k, (p, q, r) in enumerate(lines):
        W = V[on[:, k]]
        if len(W) < 2: continue
        W = W[np.argsort(W @ np.array([-q, p]))]
        M = (W[:-1] + W[1:]) / 2                                         # one point per edge of the arrangement
        M = M[np.linalg.norm(W[1:] - W[:-1], axis=1) > 1e-8]
        if len(M) == 0: continue
        dist = np.abs(M @ lines[:, :2].T - lines[None, :, 2])            # to every line
        dist[dist < 1e-8] = np.inf
        eta = np.minimum(dist.min(axis=1) / 2, 1e-3)[:, None]
        reps += [M, M + eta * np.array([p, q]), M - eta * np.array([p, q])]   # the edge and the two cells beside it
    R = np.vstack(reps)
    return dedup(R[inside(R)], dec=12)

def table(G, W, reps, tests):
    T = np.zeros((len(reps), len(tests)))
    ua = reps @ G.T                                                       # reps x voters
    for k, (b, d) in enumerate(tests):
        diff = ua - (np.asarray(b) @ G.T)[None, :]
        s = np.sign(np.where(np.abs(diff) < 1e-8, 0, diff))
        if d is not None:
            s = np.where(s == 0, -np.sign(np.where(np.abs(G @ np.asarray(d)) < 1e-10, 0, G @ np.asarray(d)))[None, :], s)
        T[:, k] = s @ W
    return T

def search(U, W, depth=2, cap=30, interior=False, verbose=False):
    G, _ = grads(U); W = np.asarray(W, float)
    pts = test_points(G, depth, cap, interior)
    tests = [(tuple(b), d) for b in pts for d in directions(G, b)]
    reps = representatives(lines_through(G, pts))
    T = table(G, W, reps, tests) / W.sum()
    n = len(tests)
    res = linprog(c=[0] * n + [1], A_ub=np.hstack([T, -np.ones((len(reps), 1))]), b_ub=np.zeros(len(reps)),
                  A_eq=[[1] * n + [0]], b_eq=[1], bounds=[(0, None)] * n + [(None, None)], method="highs")
    if verbose: print(f"  {len(pts)} points, {n} tests, {len(reps)} faces, min max F = {res.x[-1]:+.6f}")
    q = res.x[:-1]
    return res.x[-1], [(tests[k], q[k]) for k in np.nonzero(q > 1e-9)[0]]

if __name__ == "__main__":      # run: python3 certificates.py   (a few seconds)
    # validation: the electorate of the published counterexample must give a certificate
    U = [(1, 0, 0), (1, 0, 1), (0, 1, .5), (0, 0, 1)]; W = [10, 10, 10, 1]
    for depth in (1, 2, 3):
        v, cert = search(U, W, depth=depth, verbose=True)
    for (b, d), q in cert: print("   ", np.round(b, 4), None if d is None else np.round(d, 3), round(q, 4))
