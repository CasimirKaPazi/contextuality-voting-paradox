"""The piece of mass near (1/2, 0, 1/2) in the spread counterexample (see spread.py), on a finer set of lotteries:
the grid 1/32, the edge xz near (1/2, 0, 1/2) in steps of 1/1024, and a patch near (1/2, 1/2, 0) in steps of 1/256.
Reports (1) the quantiles of the piece along the edge in units of the spread s, and (2) for the lotteries of the
piece within 3s of the midpoint, the margin of the solution against them split into: all mass on the edge xz;
voter type (1,0,0) comparing with the mass near (1/2, 1/2, 0); and the rest.  The total is 0 there; if the rest is
constant, the first two terms alone fix the shape of the piece (*Maximal Lottery-Lotteries*, Section 7, item 6).
Run: python3 spread_local.py   (about ten minutes)"""
import sys
import numpy as np
from scipy.special import erf
sys.path.insert(0, ".")
from spread import margin, solve, grid

U = np.array([(1, 0, 0), (1, 0, 1), (0, 1, .5), (0, 0, 1)], float); W = np.array([10, 10, 10, 1.])
edge_pts = np.array([(.5 - t / 1024, 0, .5 + t / 1024) for t in range(-160, 161)])
patch = np.array([(.5 + i / 256, .5 - i / 256 - j / 256, j / 256) for i in range(-14, 15) for j in range(15) if .5 - i / 256 - j / 256 >= 0])
S = np.unique(np.round(np.vstack([grid(32), edge_pts, patch]), 10), axis=0)
on_edge = np.abs(S[:, 1]) < 1e-12
near_p = on_edge & (np.abs(S[:, 2] - .5) <= 0.16)
near_c = (np.abs(S[:, 0] - .5) <= 0.06) & (S[:, 2] <= 0.06)
print(len(S), "lotteries")

for s in (0.05, 0.025, 0.0125):
    mu, _ = solve(margin(U, W, S, S, s))
    w = mu[near_p] / mu[near_p].sum(); tau = S[near_p, 2] - .5; o = np.argsort(tau); cdf = np.cumsum(w[o])
    quant = [tau[o][np.searchsorted(cdf, x)] / s for x in (.05, .25, .5, .75, .95)]
    print(f"s = {s}: mass at z {mu[np.abs(S[:, 2] - 1) < 1e-9].sum():.3f}, near (1/2,0,1/2) {mu[near_p].sum():.3f}, near (1/2,1/2,0) {mu[near_c].sum():.3f}")
    print("   quantiles 5, 25, 50, 75, 95 % of the piece, share of z minus 1/2, in units of s:", " ".join(f"{x:+.2f}" for x in quant))

    def per_voter(A, part):
        D = S[part] - A; nrm = np.linalg.norm(D, axis=1); ok = nrm > 1e-12
        return np.array([(mu[part][ok] * erf((D[ok] @ u) / (np.sqrt(2) * s * nrm[ok]))).sum() * wt for u, wt in zip(U, W)]) / W.sum()
    rows = []
    for A in S[near_p & (np.abs(S[:, 2] - .5) <= 3 * s) & (mu > 1e-6)]:
        total = per_voter(A, np.ones(len(S), bool)).sum(); e = per_voter(A, on_edge).sum(); c = per_voter(A, near_c)[0]
        rows.append((total, e, c, total - e - c))
    r = np.array(rows)
    print(f"   on {len(r)} lotteries of the piece: total margin within {np.abs(r[:, 0]).max():.0e} of 0; edge term from {r[:, 1].min():+.4f} to {r[:, 1].max():+.4f}; "
          f"term of voter type (1,0,0) against the mass near (1/2,1/2,0) from {r[:, 2].min():+.4f} to {r[:, 2].max():+.4f}; rest from {r[:, 3].min():+.5f} to {r[:, 3].max():+.5f}", flush=True)
