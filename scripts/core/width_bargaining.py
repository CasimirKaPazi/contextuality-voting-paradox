"""Agreement as a function of how tightly positions are held (outcomes on a line and in the plane).

Each participant j has an ideal p_j and a width s_j, with utility u_j(x) = exp(-|x - p_j|^2 / (2 s_j^2)).
Two lotteries are computed for each choice of widths, both maximising a Nash product sum_j log(E u_j - d_j):
  zero:  d_j = 0. This is the reproduction distribution of rate-distortion theory at that width
         (deterministic annealing). Nobody can refuse.
  endowment:  d_j = the value of the random ballot to j (the endowment), as in CORE's one-shot variant,
         where every participant can refuse and receive the random ballot. Participants who cannot
         gain at all are held at their endowment and left out of the product.
Part 1: line, one common width. First the width below which the mean alone stops being the zero
        lottery (Proposition 3 of the note), then the sweep. Support, mean, who falls below the endowment, and two tests in the
        convex order, each reported as residual / distance of the means (the residual cannot be smaller
        than that distance): is the lottery less risky than the random ballot (safe in the sense of
        notes/consent/core-connection.md, Section 3f), and is the lottery at the next wider width less risky than
        this one (do the lotteries form a chain as the width shrinks). Before the sweep, the width at
        which each cluster is predicted to split (the root of its variance).
Part 2: line, mixed widths. (a) Two participants over a table of widths. (b) Six participants in six
        patterns. (c) Two participants of true width 2: the value to each when the first states a narrower one.
Part 3: plane, one common width. (a) Seven participants in clusters. (b) An equilateral triangle.
        (c) The triangle near its split on a finer grid: number of support points.
Used in notes/consent/agreement-and-width.md.
Run: python3 width_bargaining.py [1] [2] [3]   (needs numpy, scipy; a few seconds per part)
"""
import numpy as np
from scipy.optimize import linprog, minimize, minimize_scalar

def utilities(P, s, X):
    P = np.atleast_2d(P.T).T if P.ndim == 1 else P
    X = np.atleast_2d(X.T).T if X.ndim == 1 else X
    d2 = ((P[:, None, :] - X[None, :, :]) ** 2).sum(-1)
    return np.exp(-d2 / (2 * np.asarray(s, float)[:, None] ** 2))

def single_point_width(P, grid=4000, rays=720):
    """Smallest width at which the mean alone is the zero lottery: the root of the smallest v with
    mean_j exp(y.(p_j - mean)) <= exp(v |y|^2 / 2) for all y (the optimal sub-Gaussian variance proxy)."""
    P = P.reshape(len(P), -1); Z = P - P.mean(0); dim = Z.shape[1]
    span = np.abs(Z).max()
    dirs = np.array([[1.0], [-1.0]]) if dim == 1 else np.array([(np.cos(a), np.sin(a)) for a in np.linspace(0, 2 * np.pi, rays, endpoint=False)])
    best = 0.0
    for r in np.linspace(1e-3, 60 / span, grid):
        m = np.log(np.exp(r * dirs @ Z.T).mean(1))
        best = max(best, (2 * m / r ** 2).max())
    return np.sqrt(best)

def nash(U, d, tol=1e-7, iters=300):
    """Maximise sum_j log(U q - d)_j over lotteries q. Returns q, the participants who gain, the gap."""
    n, K = U.shape
    B = U - d[:, None]
    one = np.ones((1, K))
    if np.all(d == 0):
        plus = list(range(n))
    else:
        plus = []
        for j in range(n):
            r = linprog(-B[j], A_ub=-B, b_ub=np.zeros(n), A_eq=one, b_eq=[1], bounds=(0, 1), method="highs")
            if -r.fun > 1e-6: plus.append(j)
    zero = [j for j in range(n) if j not in plus]
    if not plus: return None, plus, 0.0
    Bp, Bz = B[plus], B[zero]
    # strictly feasible start: largest equal gain
    c = np.zeros(K + 1); c[-1] = -1
    A = np.vstack([np.hstack([-Bp, np.ones((len(plus), 1))]), np.hstack([-Bz, np.zeros((len(zero), 1))])])
    r = linprog(c, A_ub=A, b_ub=np.zeros(n), A_eq=np.hstack([one, [[0]]]), b_eq=[1],
                bounds=[(0, 1)] * K + [(None, None)], method="highs")
    atoms = [np.clip(r.x[:K], 0, None)]; atoms[0] /= atoms[0].sum(); w = np.array([1.0])
    gap = np.inf
    for _ in range(iters):
        q = w @ np.array(atoms); g = Bp @ q
        c = Bp.T @ (1 / g)
        if zero:
            r = linprog(-c, A_ub=-Bz, b_ub=np.zeros(len(zero)), A_eq=one, b_eq=[1], bounds=(0, 1), method="highs")
            v = np.clip(r.x, 0, None); v /= v.sum()
        else:
            v = np.zeros(K); v[c.argmax()] = 1
        gap = (c @ v - c @ q) / len(plus)
        if gap < tol: break
        gv = Bp @ v
        neg = gv < g
        tmax = min(1.0, (g[neg] / (g[neg] - gv[neg])).min() * (1 - 1e-9)) if (gv <= 0).any() else 1.0
        f = lambda t: -np.sum(np.log((1 - t) * g + t * gv))
        t = minimize_scalar(f, bounds=(0, tmax), method="bounded", options={"xatol": 1e-13}).x
        atoms.append(v); w = np.r_[(1 - t) * w, t]
        G = Bp @ np.array(atoms).T
        def obj(z):
            h = G @ z
            if h.min() <= 1e-15: return 1e9, np.zeros_like(z)
            return -np.sum(np.log(h)), -(G.T @ (1 / h))
        r = minimize(obj, w, jac=True, method="SLSQP", bounds=[(0, 1)] * len(w),
                     constraints=[{"type": "eq", "fun": lambda z: z.sum() - 1, "jac": lambda z: np.ones_like(z)}],
                     options={"maxiter": 500, "ftol": 1e-15})
        z = np.clip(r.x, 0, None); z /= z.sum()
        if (G @ z).min() > 0 and obj(z)[0] <= obj(w)[0]: w = z
        keep = w > 1e-10
        atoms = [a for a, k in zip(atoms, keep) if k]; w = w[keep] / w[keep].sum()
    if gap > 1e-4: print(f'   (not converged: gap {gap:.1e})')
    return w @ np.array(atoms), plus, gap

def clusters(q, X, radius):
    X = X.reshape(len(q), -1); out = []
    for k in np.argsort(-q):
        if q[k] < 1e-5: break
        for c in out:
            if np.linalg.norm(c[0] / c[1] - X[k]) < radius: c[0] += q[k] * X[k]; c[1] += q[k]; break
        else: out.append([q[k] * X[k], q[k]])
    out = [(c[0] / c[1], c[1]) for c in out]
    return sorted(out, key=lambda c: tuple(c[0]))

def show(cl):
    f = lambda x: "(" + ",".join(f"{a:.2f}" for a in x) + ")" if len(x) > 1 else f"{x[0]:.2f}"
    return "  ".join(f"{f(x)}:{w:.2f}" for x, w in cl)

def risk_residual(L, M, X):
    """Smallest total violation of E[B | A] = A over couplings of A ~ L and B ~ M. Zero means that L is
    less risky than M (Strassen). It cannot be smaller than the distance between the two means."""
    X = X.reshape(len(L), -1); dim = X.shape[1]
    a = np.where(L > 1e-9)[0]; b = np.where(M > 1e-9)[0]; na, nb = len(a), len(b)
    nv = na * nb; ns = na * dim
    c = np.r_[np.zeros(nv), np.ones(ns)]
    Aeq = np.zeros((na + nb, nv + ns)); beq = np.r_[L[a], M[b]]
    for i in range(na): Aeq[i, i * nb:(i + 1) * nb] = 1
    for k in range(nb): Aeq[na + k, k:nv:nb] = 1
    Aub = np.zeros((2 * ns, nv + ns))
    for i in range(na):
        for t in range(dim):
            row = i * dim + t
            Aub[2 * row, i * nb:(i + 1) * nb] = X[b, t] - X[a[i], t]; Aub[2 * row, nv + row] = -1
            Aub[2 * row + 1, i * nb:(i + 1) * nb] = -(X[b, t] - X[a[i], t]); Aub[2 * row + 1, nv + row] = -1
    r = linprog(c, A_ub=Aub, b_ub=np.zeros(2 * ns), A_eq=Aeq, b_eq=beq, bounds=(0, None), method="highs")
    return r.fun, np.abs(L @ X - M @ X).sum()

def sweep(P, X, widths, radius, label):
    n = len(P); K = len(X)
    idx = [int(np.argmin(((X.reshape(K, -1) - np.atleast_1d(p)) ** 2).sum(1))) for p in P]
    rb = np.zeros(K)
    for k in idx: rb[k] += 1 / n
    print(f"\n{label}")
    for kind in ("zero", "endowment"):
        print(f" {kind}:"); prev = None
        for s in widths:
            U = utilities(P, np.full(n, s), X); e = U @ rb
            q, plus, gap = nash(U, np.zeros(n) if kind == "zero" else e)
            if q is None: q = rb.copy()
            gain = U @ q - e
            safe, dm = risk_residual(q, rb, X)
            line = f"  s={s:4.2f} [{show(clusters(q, X, radius))}]"
            line += f" below endowment: {int((gain < -1e-6).sum())} (min {gain.min():+.3f})" if kind == "zero" else f" gaining: {len(plus)}/{n}"
            line += f" | risk vs ballot {safe:.3f}/{dm:.3f}"
            if prev is not None:
                ch, dm2 = risk_residual(prev, q, X); line += f" | vs next wider {ch:.3f}/{dm2:.3f}"
            print(line); prev = q

if __name__ == "__main__":
    part = __import__("sys").argv[1:] or ["1", "2", "3"]
    P6 = np.array([0, .1, .25, 1.0, 1.15, 2.4])
    X1 = np.unique(np.round(np.r_[np.arange(-0.5, 3.0001, 0.01), P6], 4))
    if "1" in part:
        print("Predicted split widths: " + ", ".join(f"{name} {c.std():.3f}" for name, c in
              [("all six", P6), ("0 to 1.15", P6[:5]), ("0, 0.1, 0.25", P6[:3]), ("1, 1.15", P6[3:5])]))
        print(f"Width below which the mean alone stops being the zero lottery: {single_point_width(P6):.3f}")
        sweep(P6, X1, [1.5, 1.2, 1.1, 1.0, 0.9, 0.89, 0.85, 0.8, 0.7, 0.5, 0.45, 0.35, 0.2, 0.12, 0.09, 0.07, 0.05], 0.04,
              "Part 1. Line, common width, ideals 0, 0.1, 0.25, 1.0, 1.15, 2.4 (residual / distance of means)")
    if "2" in part:
        print("\nPart 2a. Two participants at 0 and 1, widths s_A (rows) and s_B (columns), endowment lottery:")
        X = np.round(np.arange(-0.2, 1.2001, 0.005), 4); P = np.array([0., 1.]); ws = [2, 1, 0.6, 0.5, 0.45, 0.3, 0.15]
        rb = np.zeros(len(X)); rb[np.argmin(abs(X))] = rb[np.argmin(abs(X - 1))] = .5
        for sa in ws:
            row = []
            for sb in ws:
                U = utilities(P, np.array([sa, sb]), X); q, plus, _ = nash(U, U @ rb)
                row.append("ballot" if q is None else " ".join(f"{x[0]:.2f}:{w:.2f}" for x, w in clusters(q, X, 0.03)))
            print(f"  s_A={sa:4.2f} | " + " | ".join(f"{r:19s}" for r in row))
        print("     columns s_B = " + ", ".join(str(w) for w in ws))
        print("\nPart 2b. Six participants, wide = 1.5, narrow = 0.2:")
        rb = np.zeros(len(X1))
        for p in P6: rb[np.argmin(abs(X1 - p))] += 1 / 6
        pats = {"all wide": [1.5] * 6, "all narrow": [.2] * 6, "outlier (2.4) wide, rest narrow": [.2] * 5 + [1.5],
                "outlier narrow, rest wide": [1.5] * 5 + [.2], "edges (0, 2.4) wide, inside narrow": [1.5, .2, .2, .2, .2, 1.5],
                "edges narrow, inside wide": [.2, 1.5, 1.5, 1.5, 1.5, .2]}
        for name, s in pats.items():
            U = utilities(P6, np.array(s), X1); e = U @ rb
            for kind in ("zero", "endowment"):
                q, plus, _ = nash(U, np.zeros(6) if kind == "zero" else e)
                if q is None: q = rb.copy()
                g = U @ q - e
                print(f"  {name:36s} {kind:9s}: [{show(clusters(q, X1, 0.04))}] gains " + " ".join(f"{x:+.2f}" for x in g))
        print("\nPart 2c. Two participants at 0 and 1, both of true width 2; the first states a narrower width (endowment lottery):")
        Ut = utilities(P, np.array([2., 2.]), X)
        rb = np.zeros(len(X)); rb[np.argmin(abs(X))] = rb[np.argmin(abs(X - 1))] = .5
        for sa in [2, 1, 0.6, 0.5, 0.45, 0.4, 0.3, 0.15]:
            U = utilities(P, np.array([sa, 2.]), X); q, plus, _ = nash(U, U @ rb)
            if q is None: q = rb.copy()
            print(f"  stated {sa:4.2f}: [{show(clusters(q, X, 0.03))}]  true value to the first {Ut[0] @ q:.4f}, to the second {Ut[1] @ q:.4f}")
    if "3" in part:
        gx = np.round(np.arange(-0.05, 1.0501, 0.025), 4)
        G = np.array([(a, b) for a in gx for b in gx])
        P7 = np.array([(.10, .10), (.18, .12), (.12, .20), (.70, .20), (.78, .26), (.30, .85), (.85, .80)])
        X = np.vstack([G, P7])
        lam = np.linalg.eigvalsh(np.cov(P7.T, bias=True))
        print(f"\nPart 3. Plane. Predicted first split width (root of the largest eigenvalue of the covariance): {np.sqrt(lam[-1]):.3f}")
        print(f"Width below which the mean alone stops being the zero lottery: {single_point_width(P7):.3f}")
        sweep(P7, X, [0.6, 0.45, 0.38, 0.33, 0.28, 0.22, 0.16, 0.11, 0.08, 0.05, 0.03], 0.045,
              "Part 3a. Seven participants: a triple, a pair, two single ones")
        T = np.array([(.2, .2), (.8, .2), (.5, .2 + .6 * np.sqrt(3) / 2)])
        X = np.vstack([G, T, T.mean(0, keepdims=True)])
        print(f"\nTriangle: predicted split width {np.sqrt(np.linalg.eigvalsh(np.cov(T.T, bias=True))[-1]):.3f}")
        print(f"Width below which the mean alone stops being the zero lottery: {single_point_width(T):.3f}")
        sweep(T, X, [0.5, 0.35, 0.3, 0.27, 0.25, 0.23, 0.2, 0.15, 0.1], 0.045, "Part 3b. Equilateral triangle, side 0.6")
        print("\nPart 3c. The triangle near its split, grid step 0.0125 (zero; the endowment lottery is the same by symmetry):")
        fx = np.round(np.arange(0.15, 0.8501, 0.0125), 4)
        F = np.vstack([np.array([(a, b) for a in fx for b in fx]), T, T.mean(0, keepdims=True)])
        for sw in [0.27, 0.26, 0.255, 0.25, 0.245, 0.24, 0.235, 0.23, 0.22]:
            q, _, _ = nash(utilities(T, np.full(3, sw), F), np.zeros(3))
            cl = clusters(q, F, 0.02)
            far = max(np.linalg.norm(x - T.mean(0)) for x, w in cl)
            print(f"  s={sw:5.3f} support points: {len(cl)}, farthest from the centre {far:.3f}, weights " + " ".join(f"{w:.2f}" for x, w in cl))
