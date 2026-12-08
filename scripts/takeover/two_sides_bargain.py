"""Two sides with any payoffs, bargaining from the random ballot.

Two sides, the larger with share p of the voters, each acting as one, and finitely
many outcomes. Each side has one favourite outcome, a for the larger side and b for
the smaller; utilities are scaled so that each side has 1 at its own favourite and 0
at the other's. The random ballot is then d = (p, 1 - p). Checked here, for
Proposition 10 of notes/alignment/refusing-takeover.md:

  1. a lottery is acceptable exactly for the shares between 1 - (value to the
     smaller side) and (value to the larger side); both sides can gain strictly at
     a share strictly between 0 and 1 exactly when some outcome has values adding
     up to more than 1;
  2. an acceptable lottery gives a at most the weight p and b at most 1 - p; with
     the three outcomes (1, 0), (0, 1), (e, 1 - e^2) every acceptable lottery
     gives a at least (p - e)/(1 - e), so no bound below p holds for all games;
  3. the best acceptable lottery of one side holds the other at its ballot value;
     Nash's solution with every member counted gives the larger side at least the
     fraction p of its largest acceptable gain and the smaller at least 1 - p of
     its own, and Kalai and Smorodinsky's gives both at least half; the fractions
     are exactly these when the acceptable lotteries that cannot be improved lie
     on one segment (three outcomes, the third acceptable at no share alone).

Needs numpy and scipy. Run time: about a minute and a half.
"""
import numpy as np
from scipy.optimize import linprog


def game(rng, k):
    """k outcomes; column 0 is a, column 1 is b; unique favourites."""
    while True:
        U = rng.uniform(-0.5, 1.0, size=(2, k))
        U[:, 0] = (1, 0)
        U[:, 1] = (0, 1)
        if U[0, 2:].max() < 0.99 and U[1, 2:].max() < 0.99:
            return U


def best(U, d, side):
    """One side's best acceptable lottery; among those, best for the other."""
    k = U.shape[1]
    kw = dict(A_eq=[np.ones(k)], b_eq=[1], bounds=[(0, None)] * k)
    r = linprog(-U[side], A_ub=-U, b_ub=-d, **kw)
    top = -r.fun
    r2 = linprog(-U[1 - side], A_ub=np.vstack([-U, -U[side]]),
                 b_ub=np.r_[-d, -(top - 1e-11)], **kw)
    return top - d[side], -r2.fun - d[1 - side]


def nash(U, d, p):
    """Largest p log gL + (1 - p) log gS over lotteries with positive gains: for a
    given gain of the larger side the best gain of the smaller side is a linear
    program and concave in it, so a search in one variable suffices."""
    k = U.shape[1]
    kw = dict(A_eq=[np.ones(k)], b_eq=[1], bounds=[(0, None)] * k)
    top = -linprog(-U[0], A_ub=-U, b_ub=-d, **kw).fun - d[0]
    if top < 1e-6:
        return None

    def gS(x):
        r = linprog(-U[1], A_ub=-U, b_ub=-np.array([d[0] + x, d[1]]), **kw)
        return -r.fun - d[1]

    def f(x):
        y = gS(x)
        return -np.inf if y <= 0 else p * np.log(x) + (1 - p) * np.log(y)

    lo, hi = 0.0, top
    phi = (np.sqrt(5) - 1) / 2
    x1, x2 = hi - phi * (hi - lo), lo + phi * (hi - lo)
    f1, f2 = f(x1), f(x2)
    for _ in range(60):
        if f1 < f2:
            lo, x1, f1 = x1, x2, f2
            x2 = lo + phi * (hi - lo)
            f2 = f(x2)
        else:
            hi, x2, f2 = x2, x1, f1
            x1 = hi - phi * (hi - lo)
            f1 = f(x1)
    x = (lo + hi) / 2
    y = gS(x)
    return None if y < 1e-9 else np.array([x, y])


def ks(U, d, m):
    k = U.shape[1]
    r = linprog(np.r_[np.zeros(k), -1], A_ub=np.hstack([-U, m[:, None]]), b_ub=-d,
                A_eq=[np.r_[np.ones(k), 0]], b_eq=[1],
                bounds=[(0, None)] * k + [(None, None)])
    return -r.fun


if __name__ == "__main__":
    rng = np.random.default_rng(1)

    # 1. acceptance and gains
    bad = 0
    for _ in range(2000):
        U = game(rng, rng.integers(3, 7))
        p = rng.uniform(0.02, 0.98)
        d = np.array([p, 1 - p])
        k = U.shape[1]
        r = linprog(np.r_[np.zeros(k), -1], A_ub=np.hstack([-U, np.ones((2, 1))]), b_ub=-d,
                    A_eq=[np.r_[np.ones(k), 0]], b_eq=[1],
                    bounds=[(0, None)] * k + [(None, None)])
        margin = U.sum(axis=0).max() - 1
        if abs(margin) > 1e-6 and ((-r.fun > 1e-9) != (margin > 0)):
            bad += 1
    print(f"1. both can gain exactly when some outcome has values adding to more than 1: "
          f"{bad} exceptions in 2000 games")

    # 2. the favourites
    worst = 0.0
    for _ in range(2000):
        U = game(rng, rng.integers(3, 7))
        p = rng.uniform(0.02, 0.98)
        d = np.array([p, 1 - p])
        k = U.shape[1]
        for col, cap in ((0, p), (1, 1 - p)):
            c = np.zeros(k)
            c[col] = -1
            r = linprog(c, A_ub=-U, b_ub=-d, A_eq=[np.ones(k)], b_eq=[1], bounds=[(0, None)] * k)
            worst = max(worst, -r.fun - cap)
    print(f"2. largest weight of a favourite in an acceptable lottery, minus its ballot weight: "
          f"{worst:.1e} (<= 0)")
    for e in (0.2, 0.05, 0.01):
        U = np.array([[1, 0, e], [0, 1, 1 - e * e]])
        row = []
        for p in (0.6, 0.8):
            d = np.array([p, 1 - p])
            r = linprog([1, 0, 0], A_ub=-U, b_ub=-d, A_eq=[np.ones(3)], b_eq=[1],
                        bounds=[(0, None)] * 3)
            row.append(f"p = {p}: {r.fun:.4f}")
        print(f"   outcomes (1, 0), (0, 1), ({e}, {1 - e * e:.4f}): least weight of a, " + ", ".join(row))

    # 3. shares of the largest gains
    lo = dict(other=0.0, L=np.inf, S=np.inf, ks=np.inf)
    cases = 0
    while cases < 600:
        U = game(rng, rng.integers(3, 7))
        p = rng.uniform(0.05, 0.95)
        d = np.array([p, 1 - p])
        g = nash(U, d, p)
        if g is None:
            continue
        cases += 1
        mL, eL = best(U, d, 0)
        mS, eS = best(U, d, 1)
        lo["other"] = max(lo["other"], abs(eL), abs(eS))
        lo["L"] = min(lo["L"], g[0] / mL - p)
        lo["S"] = min(lo["S"], g[1] / mS - (1 - p))
        lo["ks"] = min(lo["ks"], ks(U, d, np.array([mL, mS])) - 0.5)
    print(f"3. {cases} games with something to gain")
    print(f"   gain of the other side at one side's best acceptable lottery: at most {lo['other']:.1e}")
    print(f"   Nash, least (fraction of the larger side) - p:       {lo['L']:.1e} (>= 0)")
    print(f"   Nash, least (fraction of the smaller side) - (1 - p): {lo['S']:.1e} (>= 0)")
    print(f"   Kalai-Smorodinsky, least fraction - 1/2:              {lo['ks']:.1e} (>= 0)")
    dev = 0.0
    cases = 0
    while cases < 300:
        c = rng.uniform(0.0, 1.0, 2)
        p = rng.uniform(0.05, 0.95)
        # the third outcome is above the ballot line and acceptable at no share alone,
        # and the share is on the side where one segment carries all the gains
        if c.sum() < 1.05 or not (p > c[0] + 0.02 or 1 - p > c[1] + 0.02):
            continue
        U = np.array([[1, 0, c[0]], [0, 1, c[1]]])
        d = np.array([p, 1 - p])
        g = nash(U, d, p)
        if g is None:
            continue
        cases += 1
        mL, _ = best(U, d, 0)
        mS, _ = best(U, d, 1)
        dev = max(dev, abs(g[0] / mL - p), abs(g[1] / mS - (1 - p)),
                  abs(ks(U, d, np.array([mL, mS])) - 0.5))
    print(f"   one segment ({cases} games): largest deviation from p, 1 - p and 1/2: {dev:.1e}")
