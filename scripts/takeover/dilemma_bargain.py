"""Bargaining over the prisoner's dilemma put to a vote.

The prisoner's dilemma as a vote between two sides (note *When the Refusal of Takeover Is Forced*, Section 5): two sides, the larger with share p of the voters, each
acting as one; outcomes CC, DC (the larger side defects on the smaller), CD, DD;
payoffs T > R > P > S with 2R > T + S. The members bargain over lotteries on the
four outcomes, with the random ballot (DC with probability p, CD otherwise) as the
point of disagreement. With b = (R - S)/(T - S), the threshold of Proposition 8 (3):

  Nash, every member counted (gains raised to the powers p and 1 - p):
      the larger side's defection with weight
      qN = max(0, 2p - 1 - (1 - p)(2b - 1)(b - p) / (b(1 - b))),
      mutual cooperation with the rest;
  Kalai-Smorodinsky (the same fraction of each side's largest acceptable gain):
      qKS = (1 - b)(2p - 1) / (2b(1 - b) + (2b - 1)(b - p))       for p <= b,
      qKS = 2p - 1 - (1 - p)(2b - 1)^2 / (2b(1 - b))               for p >= b.

Checked here against direct optimisation over all lotteries on the four outcomes,
on random dilemmas with random shares (part 1); then the comparisons of
Proposition 9 (3) (part 2), and the Raiffa procedure with every member counted,
which has no closed form below the threshold (part 3).

Used in notes/alignment/refusing-takeover.md, Section 5, Proposition 9.
Needs numpy and scipy. Run time: about a minute.
"""
import numpy as np
from scipy.optimize import linprog, minimize


def payoffs(T, R, P, S):
    """Rows: a member of the larger side, a member of the smaller side;
    columns CC, DC, CD, DD."""
    return np.array([[R, T, S, P], [R, S, T, P]])


def qN(b, p):
    return max(0.0, 2 * p - 1 - (1 - p) * (2 * b - 1) * (b - p) / (b * (1 - b)))


def qKS(b, p):
    if p <= b:
        return (1 - b) * (2 * p - 1) / (2 * b * (1 - b) + (2 * b - 1) * (b - p))
    return 2 * p - 1 - (1 - p) * (2 * b - 1) ** 2 / (2 * b * (1 - b))


def mix(q):
    return np.array([1 - q, q, 0.0, 0.0])


def largest_gain(U, d, side):
    """The largest gain over d of one side among acceptable lotteries."""
    res = linprog(-U[side], A_ub=-U, b_ub=-d, A_eq=[[1, 1, 1, 1]], b_eq=[1],
                  bounds=[(0, None)] * 4)
    return -res.fun - d[side]


def ks_direct(U, d):
    """Largest rho with both gains at least rho times the largest gains."""
    m = np.array([largest_gain(U, d, 0), largest_gain(U, d, 1)])
    # variables: lottery (4), rho
    A = np.hstack([-U, m[:, None]])
    res = linprog(np.r_[np.zeros(4), -1], A_ub=A, b_ub=-d,
                  A_eq=[[1, 1, 1, 1, 0]], b_eq=[1], bounds=[(0, None)] * 4 + [(None, None)])
    return res.x[:4], -res.fun


def nash_direct(U, d, p):
    """Largest p log gL + (1 - p) log gS over lotteries, from several starts."""
    def f(z):
        w = np.abs(z) / np.abs(z).sum()
        g = U @ w - d
        if g.min() <= 0:
            return 1e6
        return -(p * np.log(g[0]) + (1 - p) * np.log(g[1]))
    best = None
    for start in (mix(0.0), mix(0.3), mix(0.6), np.array([0.7, 0.1, 0.1, 0.1])):
        z0 = start + 1e-3
        r = minimize(f, z0, method="Nelder-Mead",
                     options=dict(xatol=1e-10, fatol=1e-12, maxiter=20000))
        if best is None or r.fun < best.fun:
            best = r
    w = np.abs(best.x) / np.abs(best.x).sum()
    return w, -best.fun


def nash_value(U, d, p, w):
    g = U @ w - d
    return p * np.log(g[0]) + (1 - p) * np.log(g[1])


def raiffa(U, d, p, steps=400):
    """Raiffa's procedure, every member counted: each side's best acceptable
    lottery from the current point, averaged with the shares."""
    point = d.copy()
    for _ in range(steps):
        best = []
        for side in (0, 1):
            res = linprog(-U[side], A_ub=-U, b_ub=-point, A_eq=[[1, 1, 1, 1]], b_eq=[1],
                          bounds=[(0, None)] * 4)
            best.append(res.x)
        new = U @ (p * best[0] + (1 - p) * best[1])
        if np.abs(new - point).max() < 1e-12:
            break
        point = new
    return point


if __name__ == "__main__":
    rng = np.random.default_rng(0)
    worst = dict(nash=0.0, ks=0.0, ks_rho=0.0)
    cases = 0
    while cases < 400:
        S, P, R, T = np.sort(rng.random(4))
        if not 2 * R > T + S + 1e-3 or min(T - R, R - P, P - S) < 1e-2:
            continue
        p = rng.uniform(0.5, 0.98)
        cases += 1
        U = payoffs(T, R, P, S)
        b = (R - S) / (T - S)
        d = U @ np.array([0, p, 1 - p, 0])
        # Nash: the closed form attains the direct optimum
        wN, vN = nash_direct(U, d, p)
        worst["nash"] = max(worst["nash"], vN - nash_value(U, d, p, mix(qN(b, p))))
        # Kalai-Smorodinsky: the closed form gives both the optimal fraction
        _, rho = ks_direct(U, d)
        m = np.array([largest_gain(U, d, 0), largest_gain(U, d, 1)])
        g = U @ mix(qKS(b, p)) - d
        worst["ks"] = max(worst["ks"], abs(g[0] / m[0] - rho), abs(g[1] / m[1] - rho))
    print(f"1. {cases} random dilemmas and shares")
    print(f"   Nash: direct optimum minus value at qN (<= 0 up to the optimiser): {worst['nash']:.2e}")
    print(f"   Kalai-Smorodinsky: largest deviation of the fractions at qKS:       {worst['ks']:.2e}")

    print("2. Comparisons, over a grid of b and p")
    bs = np.linspace(0.501, 0.999, 300)
    ps = np.linspace(0.501, 0.999, 300)
    ks_ok = all(0 < qKS(b, p) < 2 * p - 1 for b in bs for p in ps)
    above_ok = all(qN(b, p) > 2 * p - 1 for b in bs for p in ps if p > b + 1e-9)
    at_ok = all(abs(qN(b, b) - (2 * b - 1)) < 1e-12 for b in bs)
    bound = max(qN(b, p) - (p - 2 * (1 - p) * np.sqrt(p * (1 - p))) for b in bs for p in ps)
    print(f"   0 < qKS < 2p - 1 throughout: {ks_ok}")
    print(f"   qN = 2p - 1 at p = b: {at_ok};  qN > 2p - 1 above b: {above_ok}")
    print(f"   largest qN - (p - 2(1 - p) sqrt(p(1 - p))): {bound:.2e} (<= 0)")
    print("   threshold share pN below which Nash keeps cooperation for certain:")
    for b in (0.55, 0.6, 0.7, 0.8, 0.9):
        pN = ((3 * b - 1) - np.sqrt((1 - b) * (8 * b * b - 5 * b + 1))) / (2 * (2 * b - 1))
        print(f"     b = {b}: pN = {pN:.4f}")
    print("   weight on the larger side's defection (Nash / KS / 2p - 1):")
    for b in (0.6, 0.75, 0.9):
        row = "  ".join(f"p={p}: {qN(b, p):.3f}/{qKS(b, p):.3f}/{2 * p - 1:.1f}"
                        for p in (0.55, 0.6, 0.7, 0.8, 0.9))
        print(f"     b = {b}: {row}")

    print("3. Raiffa's procedure, every member counted (b = (R - S)/(T - S))")
    for b in (0.6, 0.75, 0.9):
        T, R, P, S = 1.0, b, b / 2, 0.0
        U = payoffs(T, R, P, S)
        row = []
        for p in (0.55, 0.6, 0.7, 0.8, 0.9):
            d = U @ np.array([0, p, 1 - p, 0])
            x, y = raiffa(U, d, p)
            # on the segment from (b, b) to (1, 0): the weight on DC
            q = (x - b) / (1 - b) if x >= b else -(y - b) / (1 - b)
            row.append(f"p={p}: {q:.3f} (Nash {qN(b, p):.3f})")
        print(f"     b = {b}: " + "  ".join(row))
