"""Constraints in an order, read from the splits of a group (notes/consent/order-from-splits.md).

Participants have utilities exp(-|x - p|^2 / (2 s^2)); s is the common width. Several questions are
orthogonal axes. Solver and utilities from width_bargaining.py.
1. One question, share p on one side, camps at distance D = 1: the width of the first split of the zero
   lottery, against sqrt((1 - 2p) / (2 log((1 - p)/p))), and that of the endowment lottery (grid 0.01).
2. Two questions, evenly divided and independent, distances 2 and 1: zero and endowment lottery on a grid,
   against the product of the two single lotteries with points at a*t, t = tanh(a^2 t / s^2).
3. A big question with a lone dissenter against a smaller one evenly divided: which splits first.
4. Weights and order: the condition "each weight exceeds the sum of the later ones" against all pairs of
   sets of broken constraints.
Run: python3 order_from_splits.py   (needs numpy, scipy; well under a minute)
"""
import itertools
import numpy as np
from scipy.optimize import brentq
from width_bargaining import utilities, nash, single_point_width, clusters


def proxy(p):
    return 0.5 if abs(p - 0.5) < 1e-9 else np.sqrt((1 - 2 * p) / (2 * np.log((1 - p) / p)))


def lottery(P, X, s, floor):
    U = utilities(P, np.full(len(P), s), X)
    e = U[:, [int(np.argmin(((X - p) ** 2).sum(1))) for p in P]].mean(1) if floor else np.zeros(len(P))
    return nash(U, e)[0]


def spread(q, X, axis):
    """Distance between the outermost points of the lottery along an axis."""
    x = X[q > 1e-3, axis]
    return x.max() - x.min()


def first_split(P, X, floor, lo, hi, axis=0, step=0.005):
    """Largest width on a grid of widths at which the lottery has points more than 0.06 apart."""
    for s in np.arange(hi, lo, -step):
        q = lottery(P, X, s, floor)
        if q is not None and spread(q, X, axis) > 0.06:
            return s
    return None


def tilt(k):
    return 0.0 if k <= 1 else brentq(lambda t: np.tanh(k * t) - t, 1e-6 + (1 - 1 / k) ** 0.5 * 0.5, 1)


def part1():
    X = np.linspace(0, 1, 101)[:, None]
    print("1. one question, camps at distance 1: width of the first split")
    print("   side by side   formula   variance proxy   with the floor (step 0.005)")
    for a, n in ((1, 2), (2, 6), (1, 3), (1, 4), (1, 6), (1, 10)):
        P = np.array([[1.0]] * a + [[0.0]] * (n - a))
        print(f"   {a} : {n - a:<10} {proxy(a / n):.3f}     {single_point_width(P):.3f}            "
              f"{first_split(P, X, True, 0.40, 0.52):.3f}")
    print("   formula alone:", "  ".join(f"1 of {n}: {proxy(1 / n):.3f}" for n in (100, 1000, 10**6)))


def part2():
    g1, g2 = np.linspace(-1, 1, 41), np.linspace(-0.5, 0.5, 21)
    X = np.array([(a, b) for a in g1 for b in g2])
    P = np.array([(a, b) for a in (-1, 1) for b in (-0.5, 0.5)])
    print("2. two independent even questions, distances 2 and 1: points at (+-a, +-b)")
    for s in (1.1, 0.9, 0.7, 0.55, 0.45, 0.35, 0.25):
        want = (tilt(1 / s**2), 0.5 * tilt(0.25 / s**2))
        out = []
        for floor in (False, True):
            q = lottery(P, X, s, floor)
            out.append("none" if q is None else "(%.2f, %.2f)" % tuple(q @ np.abs(X)))
        print(f"   width {s:.2f}: formula ({want[0]:.2f}, {want[1]:.2f})  zero {out[0]}  floor {out[1]}")


def part3():
    # question 1: distance 1, one of 6 on one side; question 2: distance d, three against three, independent
    print("3. question A at distance 1 with 1 of 6 dissenting, question B at distance d, evenly divided, independent")
    for d in (0.85, 0.95):
        g1, g2 = np.linspace(0, 1, 21), np.linspace(0, d, 17)
        X = np.array([(a, b) for a in g1 for b in g2])
        P = np.array([(a, b) for a in (1, 0, 0, 0, 0, 0) for b in (0, d)], float)
        line = []
        for floor in (False, True):
            f = [first_split(P, X, floor, 0.39, 0.50, axis=k, step=0.005) for k in (0, 1)]
            line.append("A %.3f, B %.3f" % tuple(f))
        print(f"   d = {d}: formula A {proxy(1 / 6):.3f}, B {d / 2:.3f};  zero {line[0]};  floor {line[1]}")


def part4():
    rng = np.random.default_rng(2); bad = strict = 0
    sets = list(itertools.product((0, 1), repeat=4)); S = np.array(sets)
    for _ in range(3000):
        w = np.sort(rng.exponential(size=4) ** 2.5)[::-1]
        cond = all(w[k] > w[k + 1:].sum() for k in range(4))
        v = S @ w
        lex = all(v[i] < v[j] for i in range(16) for j in range(16) if sets[i] < sets[j])
        bad += cond != lex; strict += cond
    print(f"4. weights: 3000 cases, {strict} in strict order, {bad} against the condition")


if __name__ == "__main__":
    for part in (part1, part2, part3, part4):
        part()
