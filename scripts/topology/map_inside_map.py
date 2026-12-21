"""A map inside the map (notes/loops/a-map-inside-the-map.md).

1. Propositions 1 and 2: random reactions x -> A x + b with symmetric part of A at most c < 1 and any
   size: one resting point; plain iteration often runs away, small steps reach it.
2. Proposition 3: the reaction tanh(k x) on the line: number of resting points for all grounds on a
   grid, against the share 1 - 1/k; how far the ground carries, against the bound.
3. The count on a line: random smooth reactions of an interval, resting points by slope, and which
   of them small steps reach.
4. Proposition 6: weights of yes, no and neither after evidence for both sides.
Run: python3 map_inside_map.py   (numpy; seconds)
"""
import numpy as np

random = np.random.default_rng(5)


def steps(runs=300, n=4):
    plain = cautious = 0
    for _ in range(runs):
        a = random.normal(size=(n, n)) * 2
        top = np.linalg.eigvalsh((a + a.T) / 2).max()
        c = random.uniform(-1, 0.9)
        a += (c - top) * np.eye(n)
        b = random.normal(size=n)
        rest = np.linalg.solve(np.eye(n) - a, b)
        size = np.linalg.norm(a, 2)
        d = min(1, (1 - c) / (1 - 2 * c + size ** 2))
        plain += np.abs(np.linalg.eigvals(a)).max() < 1
        # 2^20 small steps from a random start, as a power of the map in homogeneous coordinates
        step = np.eye(n + 1)
        step[:n, :n] += d * (a - np.eye(n))
        step[:n, n] = d * b
        x = np.linalg.matrix_power(step, 2 ** 20) @ np.r_[random.normal(size=n) * 10, 1]
        cautious += np.linalg.norm(x[:n] - rest) < 1e-6
    print(f"1. of {runs} reactions with changes confirmed to a degree below 1: plain iteration reaches"
          f" the resting point in {plain}, small steps in {cautious}")


def crossings(f, low, high, points=4001):
    x = np.linspace(low, high, points)
    sign = np.sign(f(x) - x)
    x, sign = x[sign != 0], sign[sign != 0]
    at = np.nonzero(sign[1:] != sign[:-1])[0]
    # the crossing between two neighbouring points, on a straight line
    here, there = f(x[at]) - x[at], f(x[at + 1]) - x[at + 1]
    return x[at] + (x[at + 1] - x[at]) * here / (here - there), sign[at]


def grounds():
    print("2. reaction tanh(k x), largest number of resting points over 41 grounds")
    for k in (0.8, 1.5, 2, 4):
        edge = max(0, 1 - 1 / k)
        row = []
        for share in (edge * 0.5, edge * 0.95, edge + 0.02, edge + 0.2):
            row.append((round(share, 3), max(
                len(crossings(lambda x: share * g + (1 - share) * np.tanh(k * x), -1.5, 1.5)[0])
                for g in np.linspace(-1, 1, 41))))
        print(f"   k = {k}, 1 - 1/k = {edge:.3f}: (share, number)", row)
    worst = 0
    for _ in range(200):
        k = random.uniform(0.5, 3)
        share = random.uniform(max(0, 1 - 1 / k) + 0.02, 1)
        g, h = random.uniform(-1, 1, 2)
        x, y = (crossings(lambda z: share * u + (1 - share) * np.tanh(k * z), -1.5, 1.5)[0][0] for u in (g, h))
        worst = max(worst, abs(x - y) / abs(g - h) / (share / (1 - (1 - share) * k)))
    print(f"   largest movement with the ground as a part of the bound: {worst:.3f}")


def counts(runs=400):
    failures = wrong = 0
    numbers = {}
    grid = np.linspace(0, 1, 4001)
    for _ in range(runs):
        w, p, s = random.normal(size=6) * 3, random.uniform(-6, 6, 6), random.uniform(-9, 9, 6)
        table = 1 / (1 + np.exp(-np.sin(np.outer(grid, s) + p) @ w))
        f = lambda x: np.interp(x, grid, table)
        at, sign = crossings(f, 0, 1)
        failures += (sign > 0).sum() - (sign < 0).sum() != 1
        numbers[len(at)] = numbers.get(len(at), 0) + 1
        starts = random.random(300)
        for _ in range(1500):
            starts += 0.02 * (f(starts) - starts)
        settled = np.abs(f(starts) - starts) < 1e-6
        nearest = np.abs(starts[settled, None] - at).argmin(1)
        wrong += (sign[nearest] < 0).sum()
    print(f"3. {runs} reactions of an interval by number of resting points {dict(sorted(numbers.items()))};"
          f" the count fails {failures} times; small steps end {wrong} times where a change is"
          " confirmed more than in full")


def third():
    print("4. weights of yes, no, neither (prior of neither 0.01) after evidence for and against")
    for a, b in ((0, 0), (3, 0), (3, 3), (8, 8), (8, 5)):
        w = np.array([0.495 * np.exp(-b), 0.495 * np.exp(-a), 0.01])
        print(f"   for {a}, against {b}:", np.round(w / w.sum(), 3), "log-odds of yes against no", a - b)


steps()
grounds()
counts()
third()
