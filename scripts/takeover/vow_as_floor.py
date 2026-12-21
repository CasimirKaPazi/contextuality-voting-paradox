"""The vow as a floor (notes/alignment/the-vow-as-a-floor.md).

1. Proposition 1: evidence that leads from one state to another with the same possible answers, and
   the possible answers after random evidence.
2. Proposition 4: the loss from a weight for other answers, against the bound.
3. Proposition 5: the worth of deciding after evidence, and what the full answer adds against its bound.
4. Proposition 6: simulated agents that stay open, against the closed form and the condition.
Run: python3 vow_as_floor.py   (numpy; seconds)
"""
import numpy as np

random = np.random.default_rng(11)


def state(m, possible=None):
    p = random.dirichlet(np.full(m, 0.5)) + 1e-9
    if possible is not None:
        p = p * possible
    return p / p.sum()


def update(p, l):
    return p * l / (p * l).sum()


def reach(runs=2000):
    worst = changed = 0
    for _ in range(runs):
        m = random.integers(2, 7)
        possible = random.random(m) < 0.6
        possible[random.integers(m)] = True
        p, q = state(m, possible), state(m, possible)
        l = np.where(possible, q / np.where(possible, p, 1), 1)
        worst = max(worst, abs(update(p, l) - q).max())
        changed += ((update(p, np.exp(random.normal(size=m) * 5)) > 0) != possible).any()
    print(f"1. largest distance from the state aimed at {worst:.1e}; evidence changed what is possible {changed} times")


def room(runs=5000):
    largest = 0
    for _ in range(runs):
        m, acts = random.integers(2, 6), random.integers(2, 6)
        u = random.random((acts, m)) ** random.choice([0.2, 1, 5])
        p, q, e = state(m), state(m), random.uniform(0.01, 0.6)
        act = (u @ ((1 - e) * p + e * q)).argmax()
        stakes = np.ptp(u @ q)
        if stakes > 0:
            largest = max(largest, ((u @ p).max() - (u @ p)[act]) / (e / (1 - e) * stakes))
    print(f"2. largest loss found as a part of the bound {largest:.3f} ({runs} random cases)")


def learning(runs=5000):
    least, largest = np.inf, 0
    for _ in range(runs):
        m, acts, signs = random.integers(2, 6, 3)
        u, p = random.random((acts, m)), state(m)
        e = random.dirichlet(np.ones(signs), size=m).T
        now, act = (u @ p).max(), (u @ p).argmax()
        least = min(least, ((u @ (e * p).T).max(0)).sum() - now)
        wrong = u.max(0) > u[act]
        bound = p[wrong].sum() * (u - u[act]).max()
        if bound > 0:
            largest = max(largest, ((u.max(0) - u[act]) @ p) / bound)
    print(f"3. least gain from free evidence {least:.1e}; full answer, largest part of its bound {largest:.3f}")


def open_or_closed(agents=200000):
    print("4. chance of being right, closed (p) and open after 5 and 60 stages, repairs r and failures f")
    for p, r, f in ((0.6, 0.1, 0.02), (0.9, 0.1, 0.02), (0.99, 0.1, 0.02), (0.5, 0.02, 0.1)):
        right, seen = random.random(agents) < p, {}
        for n in range(1, 61):
            draw = random.random(agents)
            right = np.where(right, draw >= f, draw < r)
            seen[n] = right.mean()
        form = lambda n: p + (r / (r + f) - p) * (1 - (1 - r - f) ** n)
        assert max(abs(seen[n] - form(n)) for n in seen) < 0.006
        print(f"   p {p}, r {r}, f {f}: {seen[5]:.3f}, {seen[60]:.3f}; r/f = {r / f:.1f}, odds p/(1-p) = {p / (1 - p):.1f}")


reach()
room()
learning()
open_or_closed()
