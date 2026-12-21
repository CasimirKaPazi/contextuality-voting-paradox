"""The vow as a floor (notes/alignment/the-vow-as-a-floor.md).

1. Proposition 1: the listener who trusts one source: what each report does to the hold, for one who
   reckons with how the reports come about and for one who does not.
2. Proposition 2: a hold that feeds itself above a mark, with a share let go at each stage and noise.
3. Proposition 3: let go once and wait: which holds come back.
4. Proposition 5: a vow loosened by its own rule, and one that fades geometrically.
5. Section 7: reachable states; the cost of a weight for something else; the value of evidence; staying
   open against closing.
Run: python3 vow_as_floor.py   (numpy; seconds)
"""
import numpy as np

random = np.random.default_rng(11)


def odds(x):
    return np.log(x / (1 - x))


def listener():
    # claim: "all sources lie but this one". If true, the others contradict it, since they lie, and this
    # one asserts it. If false, the others contradict it, since they do not, and this one asserts it too.
    print("1. log of the ratio (chance if the claim is true) / (chance if it is false)")
    print("   the source asserts the claim:", np.log(1 / 1), "| another source contradicts it:", np.log(1 / 1))
    naive = np.log(1 / 0.8)
    hold = odds(0.6) + naive * np.array([0, 5, 10, 20])
    print("   one who reckons that the source would assert a false claim with chance 0.8 only, after"
          " 0, 5, 10, 20 reports:", np.round(1 / (1 + np.exp(-hold)), 3))
    # nothing one may see can all confirm: average of the degree over what may be seen
    worst = 0
    for _ in range(1000):
        a, b, x = random.dirichlet(np.ones(4)), random.dirichlet(np.ones(4)), random.random()
        seen = x * a + (1 - x) * b
        worst = max(worst, abs((seen * (x * a / seen)).sum() - x))
    print(f"   largest change of the degree on average {worst:.1e}")


def run(start, share, feed, stages=2000, noise=0.05, people=2000):
    """feed(hold): what is added at a stage."""
    hold = np.full(people, float(start))
    for _ in range(stages):
        hold = (1 - share) * hold + feed(hold) + noise * random.normal(size=people)
    return hold


def feeds(mark=2.0, own=0.2, away=0.2):
    return {"false, fed by itself above the mark": lambda h: np.where(h > mark, own, -away),
            "false, and nothing is asked above the mark": lambda h: np.where(h > mark, 0, -away),
            "true, supported whatever one holds": lambda h: np.full_like(h, own)}


def loosening():
    print("2. part of 2000 holds above the mark 2 after 2000 stages, start 4; own feed 0.2, so the share needed is 0.1")
    for name, feed in feeds().items():
        print(f"   {name}:", {share: float(np.round((run(4, share, feed) > 2).mean(), 3))
                              for share in (0, 0.02, 0.08, 0.12, 0.2)})
    print("3. mean hold after letting go once to 0 and going on, share 0.05")
    for name, feed in feeds().items():
        print(f"   {name}: from 4 to {run(4, 0.05, feed).mean():.2f}, after letting go {run(0, 0.05, feed).mean():.2f}")


def vows(stages=100000):
    v, own, fading, left_own, left_fading = 0.3, 0.3, 0.3, 1.0, 1.0
    for n in range(stages):
        left_own *= 1 - own
        left_fading *= 1 - fading
        own *= 1 - own
        fading *= 0.9
    print(f"4. after {stages} stages: loosened by its own rule, vow {own:.1e}, left of a sealed hold {left_own:.1e};"
          f" fading by a tenth, vow {fading:.1e}, left {left_fading:.3f}")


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
    print(f"5. largest distance from the state aimed at {worst:.1e}; evidence changed what is possible {changed} times")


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
    print(f"   largest loss found as a part of the bound {largest:.3f} ({runs} random cases)")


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
    print(f"   least gain from free evidence {least:.1e}; full answer, largest part of its bound {largest:.3f}")


def open_or_closed(agents=200000):
    print("   chance of being right, closed (p) and open after 5 and 60 stages, repairs r and failures f")
    for p, r, f in ((0.6, 0.1, 0.02), (0.9, 0.1, 0.02), (0.99, 0.1, 0.02), (0.5, 0.02, 0.1)):
        right, seen = random.random(agents) < p, {}
        for n in range(1, 61):
            draw = random.random(agents)
            right = np.where(right, draw >= f, draw < r)
            seen[n] = right.mean()
        form = lambda n: p + (r / (r + f) - p) * (1 - (1 - r - f) ** n)
        assert max(abs(seen[n] - form(n)) for n in seen) < 0.006
        print(f"     p {p}, r {r}, f {f}: {seen[5]:.3f}, {seen[60]:.3f}; r/f = {r / f:.1f}, odds p/(1-p) = {p / (1 - p):.1f}")


listener()
loosening()
vows()
reach()
room()
learning()
open_or_closed()
