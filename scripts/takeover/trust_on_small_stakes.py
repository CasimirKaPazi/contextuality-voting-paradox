"""Trust built on small stakes (notes/alignment/trust-on-small-stakes.md).

1. Proposition 2: the best stage to take, by trying every stage, against the two growth conditions.
2. Propositions 1 and 2: what a record says when the patience of the second kind differs from one to another.
3. Proposition 3: one real stake among tests that look like it, played out, with and without recognition.
4. The bound on the real stake.
Run: python3 trust_on_small_stakes.py   (numpy; seconds)
"""
import numpy as np

random = np.random.default_rng(1)


def values(x, b, c, d):
    """What taking at each stage is worth, and at the end what never taking is worth."""
    weight = d ** np.arange(len(x))
    before = np.concatenate([[0], np.cumsum(weight * b * x)])
    return np.append(before[:-1] + weight * c * x, before[-1])


def growth(cases=20000):
    wrong = late = early = beyond = 0
    for _ in range(cases):
        c = 1
        b, d = random.uniform(0.02, 0.98, 2)
        edge = (1 - b) / d
        fast = random.random() < 0.5
        steps = edge * (1 + random.exponential(0.3, 7)) if fast else edge * random.random(7)
        x = np.concatenate([[1], np.cumprod(steps)])
        v = values(x, b, c, d)
        late += fast
        early += not fast
        wrong += v[len(x) - 1 if fast else 0] < v.max() * (1 - 1e-9)
        x = np.exp(random.normal(size=8))
        v = values(x, b, c, d)
        beyond += sum(v[0] >= v[m] and x[m] > x[0] / d ** m * (1 + 1e-9) for m in range(8))
    print(f"1. {late} fast and {early} slow plans of 8 stages: best stage not the last or the first {wrong} times;"
          f" random plans: a later stake beyond the bound though the first is preferred {beyond} times")


def record(people=200000, b=0.2, prior=0.5):
    d = random.random(people)  # patience of the second kind
    print("2. chance that the other always honours, prior 0.5, b/c = 0.2, patience of the second kind drawn from 0 to 1")
    for name, factor in (("equal stakes", 1), ("stakes doubled each time", 2), ("tenfold each time", 10)):
        x = factor ** np.arange(6.0)
        v = np.array([values(x, b, 1, q) for q in np.linspace(0, 1, 2001)[1:]])
        best = v.argmax(1)
        shown = []
        for n in range(6):
            left = (best >= n).mean()
            shown.append(float(np.round(prior / (prior + (1 - prior) * left), 3)))
        patient = np.linspace(0, 1, 2001)[1:][best >= 5]
        print(f"   {name}: before stages 1 to 6 {shown}; those left have patience {patient.min():.2f} and more")


def tests(rounds=200000):
    print("3. chance that the second kind takes the real stake")
    for n in (0, 1, 4, 9, 99):
        out = []
        for r in (0, 0.1, 0.5):
            real = random.integers(n + 1, size=rounds)
            chosen = np.minimum(random.geometric(0.3, rounds) - 1, n)  # any rule that does not see which is real
            known = random.random(rounds) < r
            out.append(f"recognised {r}: {np.where(known, True, chosen == real).mean():.3f} ({r + (1 - r) / (n + 1):.3f})")
        print(f"   {n} tests, played (closed form):", "; ".join(out))


def bound(p=0.9, g=1):
    print("4. largest loss worth risking, chance 0.9 that the other always honours, gain 1")
    for r in (0, 0.01, 0.1, 1):
        print(f"   recognised with chance {r}: after 0, 9, 99, 999 tests",
              [float(np.round(p / (1 - p) * g / (r + (1 - r) / (n + 1)), 1)) for n in (0, 9, 99, 999)])


growth()
record()
tests()
bound()
