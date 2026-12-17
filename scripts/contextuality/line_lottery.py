"""A resting lottery for the line (Where the Fixed Point Goes, Section 5b).

  1. the share of a set in windows of N consecutive whole numbers, least and largest over the place
     of the window: they meet for residue classes and for a set cut by an irrational slope, and stay
     apart for the half-line and for blocks of growing length. Where they meet, every lottery that
     the shift leaves in place gives the set this value;
  2. the sure bet against the free group on two generators: two bets win at least 1 at every word;
  3. the end of the line as a whole for "above": on every list of sets of values, two levels far up
     that answer all questions alike.
Run: python3 line_lottery.py   (no packages; a few seconds)
"""
import itertools
import math
import random

random.seed(3)
SPAN = 60000


def block(x):
    """1 on [4^j, 2 * 4^j), j = 0, 1, ..."""
    return x > 0 and int(math.log2(x) + 1e-12) % 2 == 0


SETS = {"residue 2 mod 5": lambda x: x % 5 == 2,
        "fraction of x sqrt 2 below 0.3": lambda x: (x * math.sqrt(2)) % 1 < .3,
        "x >= 0": lambda x: x >= 0,
        "blocks [4^j, 2 4^j)": block}
print("1. least and largest share in windows of N places")
for name, f in SETS.items():
    c = [0]
    for x in range(-SPAN, SPAN):
        c.append(c[-1] + f(x))
    row = []
    for N in (10, 100, 1000, 10000):
        s = [(c[i + N] - c[i]) / N for i in range(0, len(c) - N)]
        row.append(f"{min(s):.3f}-{max(s):.3f}")
    print(f"   {name:32s}", " ".join(row))

print("2. free group: gain of the two bets at every word")
INV = {"a": "A", "A": "a", "b": "B", "B": "b"}


def times(g, w):
    return w[1:] if w and w[0] == INV[g] else g + w


words, layer = [""], [""]
for _ in range(7):
    layer = [g + w for w in layer for g in "aAbB" if not (w and w[0] == INV[g])]
    words += layer
gains = {}
for w in words:
    # stake on "the word begins with A", moved by A; stake on "begins with B", moved by B
    gain = sum((times(g, w)[:1] == g) - (w[:1] == g) for g in "AB")
    gains[gain] = gains.get(gain, 0) + 1
print(f"   {len(words)} words up to length 7, gains: {gains}")
assert min(gains) >= 1

print("3. levels that answer alike")
for _ in range(200):
    qs = [random.choice([lambda x, m=random.randint(2, 6), r=random.randint(0, 5): x % m == r % m,
                         lambda x, t=random.randint(-50, 50): x >= t,
                         lambda x, t=random.randint(1, 9): x % (t * t) < t]) for _ in range(5)]
    seen = {}
    for x in itertools.count():
        a = tuple(q(x) for q in qs)
        if a in seen:
            break
        seen[a] = x
    assert x <= 32 and x > seen[a]
print("   200 lists of five questions: two levels, one above the other, with the same answers among the first 33")
