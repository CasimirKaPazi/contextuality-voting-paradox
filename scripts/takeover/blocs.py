"""Majority rule, a ruler, and a proportional lottery when voters form blocs.

There are two blocs, a larger one of size a and a smaller one of size b, with
a + b odd. On each issue every bloc has a position, +1 or -1 with equal
chance, independently. Each voter takes her bloc's position with probability
(1 + r)/2 and the opposite one otherwise, independently; r = 0 gives
independent voters and r = 1 blocs that vote as one.

For a member of each bloc, the chance of being on the winning side of an
issue under four regimes:
  majority        each issue decided by majority;
  own ruler       a fixed other member of her own bloc decides;
  other ruler     a fixed member of the other bloc decides;
  random ballot   on each issue the position of a voter drawn at random.

Printed for several sizes and values of r, with the smallest r (on a grid of
0.01) from which a member of the smaller bloc does better under the random
ballot, or under a ruler of her own bloc, than under majority, and the range
of r in which a member of the larger bloc does better under a ruler of her
own bloc than under majority.

Last, the same choice for a voter who does not know which bloc will be the
larger. With probability q her bloc is the larger one, whenever that matters.
If takeovers are allowed, the larger bloc installs a ruler of its own for
good; if not, issues are decided by majority for good. Printed: the largest q
at which she still prefers to refuse.

Used in notes/alignment/refusing-takeover.md, Section 2.
Standard library only. Run time: seconds.
"""
from math import comb


def binom(n, p):
    return [comb(n, k) * p**k * (1 - p)**(n - k) for k in range(n + 1)]


def convolve(x, y):
    out = [0.0] * (len(x) + len(y) - 1)
    for i, u in enumerate(x):
        for j, v in enumerate(y):
            out[i + j] += u * v
    return out


def majority_win(a, b, r, own):
    """Chance that a member of the bloc `own` ('a' or 'b') is in the majority."""
    p = (1 + r) / 2
    n = a + b
    total = 0.0
    for sa in (1, -1):
        for sb in (1, -1):
            pa = p if sa == 1 else 1 - p          # chance of voting +1
            pb = p if sb == 1 else 1 - p
            mine = pa if own == "a" else pb
            others = convolve(binom(a - (own == "a"), pa),
                              binom(b - (own == "b"), pb))
            need = (n - 1) // 2                  # others on her side needed
            plus = sum(others[need:])            # she votes +1
            minus = sum(others[:len(others) - need])   # she votes -1
            total += 0.25 * (mine * plus + (1 - mine) * minus)
    return total


def table(a, b, r):
    n = a + b
    same, other = 0.5 + r * r / 2, 0.5
    out = {}
    for own, size, rest in (("a", a, b), ("b", b, a)):
        ballot = (1 + (size - 1) * same + rest * other) / n
        out[own] = (majority_win(a, b, r, own), same, other, ballot)
    return out


def refusal_threshold(a, b, r):
    """Largest chance q of belonging to the larger bloc at which refusing
    takeovers is at least as good as allowing them; None if refusing is
    better for every q."""
    t = table(a, b, r)
    v_large, v_small, ruler = t["a"][0], t["b"][0], 0.5 + r * r / 2
    # refuse: q v_large + (1 - q) v_small;  allow: q ruler + (1 - q) / 2
    slope = (ruler - 0.5) - (v_large - v_small)
    if slope <= 0:
        return None
    q = (v_small - 0.5) / slope
    return None if q >= 1 else q


if __name__ == "__main__":
    for a, b in ((5, 4), (6, 5), (9, 4), (51, 50), (60, 41)):
        print(f"blocs of {a} and {b}")
        print("     r   larger bloc: majority  own ruler  random ballot"
              "   smaller bloc: majority  own ruler  random ballot")
        for r in (0, 0.3, 0.5, 0.7, 0.9, 1):
            t = table(a, b, r)
            print(f"   {r:3}                {t['a'][0]:.3f}      {t['a'][1]:.3f}"
                  f"      {t['a'][3]:.3f}                  {t['b'][0]:.3f}"
                  f"      {t['b'][1]:.3f}      {t['b'][3]:.3f}")
        cross = next(k / 100 for k in range(101)
                     if table(a, b, k / 100)["b"][3] > table(a, b, k / 100)["b"][0])
        own = next(k / 100 for k in range(101)
                   if table(a, b, k / 100)["b"][1] > table(a, b, k / 100)["b"][0])
        print(f"   smaller bloc prefers the random ballot to majority from r = {cross},"
              f" and a ruler of its own from r = {own}")
        window = [k / 100 for k in range(100)
                  if table(a, b, k / 100)["a"][1] > table(a, b, k / 100)["a"][0] + 1e-12]
        print("   larger bloc prefers a ruler of its own to majority "
              + (f"for r from {window[0]} to {window[-1]}" if window else "for no r"))

    print("refusing takeovers is preferred while the chance of being in the")
    print("larger bloc is below (a dash: for every chance)")
    print("   blocs      r = 0.5    0.7    0.9   0.95   0.99")
    for a, b in ((5, 4), (11, 10), (51, 50), (60, 41)):
        cells = []
        for r in (0.5, 0.7, 0.9, 0.95, 0.99):
            q = refusal_threshold(a, b, r)
            cells.append("    -  " if q is None else f"{q:7.2f}")
        print(f"   {a:>2} and {b:<2} " + "".join(cells))
