"""A total for maps with cuts (Where the Fixed Point Goes, Section 3b).

A map of the interval [0, 1] to itself that is continuous on finitely many pieces, here linear on
each. At a cut the map jumps, and the jump is filled with all values between. A piece or a cut
carries +1 if the filled graph passes the diagonal from above to below there, -1 from below to
above, and nothing otherwise.

1. Random maps with up to six cuts: the sum over pieces and cuts is 1 in every case.
2. The exchange of the two halves and the Liar (negation with a cut at one half): where the 1 sits.
3. The circle, as [0, 1) with the ends joined: the map x -> x / 2 has one cut, at 0, where it jumps
   from 1/2 to 0. Filled across the short way and across the long way; the total is one less the
   number of times the filled graph goes round.
Run: python3 cuts_total.py   (a few seconds)
"""
import random
from fractions import Fraction as Fr


def sign(x):
    return (x > 0) - (x < 0)


def total(cuts, ends):
    """cuts: inner cut points; ends[i] = (value at left end, value at right end) of piece i.
    Returns the contributions of the pieces and of the cuts (ties avoided by the caller)."""
    pts = [Fr(0)] + cuts + [Fr(1)]
    pieces, at_cuts = [], []
    for i, (l, r) in enumerate(ends):
        a, b = sign(l - pts[i]), sign(r - pts[i + 1])          # above or below the diagonal
        pieces.append((a - b) // 2 if a * b else None)
    for i, c in enumerate(cuts):
        a, b = sign(ends[i][1] - c), sign(ends[i + 1][0] - c)
        at_cuts.append((a - b) // 2 if a * b else None)
    return pieces, at_cuts


if __name__ == "__main__":
    random.seed(0)
    ok = n = 0
    for _ in range(20000):
        k = random.randint(0, 6)
        cuts = sorted(random.sample([Fr(j, 97) for j in range(1, 97)], k))
        ends = [(Fr(random.randint(1, 100), 101), Fr(random.randint(1, 100), 101)) for _ in range(k + 1)]
        p, c = total(cuts, ends)
        n += 1
        ok += sum(p) + sum(c) == 1
    print(f"1. {n} maps with up to six cuts: total 1 in {ok}")
    e = Fr(1, 1000)
    p, c = total([Fr(1, 2)], [(Fr(1, 2) + e, 1 - e), (e, Fr(1, 2) - e)])
    print(f"2. exchange of the halves (ends moved inwards a little): pieces {p}, cut {c}")
    p, c = total([Fr(1, 2)], [(1 - e, 1 - e), (e, e)])
    print(f"   the Liar, values below one half to true and above to false: pieces {p}, cut {c}")
    # the circle: path of the filled graph minus the diagonal, lifted to the line
    for name, jump in (("the short way, from 1/2 down to 0", Fr(-1, 2)), ("the long way, from 1/2 up to 1", Fr(1, 2))):
        rounds = Fr(1, 2) + jump                                # how often the filled graph goes round
        print(f"3. circle, x -> x / 2, cut filled {name}: the graph goes round {rounds} time(s), total {1 - rounds}")
