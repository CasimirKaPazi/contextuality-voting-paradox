"""
Proportional approval voting and the core with eight seats (Open Problems, Problem 6).

1. Example 4.3 of Peters (2025): four voters, ten candidates, eight seats.  Proportional
   approval voting (PAV) has 13 winning committees, one of them outside the core.
2. Added voters who approve every candidate change no PAV score and join no objection, but
   they raise the quota.  With them the thirteenth committee is in the core of the union,
   so the rule "the PAV committees that are in the core" is not consistent.
3. Breaking PAV ties by a second sum over voters, with weights 1/j^2 in place of 1/j,
   leaves exactly the twelve committees in the core in this example.
4. A search for other electorates with eight seats in which PAV has a winning committee
   outside the core, and whether the rule of 3 stays inside the core there.

Committees and approval sets are bit masks.  Takes about a minute.
"""
import itertools
import random
from fractions import Fraction

K = 8
H = [Fraction(0)]
Q = [Fraction(0)]
for j in range(1, 17):
    H.append(H[-1] + Fraction(1, j))
    Q.append(Q[-1] + Fraction(1, j * j))


def mask(cands):
    out = 0
    for c in cands:
        out |= 1 << c
    return out


def subsets(m, sizes):
    return [mask(c) for r in sizes for c in itertools.combinations(range(m), r)]


def best(profile, committees, weights):
    score = {W: sum(weights[bin(A & W).count("1")] for A in profile) for W in committees}
    top = max(score.values())
    return {W for W in committees if score[W] == top}


def in_core(profile, W, proposals):
    n = len(profile)
    own = [bin(A & W).count("1") for A in profile]
    for T in proposals:
        prefer = sum(1 for A, u in zip(profile, own) if bin(A & T).count("1") > u)
        if prefer and prefer * K >= bin(T).count("1") * n:
            return False
    return True


def name(W, m):
    return "{" + ",".join(f"c{i + 1}" for i in range(m) if W >> i & 1) + "}"


def example():
    m = 10
    E = [mask({0, 1, 2}), mask({0, 1, 3}), mask(range(4, 10)), mask(range(4, 10))]
    committees = subsets(m, [K])
    proposals = subsets(m, range(1, K + 1))
    pav = best(E, committees, H)
    core = {W for W in pav if in_core(E, W, proposals)}
    outside = pav - core
    print(f"Example 4.3: {len(pav)} PAV committees, {len(core)} of them in the core")
    print("  outside the core:", [name(W, m) for W in outside])
    everything = mask(range(m))
    for extra in (1, 4, 28):
        union = E + [everything] * extra
        same = best(union, committees, H) == pav
        inside = all(in_core(union, W, proposals) for W in outside)
        print(f"  with {extra} voters approving all: PAV unchanged {same}, "
              f"that committee in the core of the union {inside}")
    second = best(E, pav, Q)
    print(f"  PAV, then weights 1/j^2: {len(second)} committees, equal to the PAV committees "
          f"in the core: {second == core}")


def search(trials=4000, seed=3):
    rng = random.Random(seed)
    m = 10
    committees = subsets(m, [K])
    proposals = subsets(m, range(1, K + 1))
    found = lex_fails = 0
    for _ in range(trials):
        # two blocs of equal size, as in the example: in the first, voters share some
        # candidates and each has some of her own; in the second, voters approve one large
        # set, sometimes with a candidate dropped
        half = rng.randint(1, 3)
        shared = rng.sample(range(m), rng.randint(1, 3))
        rest = [c for c in range(m) if c not in shared]
        rng.shuffle(rest)
        own = rest[:rng.randint(1, 3) * half]
        big = rest[len(own):]
        if len(big) < 2:
            continue
        E = []
        for i in range(half):
            E.append(mask(shared + own[i::half][:rng.randint(1, 2)]))
        for i in range(half):
            E.append(mask(big if rng.random() < 0.7 else rng.sample(big, max(1, len(big) - 1))))
        pav = best(E, committees, H)
        if len(pav) == 1:
            continue
        outside = {W for W in pav if not in_core(E, W, proposals)}
        if not outside:
            continue
        found += 1
        if best(E, pav, Q) & outside:
            lex_fails += 1
    print(f"search: {trials} electorates; PAV has a committee outside the core in {found}; "
          f"PAV then 1/j^2 chooses one outside the core in {lex_fails}")


if __name__ == "__main__":
    example()
    search()
