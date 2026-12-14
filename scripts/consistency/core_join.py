"""
The core of approval-based committee elections under joining electorates.

A committee W of k candidates is in the core of an electorate (a list of approval sets) if no
set T of candidates is preferred to W, in the sense |A ∩ T| > |A ∩ W|, by at least |T| n / k
of the n voters.

Checked on random pairs of small electorates E and F:
  1. core(E) ∩ core(F) is contained in core(E + F)   (Open Problems, Problem 6; proved there);
  2. the core is never empty on these electorates (a case of the theorem of Becker, Greger
     and Peters);
  3. equality in 1 can fail with a non-empty intersection, so the core as a rule is not
     consistent. The first such pair is printed.

Takes about ten seconds.
"""
import itertools
import random


def core(profile, m, k):
    n = len(profile)
    proposals = [frozenset(s) for r in range(1, k + 1)
                 for s in itertools.combinations(range(m), r)]
    result = set()
    for W in itertools.combinations(range(m), k):
        W = frozenset(W)
        blocked = False
        for T in proposals:
            prefer = sum(1 for A in profile if len(A & T) > len(A & W))
            if prefer > 0 and prefer * k >= len(T) * n:
                blocked = True
                break
        if not blocked:
            result.add(W)
    return result


def main():
    random.seed(1)
    pairs = violations = empty = 0
    example = None
    for m, k in [(4, 2), (5, 2), (5, 3), (6, 3)]:
        ballots = [frozenset(s) for r in range(1, m + 1)
                   for s in itertools.combinations(range(m), r)]
        for _ in range(4000):
            E = [random.choice(ballots) for _ in range(random.randint(1, 6))]
            F = [random.choice(ballots) for _ in range(random.randint(1, 6))]
            cE, cF, cJ = core(E, m, k), core(F, m, k), core(E + F, m, k)
            pairs += 1
            if not (cE and cF and cJ):
                empty += 1
            both = cE & cF
            if not both <= cJ:
                violations += 1
            if both and both != cJ and example is None:
                example = (m, k, E, F, both, cJ)
    print(f"{pairs} pairs of electorates")
    print(f"core(E) ∩ core(F) not inside core(E + F): {violations}")
    print(f"electorates with an empty core: {empty}")
    m, k, E, F, both, cJ = example
    show = lambda sets: sorted(sorted(s) for s in sets)
    print(f"equality fails, m = {m}, k = {k}:")
    print("  E =", [sorted(a) for a in E])
    print("  F =", [sorted(a) for a in F])
    print("  core(E) ∩ core(F) =", show(both))
    print("  core(E + F) =", show(cJ))


if __name__ == "__main__":
    main()
