"""The way round a face of two motions, and when it leaves nothing in place
(Where the Fixed Point Goes, Section 3d).

For one-to-one motions m, n of a finite set the way round the face is
m n m^-1 n^-1.  Checked:

 1. All pairs on 3, 4 and 5 values in which each motion leaves a value in
    place, none in common, and the two do not commute: how often the way
    round the face leaves nothing in place.
 2. For each such pair, the group the two generate and the group generated
    by its ways round faces (the commutator subgroup).  If every member of
    the latter but rest leaves nothing in place, so does the way round the
    face of the pair (the proposition); how often the converse fails.
 3. Families: all motions of 3 values; the even motions of 4; the motions
    of a square; x -> a x + b on the whole numbers mod a prime p and mod 9:
    is the commutator subgroup free of fixed points, and what do the
    motions outside it leave in place.
"""
from itertools import permutations, product


def mul(a, b):            # a after b
    return tuple(a[x] for x in b)


def inv(a):
    r = [0] * len(a)
    for i, x in enumerate(a):
        r[x] = i
    return tuple(r)


def fix(a):
    return sum(1 for i, x in enumerate(a) if i == x)


def comm(a, b):
    return mul(mul(a, b), mul(inv(a), inv(b)))


def generate(gens, k):
    e = tuple(range(k))
    G, frontier = {e}, [e]
    while frontier:
        nxt = []
        for g in frontier:
            for s in gens:
                h = mul(s, g)
                if h not in G:
                    G.add(h); nxt.append(h)
        frontier = nxt
    return G


def derived(G, k):
    cs = {comm(a, b) for a in G for b in G}
    return generate(list(cs), k) if cs else {tuple(range(k))}


def free(H):
    return all(fix(h) == 0 for h in H if fix(h) != len(h))


def part12():
    for k in (3, 4, 5):
        S = list(permutations(range(k)))
        pairs = holds = sub_free = conv_fail = 0
        cache = {}
        for m, n in product(S, S):
            if fix(m) == 0 or fix(n) == 0:
                continue
            if any(m[x] == x and n[x] == x for x in range(k)):
                continue
            c = comm(m, n)
            if fix(c) == k:
                continue
            pairs += 1
            ok = fix(c) == 0
            holds += ok
            G = frozenset(generate([m, n], k))
            if G not in cache:
                cache[G] = free(derived(G, k))
            sub_free += cache[G]
            assert ok or not cache[G]          # the proposition
            conv_fail += ok and not cache[G]
        print(f"{k} values: {pairs} pairs, the way round the face leaves nothing in place for {holds}; "
              f"the commutator subgroup is free of fixed points for {sub_free}; "
              f"nothing in place although it is not free: {conv_fail}")


def family(name, gens, k):
    G = generate(gens, k)
    D = derived(G, k)
    outside = sorted({fix(g) for g in G if g not in D})
    print(f"{name}: {len(G)} motions, {len(D)} in the commutator subgroup, free of fixed points: {free(D)}; "
          f"the others leave in place {outside} values")


def part3():
    family("all motions of 3 values", [(1, 0, 2), (1, 2, 0)], 3)
    family("all motions of 4 values", [(1, 0, 2, 3), (1, 2, 3, 0)], 4)
    family("even motions of 4 values", [(1, 2, 0, 3), (0, 2, 3, 1)], 4)
    family("motions of a square on its corners", [(1, 2, 3, 0), (0, 3, 2, 1)], 4)
    for p in (5, 7, 9):
        units = [a for a in range(1, p) if all(a * b % p != 0 for b in range(1, p))]
        gens = [tuple((x + 1) % p for x in range(p))] + [tuple(a * x % p for x in range(p)) for a in units]
        family(f"x -> a x + b mod {p}", gens, p)
    gens = [tuple((x + 1) % 6 for x in range(6)), tuple((-x) % 6 for x in range(6))]
    family("turns and mirrors of 6 values in a circle", gens, 6)


if __name__ == "__main__":
    part12(); part3()
