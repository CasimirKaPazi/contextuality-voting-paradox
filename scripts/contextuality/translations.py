"""Translations between loops (Agreement between Views, Section 8a).

A translation from S to T sends every variable of T to a variable of S, so that contexts go to
contexts or to single variables, and every value there to a value of the variable of T, so that
allowed pairs go to allowed pairs.
  1. one-to-one steps, same loop: a map f with f h = g f exists exactly when every number of turns
     after which S closes closes T as well; all permutations of up to 5 against up to 5 values;
  2. loops of different lengths: every base map and every value map, against "T has a section, or
     T is no shorter than S and the closings are contained";
  3. relations that are not one-to-one: closings contained and no translation (colourings);
  4. the majority cycle on L levels with "above" in full: no translation into a loop of one-to-one
     steps without section from three levels on; into other relations on two values, the largest L.
Run: python3 translations.py   (no packages; under a minute)
"""
import itertools
import random

random.seed(5)


def power(h, j):
    p = tuple(range(len(h)))
    for _ in range(j):
        p = tuple(h[x] for x in p)
    return p


def closings(h, top=60):
    return {j for j in range(1, top + 1) if any(x == y for x, y in enumerate(power(h, j)))}


def types(m):
    """One permutation of each cycle type on m values."""
    def parts(n, top):
        if n == 0:
            yield ()
        for a in range(min(n, top), 0, -1):
            for r in parts(n - a, a):
                yield (a,) + r
    for p in parts(m, m):
        h, s = [], 0
        for a in p:
            h += [s + (i + 1) % a for i in range(a)]
            s += a
        yield tuple(h)


N = 0
for h in (h for m in range(1, 6) for h in types(m)):
    for g in (g for m in range(1, 6) for g in types(m)):
        exists = any(all(f[h[x]] == g[f[x]] for x in range(len(h)))
                     for f in itertools.product(range(len(g)), repeat=len(h)))
        assert exists == (closings(h) <= closings(g)), (h, g)
        N += 1
print(f"1. {N} pairs of cycle types: a translation exists exactly when the closings are contained")


def loop_translation(n, h, m, g):
    """S: n contexts, last step h. T: m contexts, last step g. Tries all base maps; the value map of
    variable 0 of T determines the others, because steps are one-to-one."""
    inv_h = tuple(sorted(range(len(h)), key=lambda x: h[x]))
    k = len(h)
    for base in itertools.product(range(n), repeat=m):
        if any((base[(i + 1) % m] - base[i]) % n not in (0, 1, n - 1) for i in range(m)):
            continue
        for f0 in itertools.product(range(len(g)), repeat=k):
            f = f0
            for i in range(m):
                a, b = base[i], base[(i + 1) % m]
                step = range(k)
                if (b - a) % n == 1:
                    step = h if a == n - 1 else range(k)
                elif (a - b) % n == 1:
                    step = inv_h if b == n - 1 else range(k)
                new = [None] * k
                for v in range(k):
                    new[step[v]] = g[f[v]] if i == m - 1 else f[v]
                f = tuple(new)
            if f == f0:
                return True
    return False


N = 0
for n, m in itertools.product((3, 4, 5), repeat=2):
    for h in (h for k in (2, 3, 4) for h in types(k)):
        for g in (g for k in (2, 3) for g in types(k)):
            want = 1 in closings(g) or (n <= m and closings(h) <= closings(g))
            assert loop_translation(n, h, m, g) == want, (n, h, m, g)
            N += 1
print(f"2. {N} pairs of loops with 3 to 5 contexts: as stated")


def complete(k):
    return {(x, y) for x in range(k) for y in range(k) if x != y}


def closes(E, k, j):
    reach = {(x, x) for x in range(k)}
    for _ in range(j):
        reach = {(x, z) for x, y in reach for y2, z in E if y == y2}
    return any(x == y for x, y in reach)


assert all(closes(complete(3), 3, j) == closes(complete(4), 4, j) for j in range(1, 20))
assert not any(all((f[x], f[y]) in complete(3) for x, y in complete(4)) for f in itertools.product(range(3), repeat=4))
print("3. 'different' on four values and on three: same closings, no translation from the first to the second")


def from_order(L, T):
    """T: list of relations on two values. Value maps f_i: levels -> {0, 1} with x > y => (f_i x, f_i+1 y) in T_i."""
    n = len(T)
    maps = list(itertools.product((0, 1), repeat=L))
    ok = [{(f, g) for f in maps for g in maps if all((f[x], g[y]) in R for x in range(L) for y in range(x))} for R in T]
    for start in maps:
        at = {start}
        for P in ok:
            at = {g for f, g in P if f in at}
        if start in at:
            return True
    return False


eq, ne = {(0, 0), (1, 1)}, {(0, 1), (1, 0)}
print("4. majority cycle of three into the Liar:", {L: from_order(L, [ne] * 3) for L in (1, 2, 3, 4)})
pairs = list(itertools.product((0, 1), repeat=2))
rels = [set(c) for r in range(1, 5) for c in itertools.combinations(pairs, r)]
best, N = {}, 0
for T in itertools.product(rels, repeat=3):
    if any(all((s[i], s[(i + 1) % 3]) in T[i] for i in range(3)) for s in itertools.product((0, 1), repeat=3)):
        continue
    N += 1
    L = 1
    while from_order(L + 1, T):
        L += 1
        assert L < 7
    best[L] = best.get(L, 0) + 1
print(f"   all {N} loops of three relations on two values without section: largest number of levels with a translation "
      f"{dict(sorted(best.items()))}")
