"""One voter deciding every issue, or each issue decided by majority.

A profile gives each of n voters (n odd) a position +1 or -1 on each of m
issues. A voter's score under a regime is the number of issues decided her
way. Regime M decides each issue by majority; regime D_j lets voter j decide
all of them.

1. Exhaustive check for n = 3 (m up to 5) and n = 5 (m up to 4): at no
   profile does a strict majority of voters score strictly higher under some
   D_j than under M.
2. Random search for n = 7 and n = 9: profiles where a strict majority does.
3. Before positions are known (independent, each side equally likely): the
   chance of being on the winning side under M and under another's rule.

Used in notes/alignment/refusing-takeover.md, Section 2.
Standard library only. Run time: about a minute.
"""
import itertools
import random
from math import comb


def most_preferring_a_ruler(P):
    """Largest number of voters scoring strictly higher under some D_j."""
    n, m = len(P), len(P[0])
    maj = [1 if sum(P[i][k] for i in range(n)) > 0 else -1 for k in range(m)]
    w_m = [sum(P[i][k] == maj[k] for k in range(m)) for i in range(n)]
    best, who = 0, None
    for j in range(n):
        c = sum(sum(P[i][k] == P[j][k] for k in range(m)) > w_m[i]
                for i in range(n))
        if c > best:
            best, who = c, j
    return best, who


def exhaustive(n, m):
    worst = 0
    for flat in itertools.product((1, -1), repeat=n * m):
        P = [flat[i * m:(i + 1) * m] for i in range(n)]
        worst = max(worst, most_preferring_a_ruler(P)[0])
    return worst


def search(n, m, trials, rng):
    best, example = 0, None
    for _ in range(trials):
        P = [[rng.choice((1, -1)) for _ in range(m)] for _ in range(n)]
        c, j = most_preferring_a_ruler(P)
        if c > best:
            best, example = c, (P, j)
    return best, example


if __name__ == "__main__":
    print("1. exhaustive: most voters strictly better off under a ruler")
    for n, ms in ((3, (1, 2, 3, 4, 5)), (5, (1, 2, 3, 4))):
        for m in ms:
            print(f"   n={n} m={m}: {exhaustive(n, m)} of {n}")
    print("2. random search")
    rng = random.Random(1)
    for n, m in ((7, 5), (9, 7)):
        best, (P, j) = search(n, m, 100000, rng)
        print(f"   n={n} m={m}: {best} of {n}, ruler is voter {j + 1}")
        for row in P:
            print("     ", " ".join("+" if x > 0 else "-" for x in row))
    print("3. chance of being on the winning side, positions not yet known")
    for n in (3, 5, 7, 9, 11, 101):
        p = 0.5 + comb(n - 1, (n - 1) // 2) / 2 ** n
        print(f"   n={n}: majority {p:.4f}, another's rule 0.5000")
