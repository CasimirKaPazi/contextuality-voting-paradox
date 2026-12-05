"""The join scenario for four alternatives: where the thresholds lie.

Anonymous rules on m alternatives, profiles of at most n voters, joins {p, q, p + q} as contexts,
the Condorcet principle as boundary condition (electorate_scenario.py, which reaches only four
voters for m = 4). This script decides the same questions by satisfiability and reaches further.

Results for m = 4 (for m = 3 it reproduces 8 and 9):
  deterministic rules: a consistent Condorcet extension exists up to 4 voters, none from 5;
  lotteries drawn jointly: a rule exists up to 6 voters, none from 7.

How each is decided.
  Existence is shown by a rule that depends only on the class of a profile, that is, on its size
  and its pairwise counts. For lotteries the rule has probabilities 0, 1/2, 1; with such values
  the joint-draw condition L(p + q)(x) >= L(p)(x) + L(q)(x) - 1 says: certain in both parts gives
  certain in the join, and certain in one part and possible in the other gives possible in the
  join. The rule found is then checked against the condition on every join of classes.
  Non-existence of deterministic rules is decided on all profiles (not only classes).
  Non-existence of lotteries is shown by a star: a profile q without a Condorcet winner and, for
  every candidate x, an electorate p_x with Condorcet winner x whose join with q has another
  Condorcet winner. Then L(q)(x) = 0 for every x. Whether a star exists depends only on classes.
  Conversely, if no star fits into n voters then the supports "all candidates that no star
  excludes" satisfy every condition that involves a part with a Condorcet winner, so the star is
  the only obstruction of this kind; that a rule in halves exists at 6 voters shows more.

Part 2 also finds rules that satisfy participation as well (for joint draws: the lottery with an
added voter first-order dominates the lottery without, for that voter), deterministic up to 4
voters and in halves up to 6. So for four alternatives the two constraints together fail from
the same sizes as the joins alone.

Part 3 lists the stars at seven voters; q has the class of a cycle of four voters such as abcd,
bcda, cdab, dabc, and each p_x has three voters.

With --local the script checks instead that every electorate of five or six voters, taken as a
context with all its sub-electorates, has a local section (about five minutes).

Needs the package python-sat. Run: python3 four_alternatives.py [m]   (under a minute for m = 4)
"""
import itertools
import sys
from itertools import combinations_with_replacement, permutations

from pysat.solvers import Cadical153

NAMES = 'abcd'


def setting(m):
    pairs = list(itertools.combinations(range(m), 2))
    R = list(permutations(range(m)))
    vec = [tuple(1 if r.index(x) < r.index(y) else 0 for x, y in pairs) for r in R]
    return pairs, R, vec


def classes(m, n):
    """C[s]: the classes (vectors of pairwise counts) of the profiles with s voters."""
    pairs, R, vec = setting(m)
    C = [None, set(vec)]
    for s in range(2, n + 1):
        C.append({tuple(a + b for a, b in zip(c, v)) for c in C[s - 1] for v in set(vec)})
    return C


def cw(m, s, c):
    """Condorcet winner of a class with s voters, or None."""
    pairs = list(itertools.combinations(range(m), 2))
    for x in range(m):
        if all((2 * k > s) if i == x else (2 * (s - k) > s) for (i, j), k in zip(pairs, c) if x in (i, j)):
            return x
    return None


def solve(m, n, mode, level, extensions=False):
    """mode 'det' (one winner) or 'half' (probabilities in halves); level 'class' or 'profile'.
    Returns None if there is no rule, else the rule as a dictionary (size, item) -> values."""
    pairs, R, vec = setting(m)
    if level == 'class':
        C = classes(m, n)
        P = [None] + [sorted(C[s]) for s in range(1, n + 1)]
        cls = lambda p: p
        join = lambda u, v: tuple(a + b for a, b in zip(u, v))
    else:
        P = [None] + [list(combinations_with_replacement(range(len(R)), s)) for s in range(1, n + 1)]
        cls = lambda p: tuple(sum(vec[r][i] for r in p) for i in range(len(pairs)))
        join = lambda u, v: tuple(sorted(u + v))
    g = Cadical153()
    W, var, nv = {}, {}, 0
    for s in range(1, n + 1):
        for p in P[s]:
            w = cw(m, s, cls(p))
            W[s, p] = w
            if w is None:
                b = nv
                var[s, p] = b
                nv += 2 * m
                H = [b + 1 + x for x in range(m)]          # x is possible
                F = [b + m + 1 + x for x in range(m)]      # x is certain
                g.add_clause(H)
                for x in range(m):
                    g.add_clause([-F[x], H[x]])
                    g.add_clause([-H[x], F[x]] + [H[y] for y in range(m) if y != x])
                    for y in range(m):
                        if y != x:
                            g.add_clause([-F[x], -H[y]])
                if mode == 'det':
                    for x, y in itertools.combinations(range(m), 2):
                        g.add_clause([-H[x], -H[y]])
                else:
                    for x, y, z in itertools.combinations(range(m), 3):
                        g.add_clause([-H[x], -H[y], -H[z]])

    def lits(s, p, x):
        w = W[s, p]
        if w is not None:
            return w == x, w == x
        return var[s, p] + 1 + x, var[s, p] + m + 1 + x

    def implies(premises, conclusion):
        if conclusion is True or False in premises:
            return
        clause = [-l for l in premises if l is not True]
        if conclusion is not False:
            clause.append(conclusion)
        g.add_clause(clause)

    for s1 in range(1, n):
        for s2 in range(s1, n - s1 + 1):
            for i, u in enumerate(P[s1]):
                wu = W[s1, u]
                for v in (P[s2][i:] if s1 == s2 else P[s2]):
                    wv = W[s2, v]
                    if wu is not None and wv is not None:
                        continue
                    w = join(u, v)
                    for x in (range(m) if wu is None and wv is None else [wu if wu is not None else wv]):
                        hu, fu = lits(s1, u, x)
                        hv, fv = lits(s2, v, x)
                        hw, fw = lits(s1 + s2, w, x)
                        implies([fu, fv], fw)
                        implies([fu, hv], hw)
                        implies([hu, fv], hw)
    if extensions:
        # participation for joint draws: L(p + v) dominates L(p) for the added voter v (classes only)
        for s in range(1, n):
            for p in P[s]:
                for r, v in zip(R, vec):
                    q = join(p, v)
                    for t in range(1, m):
                        top, rest = r[:t], r[t:]
                        for x in top:      # possible inside the top set stays possible inside it
                            hx = lits(s, p, x)[0]
                            tops = [lits(s + 1, q, y)[0] for y in top]
                            if hx is False or True in tops:
                                continue
                            g.add_clause(([] if hx is True else [-hx]) + [l for l in tops if l is not False])
                        for z in rest:     # certain inside the top set stays certain inside it
                            hz = lits(s + 1, q, z)[0]
                            outs = [lits(s, p, y)[0] for y in rest]
                            if hz is False or True in outs:
                                continue
                            g.add_clause(([] if hz is True else [-hz]) + [l for l in outs if l is not False])
    if not g.solve():
        return None
    model = set(l for l in g.get_model() if l > 0)
    rule = {}
    for s in range(1, n + 1):
        for p in P[s]:
            if W[s, p] is not None:
                rule[s, p] = tuple(2 if x == W[s, p] else 0 for x in range(m))
            else:
                b = var[s, p]
                rule[s, p] = tuple(2 if b + m + 1 + x in model else (1 if b + 1 + x in model else 0)
                                   for x in range(m))
    return rule


def check_rule(m, n, rule):
    """The rule (probabilities in halves, on classes) against the definition, on every join."""
    by_size = {}
    for (s, c), val in rule.items():
        assert sum(val) == 2
        w = cw(m, s, c)
        assert w is None or val[w] == 2
        by_size.setdefault(s, []).append(c)
    for s1 in range(1, n):
        for s2 in range(s1, n - s1 + 1):
            for u in by_size[s1]:
                for v in by_size[s2]:
                    w = rule[s1 + s2, tuple(a + b for a, b in zip(u, v))]
                    if any(w[x] < rule[s1, u][x] + rule[s2, v][x] - 2 for x in range(m)):
                        return False
    return True


def check_participation(m, n, rule):
    """L(p + v) first-order dominates L(p) for the added voter v, on every extension of classes."""
    pairs, R, vec = setting(m)
    for (s, c), val in rule.items():
        if s == n:
            continue
        for r, v in zip(R, vec):
            ext = rule[s + 1, tuple(a + b for a, b in zip(c, v))]
            if any(sum(ext[x] for x in r[:t]) < sum(val[x] for x in r[:t]) for t in range(1, m)):
                return False
    return True


def some_profile(m, s, c):
    pairs, R, vec = setting(m)
    for ms in combinations_with_replacement(range(len(R)), s):
        if tuple(sum(vec[r][i] for r in ms) for i in range(len(pairs))) == c:
            return ' '.join(''.join(NAMES[x] for x in R[r]) for r in ms)


def stars(m, n):
    C = classes(m, n)
    W = {(s, c): cw(m, s, c) for s in range(1, n + 1) for c in C[s]}
    out = []
    for sq in range(1, n):
        for q in sorted(C[sq]):
            if W[sq, q] is not None:
                continue
            witness = {}
            for sp in range(1, n - sq + 1):
                for p in sorted(C[sp]):
                    x = W[sp, p]
                    if x is None or x in witness:
                        continue
                    w = W[sp + sq, tuple(a + b for a, b in zip(p, q))]
                    if w is not None and w != x:
                        witness[x] = (sp, p, w)
            if len(witness) == m:
                out.append((sq, q, witness))
    return out


def electorates_without_local_section(m, n):
    """Whole electorates as contexts (electorate_contexts.py): the electorates of n voters whose
    sub-electorates admit no consistent Condorcet extension. By renaming, one ballot is the first
    ranking."""
    from collections import Counter
    from pysat.solvers import Minisat22
    pairs, R, vec = setting(m)
    cache = {}

    def winner(p):
        if p not in cache:
            cache[p] = cw(m, len(p), tuple(sum(vec[r][i] for r in p) for i in range(len(pairs))))
        return cache[p]

    missing = []
    for N in combinations_with_replacement(range(len(R)), n):
        if N[0] != 0:
            break
        S = set()
        for k in range(1, n + 1):
            S.update(itertools.combinations(N, k))
        S = sorted(S)
        var = {q: i * m for i, q in enumerate(q for q in S if winner(q) is None)}
        clauses = []
        for q, b in var.items():
            clauses.append([b + 1 + x for x in range(m)])
            clauses += [[-(b + 1 + x), -(b + 1 + y)] for x, y in itertools.combinations(range(m), 2)]
        cN = Counter(N)
        for i, u in enumerate(S):
            cu = Counter(u)
            for v in S[i:]:
                if len(u) + len(v) > n:
                    continue
                both = cu + Counter(v)
                if any(both[r] > cN[r] for r in both):
                    continue
                w = tuple(sorted(u + v))
                wu, wv, ww = winner(u), winner(v), winner(w)
                if wu is not None and wv is not None:
                    continue
                for x in (range(m) if wu is None and wv is None else [wu if wu is not None else wv]):
                    if ww == x:
                        continue
                    clause = [] if ww is not None else [var[w] + 1 + x]
                    if wu is None:
                        clause.append(-(var[u] + 1 + x))
                    if wv is None:
                        clause.append(-(var[v] + 1 + x))
                    clauses.append(clause)
        with Minisat22(bootstrap_with=clauses) as g:
            if not g.solve():
                missing.append(N)
    return missing


def main():
    if '--local' in sys.argv:
        for n in (5, 6):
            print(f"electorates of {n} voters, four alternatives, without a local section:",
                  len(electorates_without_local_section(4, n)), flush=True)
        return
    m = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    det, lot = (4, 5), (6, 7)
    if m == 3:
        det, lot = (7, 8), (8, 9)
    r = solve(m, det[0], 'det', 'class')
    print(f"Part 1: m = {m}. Deterministic rule on classes up to {det[0]} voters:",
          'found, checked: %s' % check_rule(m, det[0], r) if r else 'none')
    print(f"        deterministic rule on all profiles up to {det[1]} voters:",
          'exists' if solve(m, det[1], 'det', 'profile') else 'none', flush=True)
    r = solve(m, lot[0], 'half', 'class')
    print(f"Part 2: lottery rule in halves on classes up to {lot[0]} voters:",
          'found, checked: %s' % check_rule(m, lot[0], r) if r else 'none', flush=True)
    print(f"        stars within {lot[0]} voters: {len(stars(m, lot[0]))}")
    for size, mode in ((det[0], 'det'), (lot[0], 'half')):
        r = solve(m, size, mode, 'class', extensions=True)
        print(f"        with participation as well, {'deterministic' if mode == 'det' else 'in halves'}, "
              f"up to {size} voters:",
              'found, checked: %s' % (check_rule(m, size, r) and check_participation(m, size, r)) if r else 'none',
              flush=True)
    st = stars(m, lot[1])
    print(f"Part 3: stars within {lot[1]} voters: {len(st)}")
    for sq, q, witness in st:
        print('  q =', some_profile(m, sq, q))
        for x, (sp, p, w) in sorted(witness.items()):
            print(f"    {NAMES[x]}: p = {some_profile(m, sp, p)}, Condorcet winner {NAMES[x]}; "
                  f"p + q has Condorcet winner {NAMES[w]}")


if __name__ == '__main__':
    main()
