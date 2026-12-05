"""Demands and one concession: for any number of outcomes, a two-player form with a
common veto on which neither player admits a rational diagonal.
(Working note "A tight form without a rational diagonal", Section 5a, Theorem C.)

Outcomes are a veto c and a set X.  A strategy is a pair (Z, y): a set Z of demands
and a concession y outside Z, or y = c for no concession.  The acceptable set is
Z with y.  If the players share a demand, the first shared demand is the outcome.
Otherwise, if exactly one outcome of X is acceptable to both, it is the outcome.
Otherwise the outcome is c.

Checks, for |X| = 2, 3 (and 4 with the argument `4`):
- the form is symmetric, the strategy (no demand, no concession) is constant c,
  and every line holds c;
- for every pair of strict orders P, Q the strategy named in the proof is a strict
  Nash strategy: y is what the opponent likes best among c and the outcomes the
  player prefers to c, and Z is everything the player prefers to y;
- for |X| = 2, 3: the brute-force test of diag2.py finds no rational diagonal, and
  after removing duplicate lines no single line can be deleted.

Plain Python, no dependencies.  `python3 veto_construction.py [4] [print]`
"""
import sys
from itertools import combinations, permutations
import diag2


def strategies(X):
    return [(frozenset(Z), y) for j in range(len(X) + 1) for Z in combinations(X, j)
            for y in ['c'] + [x for x in X if x not in Z]]


def outcome(s1, s2):
    (Z1, y1), (Z2, y2) = s1, s2
    if Z1 & Z2:
        return min(Z1 & Z2)
    both = (Z1 | {y1}) & (Z2 | {y2}) - {'c'}
    return next(iter(both)) if len(both) == 1 else 'c'


def named_strategy(X, P, Q):
    rp = {o: i for i, o in enumerate(P)}
    rq = {o: i for i, o in enumerate(Q)}
    above_c = [x for x in X if rp[x] < rp['c']]
    y = min(above_c + ['c'], key=lambda o: rq[o])
    return (frozenset(x for x in X if rp[x] < rp[y]), y)


def check(X, brute):
    S = strategies(X)
    n = len(S)
    G = [[outcome(r, s) for s in S] for r in S]
    outs = ['c'] + list(X)
    prefs = list(permutations(outs))
    assert all(G[i][j] == G[j][i] for i in range(n) for j in range(n))
    assert all(v == 'c' for v in G[S.index((frozenset(), 'c'))])
    assert all('c' in row for row in G)
    support = [set(row) for row in G]
    for P in prefs:
        rp = {o: i for i, o in enumerate(P)}
        for Q in prefs:
            rq = {o: i for i, o in enumerate(Q)}
            r = S.index(named_strategy(X, P, Q))
            y = min(support[r], key=lambda o: rq[o])       # the opponent's favourite in the line
            assert y == S[r][1]
            assert not any(G[r][s] == y and any(rp[o] < rp[y] for o in support[s]) for s in range(n))
    distinct = [i for i in range(n) if G[i] not in G[:i]]
    H = [[G[i][j] for j in distinct] for i in distinct]
    print(f"{len(outs)} outcomes: {n} strategies, {len(distinct)} distinct; "
          f"the named strategy is a strict Nash strategy under all {len(prefs) ** 2} pairs")
    if brute:
        def no_diagonal(rows):
            flat = tuple(v for row in rows for v in row)
            return (set(flat) == set(outs)
                    and diag2.works_brute(flat, len(rows), len(rows[0]), outs, prefs) is None)
        assert no_diagonal(G) and no_diagonal(H)
        assert not diag2.dictator(tuple(v for row in H for v in row), len(H), len(H), outs)
        m = len(H)
        assert not any(no_diagonal(H[:i] + H[i + 1:]) for i in range(m))
        assert not any(no_diagonal([row[:j] + row[j + 1:] for row in H]) for j in range(m))
        print(f"   brute force: no rational diagonal; no line of the {m} x {m} form can be deleted")
    return [S[i] for i in distinct], H


if __name__ == '__main__':
    sizes = ['ab', 'abd'] + (['abde'] if '4' in sys.argv else [])
    for X in sizes:
        S, H = check(X, brute=len(X) <= 3)
        if 'print' in sys.argv and len(X) <= 3:
            for s, row in zip(S, H):
                print('  ', ' '.join(row), '  ', ''.join(sorted(s[0])) or '-', s[1] if s[1] != 'c' else '-')
