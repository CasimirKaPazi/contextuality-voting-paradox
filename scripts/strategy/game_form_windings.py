"""Game forms over the product of the players' loops of rankings (Loops inside a System, Section 9a).

Three outcomes 0, 1, 2 on a triangle 0 -> 1 -> 2 -> 0; the six rankings in the order of the hexagon
abc, bac, bca, cba, cab, acb. A game form gives every profile of strategies an outcome.

1. Two players with up to three strategies each, all forms that take all three outcomes: forms with a
   dominant strategy for every player at every ranking; forms with a Nash equilibrium at every profile
   of rankings; those among them in which all equilibria of a profile have one outcome. For the last the
   outcome is one player's top, and that player can force every outcome.
2. The same for three players with two strategies each.
3. Where equilibria exist and their outcomes differ: across a swap that raises y over x, the set of
   equilibrium outcomes can lose x and gain y and nothing else.
4. A player's winding at given strategies of the others is 1 exactly when every outcome can be reached.
5. Strike one outcome, then the other chooses, solved backwards: the outcome function, its windings and
   the squares that carry winding.
6. Three players: the first names an outcome, and the other two can together turn it one place further.
   Every equilibrium gives the first player's top, and the first player forces no outcome.

Takes a few seconds.
"""
from itertools import product

HEX = [(0, 1, 2), (1, 0, 2), (1, 2, 0), (2, 1, 0), (2, 0, 1), (0, 2, 1)]   # best first
RANK = [{x: r.index(x) for x in range(3)} for r in HEX]
# the swap from ranking k to k+1 lowers LOW[k] and raises HIGH[k]
LOW = [next(x for x in range(3) for y in range(3) if RANK[k][x] < RANK[k][y] and RANK[(k + 1) % 6][x] > RANK[(k + 1) % 6][y]) for k in range(6)]
HIGH = [next(y for x in range(3) for y in range(3) if RANK[k][x] < RANK[k][y] and RANK[(k + 1) % 6][x] > RANK[(k + 1) % 6][y]) for k in range(6)]


def step(a, b):
    return 0 if a == b else (1 if (a + 1) % 3 == b else -1)


def winding(seq):
    return sum(step(seq[i], seq[(i + 1) % len(seq)]) for i in range(len(seq))) // 3


def analyse(shape):
    n = len(shape)
    cells = list(product(*[range(m) for m in shape]))
    idx = {c: i for i, c in enumerate(cells)}
    # for every player and cell, the cells reached by that player's deviations
    dev = [[[idx[c[:p] + (t,) + c[p + 1:]] for t in range(shape[p])] for c in cells] for p in range(n)]
    out = dict(forms=0, dominant=0, dominant_dictatorial=0, solvable=0, unique=0, unique_top=0, unique_forcing=0,
               swap_rule_ok=True, winding_ok=True, example=None)
    for g in product(range(3), repeat=len(cells)):
        if len(set(g)) < 3:
            continue
        out["forms"] += 1
        # best[p][k]: bitmask of the cells at which player p with ranking k has no better deviation
        best = [[0] * 6 for _ in range(n)]
        for p in range(n):
            for k in range(6):
                m = 0
                for i in range(len(cells)):
                    if all(RANK[k][g[j]] >= RANK[k][g[i]] for j in dev[p][i]):
                        m |= 1 << i
                best[p][k] = m
        forcing = [all(any(all(g[idx[c]] == x for c in cells if c[p] == t) for t in range(shape[p])) for x in range(3)) for p in range(n)]
        # dominant strategies
        dom = all(any(all(best[p][k] >> idx[c] & 1 for c in cells if c[p] == t) for t in range(shape[p]))
                  for p in range(n) for k in range(6))
        if dom:
            out["dominant"] += 1
            out["dominant_dictatorial"] += any(forcing)
        # equilibria
        O = {}
        for prof in product(range(6), repeat=n):
            m = (1 << len(cells)) - 1
            for p in range(n):
                m &= best[p][prof[p]]
            O[prof] = frozenset(g[i] for i in range(len(cells)) if m >> i & 1)
        if all(O.values()):
            out["solvable"] += 1
            for prof in O:                      # the swap rule for sets
                for p in range(n):
                    k = prof[p]
                    nxt = prof[:p] + ((k + 1) % 6,) + prof[p + 1:]
                    if not (O[prof] - O[nxt] <= {LOW[k]} and O[nxt] - O[prof] <= {HIGH[k]}):
                        out["swap_rule_ok"] = False
            if all(len(v) == 1 for v in O.values()):
                out["unique"] += 1
                tops = [p for p in range(n) if all(O[prof] == {HEX[prof[p]][0]} for prof in O)]
                out["unique_top"] += bool(tops)
                out["unique_forcing"] += any(forcing[p] for p in tops)
            elif out["example"] is None and not any(forcing):
                out["example"] = g
        # windings by option sets
        for p in range(n):
            for i, c in enumerate(cells):
                opt = {g[j] for j in dev[p][i]}
                w = winding([min(opt, key=lambda x: RANK[k][x]) for k in range(6)])
                if w != (len(opt) == 3):
                    out["winding_ok"] = False
    return out


for shape in [(2, 2), (2, 3), (3, 2), (3, 3), (2, 2, 2)]:
    r = analyse(shape)
    print(f"{'x'.join(map(str, shape))}: {r['forms']} forms with three outcomes; dominant strategies throughout: {r['dominant']}, "
          f"of these with a player who forces every outcome: {r['dominant_dictatorial']}")
    print(f"   an equilibrium at every profile: {r['solvable']}; of these with one outcome at every profile: {r['unique']}, "
          f"the outcome one player's top: {r['unique_top']}, that player forcing every outcome: {r['unique_forcing']}")
    print(f"   swap rule for the sets of outcomes holds: {r['swap_rule_ok']}; winding is 1 exactly at full option sets: {r['winding_ok']}")
    if r["example"]:
        print(f"   a form with equilibria everywhere, differing outcomes and no forcing player: {r['example']}")

# 5. strike, then choose
def F(k1, k2):
    """Player 1 strikes an outcome, player 2 chooses among the other two; both look ahead."""
    res = [min((x for x in range(3) if x != s), key=lambda x: RANK[k2][x]) for s in range(3)]
    return min(res, key=lambda x: RANK[k1][x])

veto = all(F(k1, k2) == min((x for x in range(3) if x != HEX[k2][2]), key=lambda x: RANK[k1][x]) for k1 in range(6) for k2 in range(6))
w1 = {winding([F(k, k2) for k in range(6)]) for k2 in range(6)}
w2 = {winding([F(k1, k) for k in range(6)]) for k1 in range(6)}
wd = winding([F(k, k) for k in range(6)])
sq = sum(winding([F(a, b), F((a + 1) % 6, b), F((a + 1) % 6, (b + 1) % 6), F(a, (b + 1) % 6)]) != 0 for a in range(6) for b in range(6))
bad = sum(F(a, (b + 1) % 6) != F(a, b) and (F(a, b), F(a, (b + 1) % 6)) != (LOW[b], HIGH[b]) for a in range(6) for b in range(6))
print(f"strike, then choose: the outcome is the first player's best among all but the second's last: {veto}; "
      f"windings of the first {w1}, of the second {w2}, of both together {wd}; squares with winding: {sq} of 36; "
      f"steps of the second player against the swap rule: {bad} of 36")

# 6. three players, the first of whom reaches everything and forces nothing
cells = list(product(range(3), range(2), range(2)))
g = {c: (c[0] + 1) % 3 if c[1] == c[2] == 1 else c[0] for c in cells}
def nash(c, prof):
    for p in range(3):
        for t in range(3 if p == 0 else 2):
            if RANK[prof[p]][g[c[:p] + (t,) + c[p + 1:]]] < RANK[prof[p]][g[c]]:
                return False
    return True
ok = all({g[c] for c in cells if nash(c, prof)} == {HEX[prof[0]][0]} for prof in product(range(6), repeat=3))
forces = any(len({g[c] for c in cells if c[0] == t}) == 1 for t in range(3))
reach = all(len({g[(t,) + c]for t in range(3)}) == 3 for c in product(range(2), repeat=2))
print(f"three players: every profile has equilibria and all give the first player's top: {ok}; "
      f"the first player reaches every outcome against everything: {reach}; forces some outcome: {forces}")
