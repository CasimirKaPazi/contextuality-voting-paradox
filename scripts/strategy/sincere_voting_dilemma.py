"""Is sincere against strategic voting a prisoner's dilemma?

Checks for *Cooperation and Regard* (notes/alignment/cooperation-and-regard.md, Section 3.3).

Three candidates, n voters. The voters with the same sincere ranking form a bloc and report
one ranking together, so a profile is given by the sizes of the six blocs. Every voter has
utility 1 for its first choice, u for its second and 0 for its third; tied winners are drawn
evenly. For a rule and a profile:

  sincere outcome    every bloc reports its ranking;
  strategic outcome  every bloc that can gain by another report, the others being sincere,
                     makes its best such report (the first in a fixed order among equals),
                     all at once.

This is one round of best replies and not an equilibrium. A profile is counted as
  one mover        exactly one bloc gains by deviating;
  accepted by all  the two outcomes differ and no bloc is better off under the strategic one,
                   so that an agreement of all to report sincerely, with strategic play as the
                   fallback, is accepted by everyone;
  dilemma          exactly two blocs deviate, for each of them deviating is better whatever
                   the other does, and both are worse off when both deviate;
  chicken          exactly two blocs deviate, both are worse off when both do, and each would
                   rather be sincere if the other deviates.
Welfare is the mean utility of the voters, which is the expected utility of a voter who does
not know its bloc; it is averaged over profiles, each counted once and each counted by the
number of ways it arises.

Asserted:
  1. With an odd number of voters no profile is a dilemma under any of the six rules, and for
     every rule but Copeland's most profiles in which the outcome changes have one mover.
  2. Under the Borda rule with u = 1/2 the sincere outcome has at least the welfare of the
     strategic one at every profile (the rule's scores are then the utilities).
  3. Averaged over profiles, sincere voting has the higher welfare under Borda, antiplurality
     and Black's rule for every u and n tried, with either way of counting.
  4. Under plurality and instant runoff with u = 2/3 and n = 9, strategic voting has the
     higher welfare.
  5. Under the three scoring rules every profile in which the agreement is accepted by all
     has its two highest sincere totals equal: acceptance occurs only at exact ties.

Usage: python3 sincere_voting_dilemma.py   (about one minute)
"""

import itertools
from fractions import Fraction as Fr
from math import factorial

C = 3
RANK = list(itertools.permutations(range(C)))      # the six rankings, best first


def profiles(n, k=6):
    if k == 1:
        yield (n,)
        return
    for x in range(n + 1):
        for rest in profiles(n - x, k - 1):
            yield (x,) + rest


def scoring(w):
    def rule(rep):
        s = [0] * C
        for r, n in rep.items():
            for pos, c in enumerate(RANK[r]):
                s[c] += w[pos] * n
        m = max(s)
        return tuple(c for c in range(C) if s[c] == m)
    return rule


def pairwise(rep):
    M = [[0] * C for _ in range(C)]
    for r, n in rep.items():
        R = RANK[r]
        for i in range(C):
            for j in range(i + 1, C):
                M[R[i]][R[j]] += n
    return M


def copeland(rep):
    M = pairwise(rep)
    s = [sum(2 if M[a][b] > M[b][a] else (1 if M[a][b] == M[b][a] else 0)
             for b in range(C) if b != a) for a in range(C)]
    m = max(s)
    return tuple(c for c in range(C) if s[c] == m)


def black(rep):
    M = pairwise(rep)
    for a in range(C):
        if all(M[a][b] > M[b][a] for b in range(C) if b != a):
            return (a,)
    return scoring((2, 1, 0))(rep)


def instant_runoff(rep):
    alive = set(range(C))
    while True:
        s = {c: 0 for c in alive}
        for r, n in rep.items():
            for c in RANK[r]:
                if c in alive:
                    s[c] += n
                    break
        m = max(s.values())
        if 2 * m > sum(s.values()) or len(alive) == 1:
            return tuple(c for c in alive if s[c] == m)
        low = [c for c in alive if s[c] == min(s.values())]
        if len(low) == len(alive):
            return tuple(sorted(alive))
        alive -= set(low)


RULES = {'plurality': scoring((1, 0, 0)), 'Borda': scoring((2, 1, 0)),
         'antiplurality': scoring((1, 1, 0)), 'instant runoff': instant_runoff,
         'Copeland': copeland, 'Black': black}


def util(t, winners, u):
    val = [Fr(0)] * C
    val[RANK[t][0]], val[RANK[t][1]] = Fr(1), u
    return sum(val[c] for c in winners) / len(winners)


def outcome(rule, prof, act):
    rep = {}
    for t, n in enumerate(prof):
        if n:
            rep[act[t]] = rep.get(act[t], 0) + n
    return rule(rep)


def best_deviation(rule, prof, act, t, u):
    best, value = None, util(t, outcome(rule, prof, act), u)
    for r in range(6):
        if r != act[t]:
            a = list(act)
            a[t] = r
            v = util(t, outcome(rule, prof, a), u)
            if v > value:
                best, value = r, v
    return best


def analyse(rule, prof, u):
    blocs = [t for t in range(6) if prof[t]]
    sincere = list(range(6))
    S = outcome(rule, prof, sincere)
    dev = {t: best_deviation(rule, prof, sincere, t, u) for t in blocs}
    movers = [t for t in blocs if dev[t] is not None]
    act = list(sincere)
    for t in movers:
        act[t] = dev[t]
    D = outcome(rule, prof, act)
    welfare = lambda w: sum(prof[t] * util(t, w, u) for t in blocs) / sum(prof)
    kind = None
    if len(movers) == 2:
        t1, t2 = movers

        def o(x, y):
            a = list(sincere)
            if x:
                a[t1] = dev[t1]
            if y:
                a[t2] = dev[t2]
            w = outcome(rule, prof, a)
            return util(t1, w, u), util(t2, w, u)
        g = {(x, y): o(x, y) for x in (0, 1) for y in (0, 1)}
        worse = g[1, 1][0] < g[0, 0][0] and g[1, 1][1] < g[0, 0][1]
        dominant = (g[1, 0][0] > g[0, 0][0] and g[1, 1][0] > g[0, 1][0]
                    and g[0, 1][1] > g[0, 0][1] and g[1, 1][1] > g[1, 0][1])
        if worse and dominant:
            kind = 'dilemma'
        elif worse and g[1, 1][0] < g[0, 1][0] and g[1, 1][1] < g[1, 0][1]:
            kind = 'chicken'
    return dict(changed=D != S, movers=len(movers), kind=kind, WS=welfare(S), WD=welfare(D),
                accepted=D != S and all(util(t, D, u) <= util(t, S, u) for t in blocs))


WEIGHTS = {'plurality': (1, 0, 0), 'Borda': (2, 1, 0), 'antiplurality': (1, 1, 0)}


def margin(w, prof):
    """The difference between the two highest sincere totals."""
    s = [0] * C
    for t, n in enumerate(prof):
        for pos, c in enumerate(RANK[t]):
            s[c] += w[pos] * n
    s.sort(reverse=True)
    return s[0] - s[1]


def ways(prof):
    w = factorial(sum(prof))
    for x in prof:
        w //= factorial(x)
    return w


def main():
    print("counts of profiles; welfare as mean over profiles counted once / counted by ways")
    table = {}
    for u in (Fr(1, 3), Fr(1, 2), Fr(2, 3)):
        for n in (9, 10, 11):
            P = list(profiles(n))
            for name, rule in RULES.items():
                c = dict(changed=0, one=0, accepted=0, dilemma=0, chicken=0)
                WS = WD = WSw = WDw = 0
                tot = 0
                for p in P:
                    r = analyse(rule, p, u)
                    w = ways(p)
                    tot += w
                    c['changed'] += r['changed']
                    c['one'] += r['changed'] and r['movers'] == 1
                    c['accepted'] += r['accepted']
                    c['dilemma'] += r['kind'] == 'dilemma'
                    c['chicken'] += r['kind'] == 'chicken'
                    WS += r['WS']
                    WD += r['WD']
                    WSw += w * r['WS']
                    WDw += w * r['WD']
                    if name == 'Borda' and u == Fr(1, 2):
                        assert r['WS'] >= r['WD']
                    if name in WEIGHTS and r['accepted']:
                        assert margin(WEIGHTS[name], p) == 0
                table[u, n, name] = (c, WS / len(P), WD / len(P), WSw / tot, WDw / tot)
                print(f"u={str(u):3s} n={n:2d} {name:15s} of {len(P)}: outcome changes "
                      f"{c['changed']:4d}, one mover {c['one']:4d}, accepted by all "
                      f"{c['accepted']:3d}, dilemma {c['dilemma']:2d}, chicken {c['chicken']:3d}; "
                      f"welfare sincere {float(WS / len(P)):.4f} / {float(WSw / tot):.4f}, "
                      f"strategic {float(WD / len(P)):.4f} / {float(WDw / tot):.4f}")
    for (u, n, name), (c, ws, wd, wsw, wdw) in table.items():
        if n % 2 == 1:
            assert c['dilemma'] == 0
        if c['changed']:
            assert 2 * c['one'] > c['changed'] or name == 'Copeland'
        if name in ('Borda', 'antiplurality', 'Black'):
            assert ws > wd and wsw > wdw
    for name in ('plurality', 'instant runoff'):
        c, ws, wd, wsw, wdw = table[Fr(2, 3), 9, name]
        assert wd > ws and wdw > wsw
    print("all checks passed")


if __name__ == "__main__":
    main()
