"""What coalitions can veto under a voting method, and the candidates nobody can block.

Used in notes/alignment/power-and-rest.md.  After Moulin (1981) and Moulin and
Peleg (1982).  A veto function v gives, for a coalition of t voters, the
number v(t) of candidates it can exclude whatever the others do.  A candidate
a is blocked at a profile if some set B of candidates and the coalition T of
all voters who rank every member of B above a satisfy v(|T|) >= m - |B|: T
can exclude everything outside B.  The core is the set of candidates that are
not blocked.  A candidate a can be followed by any member of such a B; the
candidates in which every sequence of such moves can end up for good are the
terminal classes of this relation, here called the ultimate set.

1. Veto functions by exhaustive search, for scoring rules (plurality, Borda,
   antiplurality, where a ballot names one candidate to reject), with the
   winners being all candidates of highest score: a coalition excludes a set
   if it has ballots after which no member of the set is among the winners
   whatever the others cast.  Beside them the majority function (everything
   for more than half, nothing otherwise), which is that of every method
   that elects a candidate ranked first by more than half and lets the others
   concentrate on one candidate, and the proportional function
   ceil(m t / n) - 1.
2. On random profiles (impartial culture), for the majority function, the
   functions found for Borda and antiplurality, and the proportional one: how often the core is empty, its mean
   size, the mean size of the ultimate set and how often it is all
   candidates, how often every sequence of moves ends in the core, how often
   a Condorcet winner is in the core, how often the core meets the support of
   the maximal lottery, and the mean rank (0 best) that voters give to a
   candidate of the core, against that of the Condorcet winner or the
   candidates of the top cycle.

Needs numpy and scipy.  Run: python3 veto_cores.py [profiles per cell,
default 1000]; about a quarter of an hour.
"""
import itertools
import math
import sys
import numpy as np
from scipy.optimize import linprog


# ---------------------------------------------------------------- veto functions
def score_sets(m, w, t):
    vecs = set()
    for p in itertools.permutations(range(m)):
        v = [0] * m
        for r, c in enumerate(p):
            v[c] = w[r]
        vecs.add(tuple(v))
    cur = {tuple([0] * m)}
    for _ in range(t):
        cur = {tuple(a + b for a, b in zip(x, y)) for x in cur for y in vecs}
    return cur


def veto_scoring(n, m, w):
    out = []
    for t in range(1, n + 1):
        ST = np.array(sorted(score_sets(m, w, t)))
        SO = np.array(sorted(score_sets(m, w, n - t)))
        best = 0
        for k in range(1, m):
            ok = False
            for s in ST:
                tot = SO + s
                if not (tot[:, :k] == tot.max(1, keepdims=True)).any():
                    ok = True
                    break
            if not ok:
                break
            best = k
        out.append(best)
    return out


def veto_proportional(n, m):
    return [math.ceil(m * t / n) - 1 for t in range(1, n + 1)]


def veto_majority(n, m):
    return [m - 1 if 2 * t > n else 0 for t in range(1, n + 1)]


def weights(name, m):
    return {'plurality': (1,) + (0,) * (m - 1), 'Borda': tuple(range(m - 1, -1, -1)),
            'antiplurality': (1,) * (m - 1) + (0,)}[name]


# ---------------------------------------------------------------- cores
def successors(profile, m, v):
    """succ[a] = candidates that can follow a."""
    n = len(profile)
    pos = [{c: r for r, c in enumerate(p)} for p in profile]
    succ = [set() for _ in range(m)]
    for a in range(m):
        others = [c for c in range(m) if c != a]
        for k in range(1, m):
            for B in itertools.combinations(others, k):
                t = sum(all(q[b] < q[a] for b in B) for q in pos)
                if t and v[t - 1] >= m - k:
                    succ[a].update(B)
    return succ


def ultimate(succ):
    m = len(succ)
    reach = [set([a]) for a in range(m)]
    changed = True
    while changed:
        changed = False
        for a in range(m):
            new = set(reach[a])
            for b in list(reach[a]):
                new |= succ[b]
            if new != reach[a]:
                reach[a] = new
                changed = True
    # a is in a terminal class if everything it reaches reaches it back
    return {a for a in range(m) if all(a in reach[b] for b in reach[a])}


def margins(profile, m):
    M = np.zeros((m, m))
    for p in profile:
        for i in range(m):
            for j in range(i + 1, m):
                M[p[i], p[j]] += 1
                M[p[j], p[i]] -= 1
    return M


def maximal_lottery(M):
    m = len(M)
    c = np.zeros(m + 1)
    c[-1] = -1
    r = linprog(c, A_ub=np.hstack([-M.T, np.ones((m, 1))]), b_ub=np.zeros(m),
                A_eq=[[1] * m + [0]], b_eq=[1], bounds=[(0, None)] * m + [(None, None)])
    return r.x[:m]


def top_cycle(M):
    m = len(M)
    succ = [{y for y in range(m) if M[y, x] >= 0 and y != x} for x in range(m)]
    return ultimate(succ)


def part1(cells):
    print('1. number of candidates a coalition of 1, 2, ..., n voters can exclude')
    table = {}
    for n, m in cells:
        print('   n=%d, m=%d' % (n, m))
        print('      %-14s %s' % ('proportional', veto_proportional(n, m)))
        print('      %-14s %s' % ('majority', veto_majority(n, m)))
        for name in ('plurality', 'Borda', 'antiplurality'):
            v = veto_scoring(n, m, weights(name, m))
            table[(n, m, name)] = v
            mark = '' if all(a <= b for a, b in zip(v, veto_proportional(n, m))) else '   above proportional'
            print('      %-14s %s%s' % (name, v, mark))
    return table


def part2(cells, table, K):
    print('2. cores on %d random profiles per cell' % K)
    print('   %-22s empty  size  ultimate  all  ends in core | CW in core  meets ML | rank core / top cycle' % '')
    rng = np.random.default_rng(4)
    for n, m in cells:
        profiles = [[tuple(rng.permutation(m)) for _ in range(n)] for _ in range(K)]
        info = []
        for p in profiles:
            M = margins(p, m)
            cw = [x for x in range(m) if all(M[x, y] > 0 for y in range(m) if y != x)]
            rank = np.zeros(m)
            for q in p:
                for r, c in enumerate(q):
                    rank[c] += r / n
            info.append((M, cw, rank, top_cycle(M), None))
        for name, v in (('majority', veto_majority(n, m)), ('Borda', table[(n, m, 'Borda')]),
                        ('antiplurality', table[(n, m, 'antiplurality')]),
                        ('proportional', veto_proportional(n, m))):
            empty = allc = ends = cwin = cwn = meets = meetn = 0
            size, usize, rcore, rtop = [], [], [], []
            for p, (M, cw, rank, top, _) in zip(profiles, info):
                succ = successors(p, m, v)
                core = {a for a in range(m) if not succ[a]}
                U = ultimate(succ)
                empty += not core
                size.append(len(core))
                usize.append(len(U))
                allc += len(U) == m
                ends += bool(core) and U == core
                if cw:
                    cwn += 1
                    cwin += cw[0] in core
                if core:
                    if n % 2:
                        meetn += 1
                        meets += any(maximal_lottery(M)[a] > 1e-7 for a in core)
                    rcore.append(np.mean([rank[a] for a in core]))
                    rtop.append(np.mean([rank[a] for a in top]))
            print('   n=%-2d m=%d %-13s %5.3f %5.2f %8.2f %5.3f %10.3f   | %9.3f %9s  | %.2f / %.2f'
                  % (n, m, name, empty / K, np.mean(size), np.mean(usize), allc / K, ends / K,
                     cwin / max(cwn, 1), ('%.3f' % (meets / meetn)) if meetn else '-',
                     np.mean(rcore) if rcore else float('nan'), np.mean(rtop) if rtop else float('nan')))


if __name__ == '__main__':
    K = int(sys.argv[1]) if len(sys.argv) > 1 else 1000
    cells = ((5, 3), (7, 3), (8, 3), (11, 3), (5, 4), (7, 4), (9, 4), (7, 5), (9, 5))
    table = part1(cells)
    part2(cells, table, K)
