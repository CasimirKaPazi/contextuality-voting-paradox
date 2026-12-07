"""The leader rule with remembered polls, with each assumption removed in turn.

Used in notes/alignment/leader-rule-without-its-assumptions.md.  The play of
leader_history.py: approval voters answer a poll (leader L, challenger R),
every voter recalls one earlier poll, the two highest scores give the next
poll.  A way of answering is a table S[L, R, x], the number of voters who
approve x at the poll (L, R); a way of remembering is a weight on the earlier
polls.  Voters have utilities drawn uniformly, 31 voters.

Variants (one assumption changed at a time, the rest as in the base):
  base        leader rule, all earlier polls with equal weight, the challenger
              is the candidate who came second
  latest      only the latest poll is answered
  last 10     only the last 10 polls are recalled, with equal weight
  fading      a poll k rounds back has weight 0.99^k
  half        half of the voters answer the latest poll, half recall
  sampled     each of the 31 voters draws her own poll (finite electorate)
  indep       the challenger is drawn from the other past leaders, in
              proportion to how often they led, and not the one who came second
  w=0.05, w=0.25
              a candidate other than the leader is approved if better than a
              mixture of leader and challenger with weight w on the challenger
  worse       a voter approves every candidate she prefers to the front-runner
              she likes less, and the front-runner she likes more

For each: over the second half of the rounds, how many plays are near the
maximal lottery (largest difference below 0.03), locked on one candidate
(frequency above 0.99), or neither; the frequency of leaders outside the top
cycle (Smith set), of a Condorcet loser, of the Condorcet winner where there
is one; and the utility lost per voter against the candidate with the largest
total utility, utilities being between 0 and 1: its mean, the mean for the
maximal lottery, the largest excess over the maximal lottery in one profile,
and the largest loss.  A play counts as locked only if it is not near the
maximal lottery, so a play that stays on the Condorcet winner counts as near.

Part 2: under "latest", the leader is followed by itself or by the candidate
that beats it by most (checked on every round of part 1), and an example,
found by search, of a profile with a Condorcet winner that the play never
elects from some starting polls.

Part 3: whether the plays that are not near the maximal lottery after 4000
rounds are only slow.  Part 4: for some variants a search for electorates on
which the play loses most utility in excess of the maximal lottery.

Part 5: a candidate that every voter ranks below another never has the higher
score, under any of the ways of answering.

Needs numpy and scipy.  Run: python3 leader_ablation.py [profiles per cell,
default 100] [steps of the search, default 300]; about seven minutes.
"""
import sys
import itertools
import numpy as np
from leader_history import margins, maximal_lottery

N_VOTERS = 31
ROUNDS = 4000


def tables(U):
    """The answering tables for utilities U (voters x candidates)."""
    n, m = U.shape
    out = {}
    for name, w in (('rule', 0.0), ('w=0.05', 0.05), ('w=0.25', 0.25)):
        S = np.zeros((m, m, m))
        for L in range(m):
            for R in range(m):
                if L == R:
                    continue
                thr = (1 - w) * U[:, L] + w * U[:, R]
                for x in range(m):
                    S[L, R, x] = ((U[:, L] > U[:, R]).sum() if x == L else (U[:, x] > thr).sum())
        out[name] = S
    S = np.zeros((m, m, m))
    for L in range(m):
        for R in range(m):
            if L == R:
                continue
            low = np.minimum(U[:, L], U[:, R])
            for x in range(m):
                S[L, R, x] = (U[:, x] > low).sum()
    out['worse'] = S
    return out


def start(m):
    c = np.ones((m, m))
    np.fill_diagonal(c, 0)
    return c


def play(S, memory='all', challenger='second', rng=None, trace=None, rounds=None):
    """Leaders' frequencies over the second half of the rounds."""
    ROUNDS = rounds or globals()['ROUNDS']
    m = len(S)
    cnt = start(m)
    window = []
    last = (0, 1)
    wins = np.zeros(m)
    for t in range(ROUNDS):
        if memory == 'latest':
            score = S[last[0], last[1]].copy()
        elif memory == 'sampled':
            p = (cnt / cnt.sum()).ravel()
            draw = rng.multinomial(N_VOTERS, p).reshape(m, m)
            score = np.tensordot(draw / N_VOTERS, S, axes=([0, 1], [0, 1]))
        elif challenger == 'indep':
            q = cnt.sum(axis=1)
            q = q / q.sum()
            p = np.outer(q, q)
            np.fill_diagonal(p, 0)
            p = p / p.sum(axis=1, keepdims=True) * q[:, None]
            score = np.tensordot(p, S, axes=([0, 1], [0, 1]))
        else:
            score = np.tensordot(cnt / cnt.sum(), S, axes=([0, 1], [0, 1]))
            if memory == 'half':
                score = 0.5 * score + 0.5 * S[last[0], last[1]]
        order = np.argsort(-score, kind='stable')
        L, R = order[0], order[1]
        if trace is not None:
            trace.append((last, (L, R)))
        if memory == 'fading':
            cnt *= 0.99
        cnt[L, R] += 1
        if memory == 'last10':
            window.append((L, R))
            if t == 0:
                cnt = np.zeros((m, m))
                cnt[L, R] = 1
            if len(window) > 10:
                a, b = window.pop(0)
                cnt[a, b] -= 1
        last = (L, R)
        if t >= ROUNDS // 2:
            wins[L] += 1
    return wins / wins.sum()


VARIANTS = (
    ('base', 'rule', {}),
    ('latest', 'rule', {'memory': 'latest'}),
    ('last 10', 'rule', {'memory': 'last10'}),
    ('fading', 'rule', {'memory': 'fading'}),
    ('half', 'rule', {'memory': 'half'}),
    ('sampled', 'rule', {'memory': 'sampled'}),
    ('indep', 'rule', {'challenger': 'indep'}),
    ('w=0.05', 'w=0.05', {}),
    ('w=0.25', 'w=0.25', {}),
    ('worse', 'worse', {}),
)


def smith(M):
    m = len(M)
    wins = [(M[x] > 0).sum() for x in range(m)]
    S = {int(np.argmax(wins))}
    grew = True
    while grew:
        grew = False
        for y in range(m):
            if y not in S and any(M[y, x] >= 0 for x in S):
                S.add(y)
                grew = True
    return S


def draw_profile(rng, m, want_cw):
    while True:
        U = rng.random((N_VOTERS, m))
        prof = [(tuple(np.argsort(-U[v])), 1) for v in range(N_VOTERS)]
        M = margins(prof, m)
        cw = [x for x in range(m) if all(M[x, y] > 0 for y in range(m) if y != x)]
        if bool(cw) == want_cw:
            return U, M, (cw[0] if cw else None)


def part1(per_cell):
    print('1. each assumption removed in turn; %d profiles per cell, %d rounds' % (per_cell, ROUNDS))
    beater_ok = True
    for m in (3, 4, 5):
        for want_cw in (False, True):
            rng = np.random.default_rng(100 * m + want_cw)
            cases = [draw_profile(rng, m, want_cw) for _ in range(per_cell)]
            print('   %d candidates, %s Condorcet winner' % (m, 'with a' if want_cw else 'without a'))
            print('   %-8s near lock other | outside-top loser  CW  | loss   of ML  excess  largest' % '')
            for name, table, kw in VARIANTS:
                near = lock = 0
                outside = loser = cwf = 0.0
                wel, dif = [], []
                for U, M, cw in cases:
                    S = tables(U)[table]
                    trace = [] if name == 'latest' else None
                    f = play(S, rng=rng, trace=trace, **kw)
                    if trace is not None:
                        for (L0, R0), (L1, R1) in trace[1:]:
                            best = max((x for x in range(m) if x != L0), key=lambda x: M[x, L0])
                            beater_ok &= (L1 == L0 or M[L1, L0] == M[best, L0])
                    p = maximal_lottery(M)
                    tot = U.sum(axis=0)
                    W = (tot.max() - tot) / N_VOTERS
                    isnear = np.abs(f - p).max() < 0.03
                    near += isnear
                    lock += (f.max() > 0.99) and not isnear
                    top = smith(M)
                    outside += sum(f[x] for x in range(m) if x not in top)
                    cl = [x for x in range(m) if all(M[x, y] < 0 for y in range(m) if y != x)]
                    loser += f[cl[0]] if cl else 0
                    cwf += f[cw] if cw is not None else 0
                    wel.append(f @ W)
                    dif.append(p @ W)
                k = len(cases)
                print('   %-8s %4d %4d %5d | %10.3f %6.3f %5.3f | %6.2f %6.2f %7.2f %6.2f'
                      % (name, near, lock, k - near - lock, outside / k, loser / k, cwf / k,
                         np.mean(wel), np.mean(dif), max(np.array(wel) - np.array(dif)), max(wel)))
    print('   under "latest", every new leader is the old one or beats it by most:', beater_ok)


def part2():
    """A profile with a Condorcet winner that the latest-poll play never elects."""
    print('2. latest poll only: 4 voters ASBC, 1 ABSC, 1 ABCS, 5 BSCA, 3 CSAB, 1 CASB')
    prof = [((0, 3, 1, 2), 4), ((0, 1, 3, 2), 1), ((0, 1, 2, 3), 1), ((1, 3, 2, 0), 5), ((2, 3, 0, 1), 3), ((2, 0, 3, 1), 1)]
    M = margins(prof, 4)
    n = 15
    N = (n + M) / 2
    print('   S beats A, B, C by', M[3, :3].astype(int), '; A over B, B over C, C over A by',
          int(M[0, 1]), int(M[1, 2]), int(M[2, 0]))
    strict = True
    for L0 in range(4):
        ends = set()
        for R0 in range(4):
            if R0 == L0:
                continue
            L, R = L0, R0
            seen = []
            while (L, R) not in seen:
                seen.append((L, R))
                score = np.array([N[x, L] if x != L else N[L, R] for x in range(4)])
                o = np.argsort(-score, kind='stable')
                strict &= (L0 == 3) or (score[o[0]] > score[o[1]] > score[o[2]])
                L, R = int(o[0]), int(o[1])
            cyc = seen[seen.index((L, R)):]
            ends.add(''.join('ABCS'[a] for a, b in cyc))
        print('   first leader %s: the polls end in the leaders %s' % ('ABCS'[L0], sorted(ends)))
    print('   from a first leader other than S, the two highest scores are never tied\n   with each other or with the third:', strict)


def part3():
    """Is a play that is not near the lottery after 4000 rounds only slow?"""
    print('3. median and largest distance from the maximal lottery, 30 profiles without a')
    print('   Condorcet winner, 4 candidates, after 4000 and 64000 rounds')
    rng = np.random.default_rng(77)
    cases = [draw_profile(rng, 4, False) for _ in range(30)]
    for name, table, kw in VARIANTS[:6]:
        row = []
        for rounds in (4000, 64000):
            d = [np.abs(play(tables(U)[table], rng=rng, rounds=rounds, **kw) - maximal_lottery(M)).max()
                 for U, M, cw in cases]
            row.append('%.3f / %.3f' % (np.median(d), max(d)))
        print('   %-8s %s    %s' % (name, row[0], row[1]))


def part4(steps):
    """Search for electorates on which a variant loses most against the maximal lottery."""
    print('4. search for electorates with the largest loss in excess of the maximal lottery;')
    print('   one voter redrawn at a time, %d steps, 1500 rounds; utility lost per voter' % steps)
    print('   %-8s cand.  loss / of the lottery   leaders   (Condorcet winner, loser)' % '')
    for m in (3, 4):
        for name, table, kw in (VARIANTS[0], VARIANTS[1], VARIANTS[6], VARIANTS[8], VARIANTS[9]):
            rng = np.random.default_rng(1000 + m)

            def value(U):
                prof = [(tuple(np.argsort(-U[v])), 1) for v in range(N_VOTERS)]
                M = margins(prof, m)
                p = maximal_lottery(M)
                f = play(tables(U)[table], rng=rng, rounds=1500, **kw)
                tot = U.sum(axis=0)
                W = (tot.max() - tot) / N_VOTERS
                return f @ W - p @ W, f @ W, p @ W, f, M
            U = rng.random((N_VOTERS, m))
            best = value(U)
            for _ in range(steps):
                V = U.copy()
                V[rng.integers(N_VOTERS)] = rng.random(m) ** rng.choice([0.3, 1, 3])
                new = value(V)
                if new[0] >= best[0]:
                    U, best = V, new
            M = best[4]
            cw = [x for x in range(m) if all(M[x, y] > 0 for y in range(m) if y != x)]
            cl = [x for x in range(m) if all(M[x, y] < 0 for y in range(m) if y != x)]
            print('   %-8s %d      %.3f / %.3f           %s  (%s, %s)'
                  % (name, m, best[1], best[2], np.round(best[3], 2), cw[0] if cw else '-', cl[0] if cl else '-'))


def part5():
    """A candidate that everyone ranks below another never has the higher score."""
    rng = np.random.default_rng(9)
    pairs = 0
    ok = True
    for _ in range(3000):
        m = int(rng.integers(3, 6))
        U = rng.random((3, m))
        dom = [(x, y) for x in range(m) for y in range(m) if x != y and (U[:, y] > U[:, x]).all()]
        if not dom:
            continue
        for S in tables(U).values():
            for L in range(m):
                for R in range(m):
                    if L != R:
                        for x, y in dom:
                            ok &= S[L, R, x] <= S[L, R, y]
        pairs += len(dom)
    print('5. %d pairs with one candidate below the other for every voter (3 voters):' % pairs)
    print('   its score is never the higher one, at any poll, under any way of answering:', ok)


if __name__ == '__main__':
    per_cell = int(sys.argv[1]) if len(sys.argv) > 1 else 100
    part1(per_cell)
    part2()
    part3()
    part4(int(sys.argv[2]) if len(sys.argv) > 2 else 300)
    part5()
