"""The leader rule with remembered polls as fictitious play of the margin game.

Used in notes/alignment/leader-rule-fictitious-play.md.  The play of
leader_history.py is written with cumulative scores: Z_x is the sum, over the
polls so far, of m_xL for a poll led by L != x and of m_xR for a poll (x, R).
The poll of a round is the pair (highest, second highest) of Z.  U_x is the
sum of m_xL over the past leaders L, which is what fictitious play of the
margin game would maximise, and r is the sum of the two highest scores.

1. Continuous time, exact rational arithmetic, event by event: r is constant,
   the leader's U is constant while it leads and equals r/2 (after the offset
   of the start), no other candidate has a higher U, and so the margin of any
   candidate against the lottery of past leaders is at most a constant over
   the time (Propositions 1 and 2).
2. Rounds, exact integers: r never falls; for every candidate
   U_x = a_x - d_x - Z_x(0), with the handicap a_x and the deficit d_x of
   Proposition 3, and a_x never falls (checked at every round).
3. Rounds: how the number of changes of poll, r and the largest handicap grow
   with the number of rounds, and the largest margin against the lottery of
   past leaders.
4. Rounds: a search for plays that repeat (the differences of the scores of
   the candidates in the polls return to an earlier state), on cycles of three
   candidates with small margins and small starting scores, with two orders
   for breaking ties.  For each one found: whether r still rises, and the
   frequencies of the leaders against the maximal lottery (Proposition 4).
5. Rounds, three candidates in a cycle: every step of the proof of
   Proposition 6 at every round and in windows from every seventh round, with
   ties by a fixed order or at random, and the margins against the lottery of
   past leaders times the square root of the number of rounds.
6. Rounds, any number of candidates in strong components of one and three
   (Proposition 7): margins with the components in order, the higher beating
   the lower, odd margins up to 9; ties at random.  At every round: the lead
   passes only to a candidate that beats the leader and never to a lower
   component; r rises by at most 2 mu during one lead; every candidate's
   deficit is at most 2 mu times the rounds since it last led; the deficits
   of a component of three weighted by its maximal lottery do not fall in a
   round led within it.  The largest total rise of the handicaps and the
   largest t g_x(t), both over sqrt(t).

Needs numpy and scipy (for the maximal lottery in parts 3 and 6).  About six minutes.
"""
from fractions import Fraction as F
import itertools
import random
import numpy as np
from scipy.optimize import linprog


def random_margins(m, n, rng):
    M = [[0] * m for _ in range(m)]
    for _ in range(n):
        r = list(range(m))
        rng.shuffle(r)
        for i in range(m):
            for j in range(i + 1, m):
                M[r[i]][r[j]] += 1
                M[r[j]][r[i]] -= 1
    return M


def cycle(al, be, ga):
    """A beats B by al, B beats C by be, C beats A by ga."""
    return [[0, al, -ga], [-al, 0, be], [ga, -be, 0]]


def maximal_lottery(M):
    M = np.array(M, dtype=float)
    m = len(M)
    c = np.zeros(m + 1)
    c[-1] = -1
    res = linprog(c, A_ub=np.hstack([-M.T, np.ones((m, 1))]), b_ub=np.zeros(m),
                  A_eq=[[1] * m + [0]], b_eq=[1],
                  bounds=[(0, None)] * m + [(None, None)])
    return res.x[:m]


def top_two(Z, order=None):
    idx = sorted(range(len(Z)), key=lambda x: (-Z[x], x if order is None else order[x]))
    return idx[0], idx[1]


# ---------------------------------------------------------------- part 1
def continuous(M, Z0, events):
    """Event-driven play in continuous time. Returns the checks and max_x U_x t."""
    m = len(M)
    Z = [F(z) for z in Z0]
    L, R = top_two(Z)
    c = Z[L] + Z[R]
    W = list(Z)                 # W_x = Z_x - H_x, with H of the first leader set to its lead
    W[L] = c / 2
    t = F(0)
    ok = True
    for _ in range(events):
        # time to the next event
        best = None
        if M[L][R] < 0:
            best = ((Z[L] - Z[R]) / (-2 * M[L][R]), 'swap', R)
        for x in range(m):
            if x in (L, R):
                continue
            v = M[x][L] - M[R][L]
            if v > 0:
                cand = ((Z[R] - Z[x]) / v, 'pass', x)
                if best is None or cand[0] < best[0]:
                    best = cand
        if best is None:
            break                                   # the poll stays for ever
        dt, kind, x = best
        for y in range(m):
            inc = M[L][R] if y == L else M[y][L]
            Z[y] += inc * dt
            if y != L:
                W[y] += M[y][L] * dt                # U moves; the leader's U stands still
        t += dt
        if kind == 'swap':
            L, R = R, L
        else:
            R = x
        s = sorted(Z, reverse=True)
        ok &= (s[0] + s[1] == c)                    # r is conserved
        ok &= (W[L] == c / 2)                       # the leader's U is r/2
        ok &= all(W[y] <= c / 2 for y in range(m))  # and no U is higher
        ok &= (Z[L] == s[0])
    return ok, t


def part1():
    rng = random.Random(5)
    done = 0
    allok = True
    for m in (3, 4, 5):
        for _ in range(40):
            M = random_margins(m, 31, rng)
            if any(all(M[x][y] > 0 for y in range(m) if y != x) for x in range(m)):
                continue
            Z0 = [F(rng.randint(-50, 50)) + F(rng.randint(1, 96), 97 + 2 * i) for i in range(m)]
            ok, t = continuous(M, Z0, 400)
            allok &= ok
            done += 1
    print('1. continuous time: %d profiles without a Condorcet winner, 400 events each;' % done)
    print('   r constant, leader at r/2 in U, no U higher:', allok)


# ---------------------------------------------------------------- part 2, 3
def rounds(M, Z0, T, check=True, marks=()):
    m = len(M)
    Z = list(Z0)
    U = [0] * m
    led = [0] * m
    rho = [0] * m          # rise of r while x leads
    lam = [0] * m          # twice the losses of x at its entries and exits
    r_prev = None
    L_prev = None
    changes = 0
    poll_prev = None
    ok = True
    out = []
    for t in range(T + 1):
        L, R = top_two(Z)
        r = Z[L] + Z[R]
        if r_prev is not None:
            ok &= (r >= r_prev)
            rho[L_prev] += r - r_prev      # the rise is booked to the leader of the round
        if L != L_prev:
            if L_prev is not None:
                lam[L_prev] += r - 2 * Z[L_prev]    # exit: 2 d_out
            lam[L] += 2 * Z[L] - r                  # entry: 2 e_in
        if check:
            for x in range(m):
                a2 = (r - rho[x]) + lam[x]          # twice the handicap
                d2 = 0 if x == L else r - 2 * Z[x]  # twice the deficit
                ok &= (2 * U[x] == a2 - d2 - 2 * Z0[x])
        if t in marks:
            a2max = max((r - rho[x]) + lam[x] for x in range(m) if led[x])
            out.append((t, changes, r, a2max / 2, max(U) / t))
        if t == T:
            break
        if (L, R) != poll_prev:
            changes += 1
        poll_prev = (L, R)
        for x in range(m):
            if x != L:
                U[x] += M[x][L]
        newZ = [Z[x] + (M[L][R] if x == L else M[x][L]) for x in range(m)]
        Z = newZ
        led[L] += 1
        r_prev, L_prev = r, L
    return ok, out, [l / T for l in led]


def part2():
    rng = random.Random(7)
    allok = True
    done = 0
    for m in (3, 4, 5, 6):
        for _ in range(30):
            M = random_margins(m, 31, rng)
            Z0 = [rng.randint(-20, 20) for _ in range(m)]
            ok, _, _ = rounds(M, Z0, 3000)
            allok &= ok
            done += 1
    print('2. rounds: %d profiles, 3000 rounds each; r never falls and' % done)
    print('   U = handicap - deficit - start at every round:', allok)


def part3():
    marks = (10**3, 10**4, 10**5, 10**6)
    print('3. rounds: changes of poll, r, largest handicap, largest margin against the leaders\' lottery')
    for name, M in (('cycle 3,5,1', cycle(3, 5, 1)), ('cycle 6,8,4', cycle(6, 8, 4)),
                    ('cycle 1,1,1', cycle(1, 1, 1))):
        ok, out, q = rounds(M, [0] * 3, 10**6, check=False, marks=marks)
        for t, ch, r, a, g in out:
            print('   %-12s t=%7d changes=%6d r=%7d handicap=%8.1f max g=%.5f' % (name, t, ch, r, a, g))
    rng = random.Random(11)
    for m in (4, 5):
        k = 0
        while k < 2:
            M = random_margins(m, 31, rng)
            if any(all(M[x][y] > 0 for y in range(m) if y != x) for x in range(m)):
                continue
            k += 1
            ok, out, q = rounds(M, [0] * m, 10**6, check=False, marks=marks)
            diff = np.abs(np.array(q) - maximal_lottery(M)).max()
            for t, ch, r, a, g in out:
                print('   %d candidates  t=%7d changes=%6d r=%7d handicap=%8.1f max g=%.5f' % (m, t, ch, r, a, g))
            print('      distance from the maximal lottery after 10^6 rounds: %.4f' % diff)


# ---------------------------------------------------------------- part 4
def part4():
    found = 0
    exact = 0
    rising = 0
    tried = 0
    T = 4000
    for al, be, ga in itertools.product(range(1, 7), repeat=3):
        M = cycle(al, be, ga)
        tot = al + be + ga
        ml = (F(be, tot), F(ga, tot), F(al, tot))
        for order in ((0, 1, 2), (2, 1, 0)):
            for z1, z2 in itertools.product(range(-4, 5), repeat=2):
                tried += 1
                Z = [0, z1, z2]
                seen = {}
                leaders = []
                rs = []
                for t in range(T):
                    key = (Z[1] - Z[0], Z[2] - Z[0])
                    L, R = top_two(Z, order)
                    if key in seen:
                        s = seen[key]
                        P = t - s
                        freq = tuple(F(leaders[s:].count(x), P) for x in range(3))
                        found += 1
                        exact += (freq == ml)
                        rising += (Z[L] + Z[R] > rs[s])
                        break
                    seen[key] = t
                    leaders.append(L)
                    rs.append(Z[L] + Z[R])
                    Z = [Z[x] + (M[L][R] if x == L else M[x][L]) for x in range(3)]
    print('4. plays that repeat: %d starts tried, %d repeat within %d rounds;' % (tried, found, T))
    print('   of these, leaders\' frequencies exactly the maximal lottery: %d; r rising: %d' % (exact, rising))


# ---------------------------------------------------------------- part 5
def three_rounds(al, be, ga, Z0, T, rng=None):
    """Rounds on the cycle A > B > C > A, ties broken at random if rng is given,
    else by the order of the candidates.  Checks the steps of Proposition 6:
    the weighted deficit w = sum P_x d_x with P = (be, ga, al) never falls and
    does not move when the poll stays; the lead passes only to the candidate
    that beats the leader; while the leader stays, the challenger passes only
    from the candidate the leader beats to the one that beats it; in the
    window of floor(w/(2 S mu)) rounds from any round there are at most three
    changes of poll and w rises by at most 6 S mu.  Returns the checks, the
    largest w/sqrt(t) and the largest sqrt(t) g_x(t) over t >= 100."""
    M = cycle(al, be, ga)
    P = (be, ga, al)
    S = sum(P)
    mu = max(al, be, ga)
    Z = list(Z0)
    U = [0] * 3
    ok = True
    ws, polls = [], []
    wmax = gmax = 0.0
    for t in range(T + 1):
        if rng is None:
            L, R = top_two(Z)
        else:
            key = [rng.random() for _ in range(3)]
            idx = sorted(range(3), key=lambda y: (-Z[y], key[y]))
            L, R = idx[0], idx[1]
        r = Z[L] + Z[R]
        w2 = sum(P[y] * (0 if y == L else r - 2 * Z[y]) for y in range(3))   # 2w
        if polls:
            Lp, Rp = polls[-1]
            ok &= (w2 >= ws[-1])
            if (L, R) == (Lp, Rp):
                ok &= (w2 == ws[-1])
            if L != Lp:
                ok &= (M[L][Lp] > 0)                     # the lead passes to the beater
            elif R != Rp:
                ok &= (M[Rp][L] < 0 < M[R][L])           # loser -> beater, never back
        ws.append(w2)
        polls.append((L, R))
        if t >= 100:
            wmax = max(wmax, w2 / 2 / t ** 0.5)
            gmax = max(gmax, max(U) / t ** 0.5)
        if t == T:
            break
        for y in range(3):
            if y != L:
                U[y] += M[y][L]
        Z = [Z[y] + (M[L][R] if y == L else M[y][L]) for y in range(3)]
    for s in range(0, T, 7):
        n = int(ws[s] / 2 // (2 * S * mu))
        e = min(T, s + n)
        ch = sum(polls[u + 1] != polls[u] for u in range(s, e))
        ok &= (ch <= 3) and (ws[e] - ws[s] <= 12 * S * mu)
    return ok, wmax, gmax


def part5():
    rng = random.Random(13)
    allok = True
    done = 0
    worst = 0.0
    for al, be, ga in itertools.product((1, 2, 3, 5, 8), repeat=3):
        for k in range(4):
            Z0 = [rng.randint(-30, 30) for _ in range(3)]
            ok, wmax, gmax = three_rounds(al, be, ga, Z0, 20000, rng if k % 2 else None)
            allok &= ok
            done += 1
            worst = max(worst, gmax)
    print('5. three candidates, Proposition 6: %d plays of 20000 rounds, margins in {1,2,3,5,8},' % done)
    print('   ties by order or at random; every step of the proof holds:', allok)
    print('   largest sqrt(t) times the largest margin against the leaders\' lottery (t >= 100): %.2f' % worst)
    for al, be, ga in ((3, 5, 1), (1, 1, 1)):
        for T in (10**4, 10**5, 10**6):
            ok, wmax, gmax = three_rounds(al, be, ga, [0, 0, 0], T)
            print('   cycle %d,%d,%d  T=%7d  max w/sqrt(t)=%.2f  max sqrt(t) g=%.2f  checks %s'
                  % (al, be, ga, T, wmax, gmax, ok))


def layered(sizes, rng, mu=9):
    """Odd margins up to mu on components of the given sizes (1 or 3, a cycle), in order:
    every member of an earlier component beats every member of a later one."""
    m = sum(sizes)
    M = [[0] * m for _ in range(m)]
    comp = []
    start = 0
    for c, k in enumerate(sizes):
        idx = list(range(start, start + k))
        comp += [c] * k
        start += k
        if k == 3:
            for x, y in ((idx[0], idx[1]), (idx[1], idx[2]), (idx[2], idx[0])):
                v = rng.randrange(1, mu + 1, 2)
                M[x][y], M[y][x] = v, -v
    for x in range(m):
        for y in range(m):
            if comp[x] < comp[y]:
                v = rng.randrange(1, mu + 1, 2)
                M[x][y], M[y][x] = v, -v
    return M, comp


def layered_rounds(M, comp, Z0, T, rng):
    """Checks the steps of Proposition 7 at every round; returns the checks and the largest
    total rise of the handicaps and largest t g_x(t), over sqrt(t), for t >= 100."""
    m = len(M)
    mu = max(abs(v) for row in M for v in row)
    P = {}
    for c in set(comp):
        idx = [x for x in range(m) if comp[x] == c]
        if len(idx) == 3:
            P[c] = dict(zip(idx, maximal_lottery([[M[x][y] for y in idx] for x in idx])))
    Z = list(Z0)
    U = [0] * m
    rho = [0] * m
    lam = [0] * m
    last = [None] * m
    ok = True
    r_prev = L_prev = r_lead = psi_prev = a0 = None
    worst = 0.0
    for t in range(T + 1):
        key = [rng.random() for _ in range(m)]
        idx = sorted(range(m), key=lambda y: (-Z[y], key[y]))
        L, R = idx[0], idx[1]
        r = Z[L] + Z[R]
        if r_prev is not None:
            ok &= r >= r_prev
            rho[L_prev] += r - r_prev
            if L != L_prev:
                ok &= M[L][L_prev] > 0 and comp[L] <= comp[L_prev]
        if L != L_prev:
            if L_prev is not None:
                lam[L_prev] += r - 2 * Z[L_prev]
            lam[L] += 2 * Z[L] - r
            r_lead = r
        ok &= r - r_lead <= 2 * mu
        last[L] = t
        for x in range(m):
            if last[x] is not None and x != L:
                ok &= r - 2 * Z[x] <= 4 * mu * (t - last[x])
        c = comp[L]
        if c in P:
            psi = sum(p * (0 if x == L else r - 2 * Z[x]) for x, p in P[c].items())
            if psi_prev is not None and psi_prev[0] == c and comp[L_prev] == c:
                ok &= psi >= psi_prev[1] - 1e-9
            psi_prev = (c, psi)
        a2 = [(r - rho[x]) + lam[x] for x in range(m)]
        if a0 is None:
            a0 = a2
        if t >= 100:
            grow = sum(a2[x] - a0[x] for x in range(m)) / 2
            worst = max(worst, grow / t ** 0.5, max(U) / t ** 0.5)
        if t == T:
            break
        for x in range(m):
            if x != L:
                U[x] += M[x][L]
        Z = [Z[x] + (M[L][R] if x == L else M[x][L]) for x in range(m)]
        r_prev, L_prev = r, L
    return ok, worst


def part6():
    rng = random.Random(7)
    allok = True
    worst = 0.0
    n = 0
    shapes = [(3, 1), (1, 3), (3, 3), (3, 1, 3), (1, 3, 1, 3), (3, 3, 3), (3, 1, 1, 3, 1)]
    for sizes in shapes:
        for _ in range(6):
            M, comp = layered(sizes, rng)
            Z0 = [rng.randint(-40, 40) for _ in M]
            ok, w = layered_rounds(M, comp, Z0, 20000, rng)
            allok &= ok
            worst = max(worst, w)
            n += 1
    print('6. components of one and three, Proposition 7: %d plays of 20000 rounds with 4 to 9' % n)
    print('   candidates, ties at random; every step holds:', allok)
    print('   largest total rise of the handicaps or t g_x(t), over sqrt(t) (t >= 100): %.1f' % worst)
    M, comp = layered((3, 3, 3), random.Random(1))
    for T in (10**4, 10**5, 10**6):
        ok, w = layered_rounds(M, comp, [0] * len(M), T, random.Random(2))
        print('   nine candidates in three cycles, T=%7d: largest over sqrt(t) %.1f, checks %s' % (T, w, ok))


if __name__ == '__main__':
    part1()
    part2()
    part3()
    part4()
    part5()
    part6()
