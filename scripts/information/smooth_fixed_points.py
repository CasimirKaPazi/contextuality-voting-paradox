"""Self-confirming polls of approval voting with three candidates, as exact fixed points.

Used in notes/strategy/strategic-information/self-confirming-polls.md.  The electorate
is a continuum: six rankings with weights, and within the voters of a ranking
the value v of the middle candidate (best 1, worst 0) follows a Beta
distribution.  A voter approves her favourite, and the middle candidate if v
is above a threshold.  Beliefs about the shares of the eight approval ballots
have the mean and covariance of a Dirichlet distribution with parameters s
times the poll plus one half, and are taken as normal.  A ballot is valued by
the ties of two candidates for first place: for a voter ranking x, y, z the
threshold is P(x ties y) / (P(x ties y) + P(y ties z)), with P the density of
the tie on top.  A poll is given by the share of each ranking that approves
two, and is self-confirming if the replies reproduce it.

1. The normal beliefs against sampled Dirichlet beliefs at two fixed points.
2. Fixed points on random electorates (found from random starts by a root
   finder, so those found need not be all): how many, whether the walk of
   polls with steps of 5 per cent is stable at them, how close the leader is
   to the runner-up, who the leader is (the Condorcet winner, the candidate
   with the largest weight in the maximal lottery, the one with the largest
   total utility), the lottery of winners under the belief against the
   maximal lottery, and utility lost per voter by the leader, by that lottery
   and by the maximal lottery.
3. One cycle as beliefs sharpen.
4. The pivot lottery (Section 6 of the note): with uniform values, at every
   fixed point found on random electorates without a Condorcet winner, q is
   defined by P(x ties y) proportional to q_x q_y; checked that every expected
   tally of the poll is 1/2 + g_x(q) / (2 (1 - q_x)), with g_x(q) the margin of
   x against q as a share; how far q is from the maximal lottery as s grows,
   separately for fixed points with three candidates in contention and with
   one out (smallest q below 0.02), and whether the leader has the largest q
   and the largest weight in the maximal lottery.  The limit shares
   p_z / (p_x + p_z) against the cycle of part 3.
5. The leader in the limit (Section 6 of the note): for electorates without a
   Condorcet winner, the limit poll of Corollary 2 (3) and the scaled tally
   differences u that solve (*) with its covariance; checked that the
   covariance of the differences is that of independent noise with variances
   beta_x, the share of ballots that separate x from the others; how often
   the limit leader has the largest weight in the maximal lottery, and for the
   exceptions whether the leader has the larger beta; the same with equal
   noise (Proposition 3).  For the cycle of part 3 and three electorates,
   the scaled tallies and the lottery of winners at the fixed point found
   from the limit shares, up to s = 10^7, against the limit.

Needs numpy and scipy.  Run: python3 smooth_fixed_points.py [electorates per
cell, default 60]; about a quarter of an hour.  Parts 4 and 5 have their own
seeds and can be run alone.
"""
import itertools
import sys
import warnings
import numpy as np
from scipy.stats import norm, beta
from scipy.optimize import fsolve, linprog

warnings.filterwarnings('ignore')
RANK = list(itertools.permutations(range(3)))
SETS = [(), (0,), (1,), (2,), (0, 1), (1, 2), (0, 2), (0, 1, 2)]
INDEX = {frozenset(b): i for i, b in enumerate(SETS)}
A = np.array([[float(c in b) for b in SETS] for c in range(3)])


def poll(w, sig):
    p = np.zeros(8)
    for i, r in enumerate(RANK):
        p[INDEX[frozenset(r[:1])]] += w[i] * (1 - sig[i])
        p[INDEX[frozenset(r[:2])]] += w[i] * sig[i]
    return p


def belief(p, s):
    th = s * p + 0.5
    mu = th / th.sum()
    S = (np.diag(mu) - np.outer(mu, mu)) / (th.sum() + 1)
    return A @ mu, A @ S @ A.T


def log_tie(t, C, x, y):
    """Log density of x and y tied above the third candidate."""
    z = 3 - x - y
    d = np.zeros(3)
    d[x], d[y] = 1, -1
    e = np.full(3, 0.5)
    e[z] = -1
    md, me = d @ t, e @ t
    vd, ve, c = d @ C @ d, e @ C @ e, d @ C @ e
    return norm.logpdf(0, md, np.sqrt(vd)) + norm.logcdf((me - c / vd * md) / np.sqrt(ve - c * c / vd))


def reply(sig, w, s, ab):
    t, C = belief(poll(w, np.clip(sig, 0, 1)), s)
    out = np.zeros(6)
    for i, r in enumerate(RANK):
        top = log_tie(t, C, min(r[0], r[1]), max(r[0], r[1]))
        low = log_tie(t, C, min(r[1], r[2]), max(r[1], r[2]))
        tau = 1 / (1 + np.exp(low - top))
        out[i] = beta.sf(tau, ab[i, 0], ab[i, 1])
    return out


def fixed_points(w, s, ab, rng, starts=25):
    act = w > 1e-12
    sols = []
    for _ in range(starts):
        x = fsolve(lambda z: reply(z, w, s, ab) - z, rng.random(6), xtol=1e-12)
        x = np.where(act, x, reply(x, w, s, ab))
        if x.min() > -1e-9 and x.max() < 1 + 1e-9 and np.abs(reply(x, w, s, ab) - x)[act].max() < 1e-8:
            if not any(np.abs(x - y)[act].max() < 1e-4 for y in sols):
                sols.append(x)
    return sols


def walk_stable(x, w, s, ab):
    act = w > 1e-12
    J = np.zeros((6, 6))
    for i in range(6):
        e = np.zeros(6)
        e[i] = 1e-6
        J[:, i] = (reply(x + e, w, s, ab) - reply(x - e, w, s, ab)) / 2e-6
    ev = np.linalg.eigvals(J[np.ix_(act, act)])
    return np.abs(1 + 0.05 * (ev - 1)).max() < 1, ev


def margins(w):
    M = np.zeros((3, 3))
    for i, r in enumerate(RANK):
        for a in range(3):
            for b in range(a + 1, 3):
                M[r[a], r[b]] += w[i]
                M[r[b], r[a]] -= w[i]
    return M


def maximal_lottery(M):
    c = np.zeros(4)
    c[-1] = -1
    r = linprog(c, A_ub=np.hstack([-M.T, np.ones((3, 1))]), b_ub=np.zeros(3),
                A_eq=[[1, 1, 1, 0]], b_eq=[1], bounds=[(0, None)] * 3 + [(None, None)])
    return r.x[:3]


def utilities(w, ab):
    u = np.zeros(3)
    for i, r in enumerate(RANK):
        u[r[0]] += w[i]
        u[r[1]] += w[i] * ab[i, 0] / (ab[i, 0] + ab[i, 1])
    return u


def win_lottery(t, C, rng, K=50000):
    X = rng.multivariate_normal(t, C, K)
    return np.bincount(X.argmax(1), minlength=3) / K


def cycle_weights(al, be, ga):
    w = np.zeros(6)
    for r, x in zip(((0, 1, 2), (1, 2, 0), (2, 0, 1)), (al, be, ga)):
        w[RANK.index(r)] = x
    return w


def part1(rng):
    print('1. normal against Dirichlet beliefs, cycle with weights 4, 3, 2 of 9, uniform values')
    w = cycle_weights(4 / 9, 3 / 9, 2 / 9)
    ab = np.ones((6, 2))
    act = w > 0
    for s in (20, 85):
        x = fixed_points(w, s, ab, rng)[0]
        p = poll(w, x)
        T = rng.dirichlet(s * p + 0.5, 3000000) @ A.T
        P = {}
        for a, b in ((0, 1), (1, 2), (0, 2)):
            c = 3 - a - b
            P[(a, b)] = np.mean((np.abs(T[:, a] - T[:, b]) < 0.01) & ((T[:, a] + T[:, b]) / 2 > T[:, c]))
        g = lambda a, b: P[(min(a, b), max(a, b))]
        mc = np.array([1 - g(r[0], r[1]) / (g(r[0], r[1]) + g(r[1], r[2])) for r in RANK])
        print('   s=%d fixed point %s; Dirichlet reply there %s' % (s, np.round(x[act], 3), np.round(mc[act], 3)))
        print('      winners under the belief: normal %s, Dirichlet %s'
              % (np.round(win_lottery(*belief(p, s), rng, 200000), 3),
                 np.round(np.bincount(T.argmax(1), minlength=3) / len(T), 3)))


def part2(rng, cells):
    print('2. fixed points on random electorates, %d per cell' % cells)
    for kind in ('cycle', 'Condorcet winner'):
        for values in ('uniform', 'unequal'):
            for s in (20, 85, 1000):
                count, stab, gap, dist = [], [], [], []
                is_cw, is_ml, is_ut = [], [], []
                loss_lead, loss_lot, loss_ml = [], [], []
                for _ in range(cells):
                    while True:
                        if kind == 'cycle':
                            w = cycle_weights(*rng.dirichlet(np.ones(3)))
                        else:
                            w = rng.dirichlet(np.ones(6))
                        M = margins(w)
                        cw = [x for x in range(3) if all(M[x, y] > 0 for y in range(3) if y != x)]
                        if bool(cw) == (kind != 'cycle'):
                            break
                    ab = np.ones((6, 2)) if values == 'uniform' else rng.choice([0.5, 1, 3], (6, 2))
                    sols = fixed_points(w, s, ab, rng)
                    count.append(len(sols))
                    p = maximal_lottery(M)
                    u = utilities(w, ab)
                    for x in sols:
                        t, C = belief(poll(w, x), s)
                        f = win_lottery(t, C, rng)
                        lead = int(t.argmax())
                        stab.append(walk_stable(x, w, s, ab)[0])
                        srt = np.sort(t)
                        gap.append(srt[2] - srt[1])
                        dist.append(np.abs(f - p).max())
                        is_cw.append(bool(cw) and lead == cw[0])
                        is_ml.append(lead == int(p.argmax()))
                        is_ut.append(lead == int(u.argmax()))
                        loss_lead.append(u.max() - u[lead])
                        loss_lot.append(u.max() - f @ u)
                        loss_ml.append(u.max() - p @ u)
                k = len(stab)
                ex = np.array(loss_lot) - np.array(loss_ml)
                print('   %-16s %-7s s=%-4d | found: none %d, one %d, more %d | stable %d of %d | lead %.3f'
                      % (kind, values, s, count.count(0), count.count(1), sum(c > 1 for c in count),
                         sum(stab), k, np.median(gap)))
                print('      leader is: Condorcet winner %d, largest in the maximal lottery %d, largest utility %d (of %d)'
                      % (sum(is_cw), sum(is_ml), sum(is_ut), k))
                print('      winners\' lottery from the maximal lottery: median %.3f, largest %.3f'
                      % (np.median(dist), max(dist)))
                print('      utility lost: leader %.3f, winners\' lottery %.3f, maximal lottery %.3f;'
                      ' largest excess of the lottery of winners %.3f, of the leader %.3f'
                      % (np.mean(loss_lead), np.mean(loss_lot), np.mean(loss_ml), ex.max(),
                         (np.array(loss_lead) - np.array(loss_ml)).max()))


def part3(rng):
    print('3. the cycle 4, 3, 2 of 9 with uniform values as beliefs sharpen (maximal lottery 0.556, 0.111, 0.333)')
    w = cycle_weights(4 / 9, 3 / 9, 2 / 9)
    ab = np.ones((6, 2))
    act = w > 0
    for s in (5, 20, 85, 1000, 20000, 400000):
        for x in fixed_points(w, s, ab, rng):
            t, C = belief(poll(w, x), s)
            st, ev = walk_stable(x, w, s, ab)
            print('   s=%-6d approving two %s tallies %s winners %s stable %s, largest |eigenvalue| %.1f'
                  % (s, np.round(x[act], 3), np.round(t, 3), np.round(win_lottery(t, C, rng, 200000), 3),
                     st, np.abs(ev).max()))


def pivot_lottery(t, C):
    """q with P(x ties y) proportional to q_x q_y."""
    lg = {k: log_tie(t, C, *k) for k in ((0, 1), (1, 2), (0, 2))}
    gab, gbc, gac = (np.exp(lg[k] - lg[(0, 1)]) for k in ((0, 1), (1, 2), (0, 2)))
    q = np.array([np.sqrt(gab * gac / gbc), np.sqrt(gab * gbc / gac), np.sqrt(gbc * gac / gab)])
    return q / q.sum()


def part4(rng, nprof=20):
    print('4. the pivot lottery q, uniform values, %d electorates on six rankings without a Condorcet winner' % nprof)
    ab = np.ones((6, 2))
    profs = []
    while len(profs) < nprof:
        w = rng.dirichlet(np.ones(6))
        M = margins(w)
        p = maximal_lottery(M)
        if p.min() > 1e-3:
            profs.append((w, M, p))
    for s in (20, 85, 1000, 20000):
        err = 0.0
        three, out = [], []
        lq = lp = n = 0
        for w, M, p in profs:
            for x in fixed_points(w, s, ab, rng, starts=10):
                P = poll(w, x)
                T = A @ P
                t, C = belief(P, s)
                q = pivot_lottery(t, C)
                err = max(err, np.abs(0.5 + (M @ q) / (2 * (1 - q)) - T).max())
                (out if q.min() < 0.02 else three).append(np.abs(q - p).max())
                lead = int(np.argmax(t))
                lq += lead == int(np.argmax(q))
                lp += lead == int(np.argmax(p))
                n += 1
        f = lambda v: '%d, median %.3f, largest %.3f' % (len(v), np.median(v), max(v)) if v else '0'
        print('   s=%-6d %d fixed points; identity error %.1e; |q - p| with three in contention: %s;'
              % (s, n, err, f(three)))
        print('            with one out: %s; leader has the largest q %d, the largest p %d' % (f(out), lq, lp))
    w = cycle_weights(4 / 9, 3 / 9, 2 / 9)
    p = maximal_lottery(margins(w))
    lim = [p[r[2]] / (p[r[0]] + p[r[2]]) for r in ((0, 1, 2), (1, 2, 0), (2, 0, 1))]
    print('   cycle 4, 3, 2 of 9: limit shares p_z/(p_x+p_z) =', np.round(lim, 4))


def limit_poll(w, p):
    """The limit poll of Corollary 2 (3), the covariance of the scaled tallies and the variances beta."""
    pi = np.array([p[r[2]] / (p[r[0]] + p[r[2]]) for r in RANK])
    mu = poll(w, pi)
    Sig = A @ (np.diag(mu) - np.outer(mu, mu)) @ A.T
    bet = np.array([mu[INDEX[frozenset([x])]] + mu[INDEX[frozenset(set(range(3)) - {x})]] for x in range(3)])
    return mu, Sig, bet


def limit_tallies(p, Sig, starts=12):
    """All solutions u (mean zero) found of (*): P(x ties y) proportional to p_x p_y under N(u, Sig)."""
    def F(z):
        u = np.array([z[0], z[1], 0.])
        lab, lbc, lac = log_tie(u, Sig, 0, 1), log_tie(u, Sig, 1, 2), log_tie(u, Sig, 0, 2)
        return [lab - lbc - np.log(p[0] / p[2]), lac - lbc - np.log(p[0] / p[1])]
    sols = []
    for z0 in np.random.default_rng(0).normal(0, 1.5, (starts, 2)):
        z, _, ier, _ = fsolve(F, z0, full_output=True, xtol=1e-12)
        if ier == 1 and np.abs(F(z)).max() < 1e-9:
            u = np.array([z[0], z[1], 0.])
            u -= u.mean()
            if not any(np.abs(u - v).max() < 1e-6 for v in sols):
                sols.append(u)
    return sols


def part5(rng, nprof=400):
    print('5. the leader in the limit, %d electorates on six rankings without a Condorcet winner' % nprof)
    n = one = lead_p = order_eq = exc_beta = 0
    gaps = []
    err = 0.0
    while n < nprof:
        w = rng.dirichlet(np.ones(6))
        p = maximal_lottery(margins(w))
        if p.min() < 1e-3:
            continue
        n += 1
        mu, Sig, bet = limit_poll(w, p)
        for x, y in ((0, 1), (1, 2), (0, 2)):
            d = np.zeros(3)
            d[x], d[y] = 1, -1
            err = max(err, abs(d @ Sig @ d - bet[x] - bet[y]))
        sols = limit_tallies(p, Sig)
        one += len(sols) == 1
        u = sols[0]
        if np.argmax(u) == np.argmax(p):
            lead_p += 1
        else:
            exc_beta += bet[np.argmax(u)] > bet[np.argmax(p)]
            gaps.append(p.max() - p[np.argmax(u)])
        ue = limit_tallies(p, np.eye(3) / 4)[0]
        order_eq += list(np.argsort(ue)) == list(np.argsort(p))
    print('   variance of differences against beta_x + beta_y: largest error %.1e' % err)
    print('   exactly one solution of (*) found: %d; limit leader has the largest p: %d;' % (one, lead_p))
    print('   exceptions %d, leader has the larger beta in %d, p behind by at most %.3f' % (n - lead_p, exc_beta, max(gaps)))
    print('   with equal noise the order of u is the order of p: %d' % order_eq)
    ab = np.ones((6, 2))
    cases = [cycle_weights(4 / 9, 3 / 9, 2 / 9)]
    while len(cases) < 4:
        w = rng.dirichlet(np.ones(6))
        if maximal_lottery(margins(w)).min() > 0.05:
            cases.append(w)
    for w in cases:
        p = maximal_lottery(margins(w))
        mu, Sig, bet = limit_poll(w, p)
        u = limit_tallies(p, Sig)[0]
        print('   p %s limit: scaled tallies %s winners %s' % (np.round(p, 3), np.round(u, 3),
                                                          np.round(win_lottery(u, Sig, rng, 400000), 3)))
        for s in (20000, 400000, 10 ** 7):
            pi = np.array([p[r[2]] / (p[r[0]] + p[r[2]]) for r in RANK])
            x = fsolve(lambda z: reply(z, w, s, ab) - z, pi, xtol=1e-12)
            if np.abs(reply(x, w, s, ab) - x).max() < 1e-8:
                t, C = belief(poll(w, x), s)
                print('      s=%-8d scaled tallies %s winners %s' % (s, np.round(np.sqrt(s + 5) * (t - t.mean()), 3),
                                                                 np.round(win_lottery(t, C, rng, 400000), 3)))


if __name__ == '__main__':
    rng = np.random.default_rng(1)
    np.set_printoptions(suppress=True)
    part1(rng)
    part3(rng)
    part4(np.random.default_rng(1))
    part5(np.random.default_rng(2))
    part2(rng, int(sys.argv[1]) if len(sys.argv) > 1 else 60)
