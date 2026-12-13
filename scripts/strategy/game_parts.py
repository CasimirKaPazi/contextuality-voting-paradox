"""The three parts of a game, for games that occur in the notes.

Every finite game is the sum of a potential part, a harmonic part and a part
without strategic effect (Candogan, Menache, Ozdaglar and Parrilo 2011).
Used in notes/alignment/three-parts-of-a-game.md.

    nonstrategic part of player m:  the average of her payoff over her own
        strategies, a function of the others' strategies alone;
    potential part:  the normalised game whose gains from unilateral changes
        are the differences of one function phi, fitted by least squares;
    harmonic part:  the rest.

Checked here:

0.  The code against the paper: formula (31) for bimatrix games on random
    games, and rock-paper-scissors (harmonic) and its generalisation.
1.  The game of majority margins: potential part = the game in which each
    player is paid the Borda score (mean margin) of her own candidate,
    harmonic part = the game of the cyclic part of the margins; on random
    electorates.  When is the maximal lottery a single candidate.
2.  The prisoner's dilemma: no harmonic part; the gain from mutual cooperation
    is in the nonstrategic part.  All symmetric 2 x 2 games.
3.  A decision by vote among sides, under the random ballot (no harmonic
    part, for any utilities) and under plurality with three sides of which
    any two outnumber the third (the shares of the three parts, for opposed,
    cyclic and agreeing preferences).
4.  Floors: what a side can secure with a lottery over its own choices is at
    least the least value of its nonstrategic part; under the random ballot
    it exceeds it by the side's share times (best - mean utility) and equals
    share * best + (1 - share) * worst; under plurality with three sides it
    is the side's worst outcome.

5.  An open future: with probability theta the positions are drawn afresh
    after the choices, so each participant is paid (1 - theta) times her own
    payoff plus theta times the mean payoff.  The harmonic part shrinks by
    the factor 1 - theta; in the prisoner's dilemma mutual cooperation is an
    equilibrium exactly from theta = 2 (T - R)/(T - S) on, and at theta = 1
    exactly when 2R >= T + S, the condition under which both sides of equal
    size accept cooperation in place of the random ballot.

6.  Two sides of shares p and 1 - p, positions drawn by size: cooperation
    is at rest for the larger side exactly when theta (1 - p) >=
    (T - R)/(T - S).  With positions wholly open and p above
    b = (R - S)/(T - S) the best lottery for everyone lets the larger side
    defect for certain; under consent above the random ballot the larger
    side defects with probability between (p - b)/(1 - b) and
    1 - (1 - p)/b.

Needs numpy and scipy.
"""
import itertools
import numpy as np
from scipy.optimize import linprog


def parts(us):
    """us: list of payoff arrays, one per player, each of shape (h_1, ..., h_n).
    Returns (N, P, H), lists of arrays, and the potential phi."""
    n = len(us)
    shape = us[0].shape
    N = [np.broadcast_to(u.mean(axis=m, keepdims=True), shape).copy() for m, u in enumerate(us)]
    hat = [u - Nm for u, Nm in zip(us, N)]
    profiles = list(itertools.product(*[range(h) for h in shape]))
    idx = {p: i for i, p in enumerate(profiles)}
    rows, rhs = [], []
    for p in profiles:
        for m in range(n):
            for s in range(p[m] + 1, shape[m]):
                q = p[:m] + (s,) + p[m + 1:]
                row = np.zeros(len(profiles)); row[idx[q]] = 1; row[idx[p]] = -1
                rows.append(row); rhs.append(hat[m][q] - hat[m][p])
    phi = np.linalg.lstsq(np.array(rows), np.array(rhs), rcond=None)[0].reshape(shape)
    P = [phi - phi.mean(axis=m, keepdims=True) for m in range(n)]
    H = [h - p for h, p in zip(hat, P)]
    return N, P, H, phi


def size(part):
    return float(sum((a ** 2).sum() for a in part))


def shares(us):
    """Shares of the squared size of the payoffs, after removing each player's mean payoff."""
    cen = [u - u.mean() for u in us]
    N, P, H, _ = parts(cen)
    tot = size(N) + size(P) + size(H)
    return size(N) / tot, size(P) / tot, size(H) / tot, abs(size(cen) - tot)


def security(u, m):
    """What player m can secure with a lottery over her own choices."""
    A = np.moveaxis(u, m, 0)
    h = A.shape[0]
    A = A.reshape(h, -1)
    c = np.zeros(h + 1); c[-1] = -1
    res = linprog(c, A_ub=np.hstack([-A.T, np.ones((A.shape[1], 1))]), b_ub=np.zeros(A.shape[1]),
                  A_eq=[np.append(np.ones(h), 0)], b_eq=[1], bounds=[(0, None)] * h + [(None, None)])
    return -res.fun


def main():
    rng = np.random.default_rng(3)
    ok = True

    # 0. against the paper
    worst = 0.0
    for _ in range(100):
        h = int(rng.integers(2, 5))
        A = rng.normal(size=(h, h)); B = rng.normal(size=(h, h))
        N, P, H, _ = parts([A, B])
        An = A - A.mean(axis=0, keepdims=True); Bn = B - B.mean(axis=1, keepdims=True)
        S, D = (An + Bn) / 2, (An - Bn) / 2
        one = np.ones((h, h))
        G = (An @ one - one @ Bn) / (2 * h)
        worst = max(worst, np.abs(P[0] - (S + G)).max(), np.abs(P[1] - (S - G)).max(),
                    np.abs(H[0] - (D - G)).max(), np.abs(H[1] + (D - G)).max())
    rps = np.array([[0, -1, 1], [1, 0, -1], [-1, 1, 0]], dtype=float)
    N, P, H, _ = parts([rps, -rps])
    print("0. formula (31) of the paper on 100 random bimatrix games: largest difference %.1e;" % worst)
    print("   rock-paper-scissors: sizes N %.2f, P %.2f, H %.2f" % (size(N), size(P), size(H)))
    ok &= worst < 1e-9 and size(N) < 1e-12 and size(P) < 1e-12

    # 1. the game of majority margins
    worst = 0.0
    single = both = 0
    for _ in range(300):
        m = int(rng.integers(3, 6)); nv = int(rng.choice([5, 7, 9, 21]))
        M = np.zeros((m, m))
        for _v in range(nv):
            r = rng.permutation(m)
            pos = np.argsort(r)
            M += np.sign(pos[None, :] - pos[:, None])
        M /= nv
        beta = M.mean(axis=1)
        c = M - (beta[:, None] - beta[None, :])
        N, P, H, phi = parts([M, -M])
        worst = max(worst, np.abs(P[0] - beta[:, None]).max(), np.abs(P[1] - beta[None, :]).max(),
                    np.abs(H[0] - c).max(), np.abs(H[1] + c).max(), np.abs(c.sum(axis=1)).max())
        cw = any(all(M[a, b] > 0 for b in range(m) if b != a) for a in range(m))
        borda_cw = all(M[beta.argmax(), b] > 0 for b in range(m) if b != beta.argmax())
        single += cw; both += cw and borda_cw
    print("1. game of majority margins, 300 random electorates: potential part = Borda scores, harmonic part = cyclic part,")
    print("   largest difference %.1e; a Condorcet winner in %d, of which it is the Borda winner in %d" % (worst, single, both))
    ok &= worst < 1e-9

    # 2. the prisoner's dilemma and symmetric 2 x 2 games
    T, R, Pp, S = 5.0, 3.0, 1.0, 0.0
    A = np.array([[R, S], [T, Pp]])
    N, P, H, phi = parts([A, A.T])
    print("2. prisoner's dilemma (T, R, P, S) = (5, 3, 1, 0), strategies C, D:")
    print("   nonstrategic part of the row player (what the other's choice gives her):", N[0][0], "difference C - D = (R + T - S - P)/2 = %.1f" % ((R + T - S - Pp) / 2))
    print("   potential part of the row player:\n", P[0], "\n   harmonic part size %.1e" % size(H))
    ok &= size(H) < 1e-12
    worst = 0.0
    for _ in range(200):
        A = rng.normal(size=(2, 2))
        worst = max(worst, size(parts([A, A.T])[2]))
    print("   200 random symmetric 2 x 2 games: largest harmonic part %.1e" % worst)
    ok &= worst < 1e-12

    # 3. a vote among sides
    def vote_game(U, rule, w):
        """U[m, x]: utility of side m for option x; each side names an option."""
        n, k = U.shape
        us = [np.zeros((k,) * n) for _ in range(n)]
        for p in itertools.product(range(k), repeat=n):
            if rule == 'ballot':
                lot = np.zeros(k)
                for m in range(n):
                    lot[p[m]] += w[m]
            else:
                tally = np.zeros(k)
                for m in range(n):
                    tally[p[m]] += w[m]
                win = np.flatnonzero(np.isclose(tally, tally.max()))
                lot = np.zeros(k); lot[win] = 1 / len(win)
            for m in range(n):
                us[m][p] = lot @ U[m]
        return us

    worst = 0.0
    for _ in range(50):
        n = int(rng.integers(2, 4)); k = int(rng.integers(2, 4))
        U = rng.random((n, k)); w = rng.dirichlet(np.ones(n))
        worst = max(worst, shares(vote_game(U, 'ballot', w))[2])
    print("3. random ballot among sides, 50 random cases: largest harmonic share %.1e" % worst)
    ok &= worst < 1e-12
    w = np.array([0.4, 0.35, 0.25])
    cases = {
        'cyclic (a>b>c, b>c>a, c>a>b)': np.array([[1, .5, 0], [0, 1, .5], [.5, 0, 1]]),
        'opposed ends (a>b>c, c>b>a, b first)': np.array([[1, .5, 0], [0, .5, 1], [.5, 1, .5]]),
        'agreeing (all a>b>c)': np.array([[1, .5, 0], [1, .5, 0], [1, .5, 0]]),
    }
    print("   three sides of 40, 35 and 25 per cent, three options, shares (nonstrategic, potential, harmonic):")
    for name, U in cases.items():
        for rule in ('ballot', 'plurality'):
            s = shares(vote_game(U, rule, w))
            print("     %-38s %-9s  %.2f  %.2f  %.2f" % (name, rule, s[0], s[1], s[2]))
            ok &= s[3] < 1e-9
    U = np.array([[1.0, 0.0], [0.0, 1.0]])
    us = vote_game(U, 'plurality', np.array([0.6, 0.4]))
    N, P, H, _ = parts(us)
    tot = ((us[1] - us[1].mean()) ** 2).sum()
    print("   two sides of 60 and 40 per cent, two options, plurality: of the smaller side's payoff,")
    print("     nonstrategic %.2f, potential %.2f, harmonic %.2f" % (((N[1] - us[1].mean()) ** 2).sum() / tot, (P[1] ** 2).sum() / tot, (H[1] ** 2).sum() / tot))
    ok &= (P[1] ** 2).sum() + (H[1] ** 2).sum() < 1e-12
    # 4. floors
    print("4. floors (what a side secures) against the least value of its nonstrategic part:")
    worst_ge = worst_rb = worst_pl = 0.0
    for _ in range(60):
        k = 3
        U = rng.random((3, k)); ww = rng.dirichlet(np.ones(3) * 4)
        while ww.max() >= 0.5:
            ww = rng.dirichlet(np.ones(3) * 4)
        for rule in ('ballot', 'plurality'):
            us = vote_game(U, rule, ww)
            N = parts(us)[0]
            for m in range(3):
                sec = security(us[m], m)
                worst_ge = max(worst_ge, N[m].min() - sec)
                if rule == 'ballot':
                    worst_rb = max(worst_rb, abs(sec - (ww[m] * U[m].max() + (1 - ww[m]) * U[m].min())),
                                   abs(sec - N[m].min() - ww[m] * (U[m].max() - U[m].mean())))
                else:
                    worst_pl = max(worst_pl, abs(sec - U[m].min()), abs(N[m].min() - U[m].min()))
    print("   60 random cases of three sides, none a majority: floor >= least nonstrategic value (largest violation %.1e);" % max(worst_ge, 0))
    print("   random ballot: floor = share * best + (1 - share) * worst = least nonstrategic value + share * (best - mean), error %.1e;" % worst_rb)
    print("   plurality: floor = least nonstrategic value = the side's worst outcome, error %.1e" % worst_pl)
    ok &= worst_ge < 1e-8 and worst_rb < 1e-8 and worst_pl < 1e-8
    for rule in ('ballot', 'plurality'):
        us = vote_game(cases['cyclic (a>b>c, b>c>a, c>a>b)'], rule, w)
        N = parts(us)[0]
        print("   cyclic preferences, %s: floors %s, least nonstrategic values %s"
              % (rule, np.round([security(us[m], m) for m in range(3)], 3), np.round([N[m].min() for m in range(3)], 3)))
    # 5. an open future
    def veiled(us, theta):
        mean = sum(us) / len(us)
        return [(1 - theta) * u + theta * mean for u in us]

    worst = 0.0
    for _ in range(60):
        n = int(rng.integers(2, 4)); h = int(rng.integers(2, 4))
        us = [rng.normal(size=(h,) * n) for _ in range(n)]
        H0 = parts(us)[2]
        for theta in (0.0, 0.3, 0.7, 1.0):
            Ht = parts(veiled(us, theta))[2]
            worst = max(worst, max(np.abs(a - (1 - theta) * b).max() for a, b in zip(Ht, H0)))
    print("5. open future: harmonic part of the game with weight theta on the mean payoff = (1 - theta) times the harmonic part,")
    print("   60 random games of two and three players: largest difference %.1e" % worst)
    ok &= worst < 1e-9
    bad = 0
    for _ in range(2000):
        S_, P_, R_, T_ = np.sort(rng.random(4))
        if not 2 * R_ > T_ + S_:
            continue
        A = np.array([[R_, S_], [T_, P_]])
        for theta in rng.random(5):
            us = veiled([A, A.T], theta)
            eq = us[0][0, 0] >= us[0][1, 0] - 1e-12        # (C, C): no gain from defecting
            bad += eq != (theta >= 2 * (T_ - R_) / (T_ - S_) - 1e-12)
    print("   prisoner's dilemma, 2000 random payoffs: mutual cooperation an equilibrium exactly for theta >= 2 (T - R)/(T - S): %d exceptions" % bad)
    ok &= bad == 0
    us0 = vote_game(cases['cyclic (a>b>c, b>c>a, c>a>b)'], 'plurality', w)
    h0 = size(parts(us0)[2])
    row = ["theta %.2f: %.2f" % (th, size(parts(veiled(us0, th))[2]) / h0) for th in (0, 0.25, 0.5, 0.75, 1)]
    print("   plurality among three sides with cyclic preferences, squared size of the harmonic part relative to theta = 0: " + ", ".join(row))
    # 6. two sides of unequal size
    bad = bad2 = 0
    for _ in range(3000):
        S_, P_, R_, T_ = np.sort(rng.random(4))
        if not 2 * R_ > T_ + S_:
            continue
        p = rng.uniform(0.5, 1); theta = rng.random()
        b = (R_ - S_) / (T_ - S_)
        # larger side: defect against a cooperating smaller side?
        coop = R_
        defect = (1 - theta) * T_ + theta * (p * T_ + (1 - p) * S_)
        bad += (coop >= defect - 1e-12) != (theta * (1 - p) >= (T_ - R_) / (T_ - S_) - 1e-12)
        if p > b + 1e-9:
            # lotteries (1 - d) cooperation + d (larger side defects); acceptance against the random ballot
            ds = np.linspace(0, 1, 2001)
            large = (1 - ds) * R_ + ds * T_ >= p * T_ + (1 - p) * S_ - 1e-12
            small = (1 - ds) * R_ + ds * S_ >= p * S_ + (1 - p) * T_ - 1e-12
            acc = ds[large & small]
            lo, hi = (p - b) / (1 - b), 1 - (1 - p) / b
            if len(acc):
                bad2 += abs(acc.min() - lo) > 1e-3 or abs(acc.max() - hi) > 1e-3
            else:
                bad2 += hi - lo > 1e-3
            # behind the veil by size the mean payoff is largest at d = 1
            mean = (1 - ds) * R_ + ds * (p * T_ + (1 - p) * S_)
            bad2 += mean.argmax() != len(ds) - 1
    print("6. two sides of unequal size, 3000 random cases: threshold theta (1 - p) >= (T - R)/(T - S): %d exceptions;" % bad)
    print("   above the share b: veil gives defection for certain, consent between (p - b)/(1 - b) and 1 - (1 - p)/b: %d exceptions" % bad2)
    ok &= bad == 0 and bad2 == 0
    print("all checks passed" if ok else "A CHECK FAILED")


if __name__ == "__main__":
    main()
