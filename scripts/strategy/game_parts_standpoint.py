"""The three parts of a game taken from another standpoint
(The Three Parts of a Game, Section 6).

A standpoint gives every participant a lottery mu_i over her own choices, each with a chance.
From it (Abdou, Pnevmatikos, Scarsini and Venel 2022, with constant second weights):

    part without strategic effect of i:  her payoff when her own choice is drawn from mu_i;
    part with a potential:  fitted by least squares to the gains from single changes, the
        change of i from s to s' at the profile p weighted by mu(p) mu_i(s');
    part that goes around (harmonic with the weights mu):  the rest.

With the uniform lotteries and equally many choices for everyone this is the division of
game_parts.py.  K is the sum of the gains around a square of two participants' changes.

Checked here:

0.  the uniform standpoint against game_parts.py; in the part that goes around the payoffs
    add up to zero and every choice is paid alike against mu; the three sizes add up;
1.  two participants: the part that goes around pays -1/2 times the mean of K over a choice
    of each drawn from the standpoint; with three participants the like formula fails;
2.  symmetric games of two choices: no part that goes around from any standpoint; the
    prisoner's dilemma, what the other's cooperation is worth from a standpoint;
3.  votes among three sides: the shares of the parts from the uniform standpoint and their
    range over 300 standpoints; the squares with K not zero; profiles on a cycle of
    improving changes and profiles at rest;
4.  the floor of a participant is the largest, over her own lotteries, of the least value
    of her part without strategic effect.

Needs numpy and scipy.  Takes a few seconds.
"""
import itertools
import numpy as np
import game_parts as gp


def wparts(us, mus):
    n=len(us); shape=us[0].shape
    def avg(a,m):
        mu=mus[m].reshape([-1 if j==m else 1 for j in range(n)])
        return (a*mu).sum(axis=m,keepdims=True)
    N=[np.broadcast_to(avg(u,m),shape).copy() for m,u in enumerate(us)]
    hat=[u-Nm for u,Nm in zip(us,N)]
    profiles=list(itertools.product(*[range(h) for h in shape])); idx={p:i for i,p in enumerate(profiles)}
    rows=[];rhs=[]
    for p in profiles:
        wp=np.prod([mus[j][p[j]] for j in range(n)])
        for m in range(n):
            for s in range(p[m]+1,shape[m]):
                q=p[:m]+(s,)+p[m+1:]
                w=np.sqrt(wp*mus[m][s])
                row=np.zeros(len(profiles)); row[idx[q]]=w; row[idx[p]]=-w
                rows.append(row); rhs.append(w*(hat[m][q]-hat[m][p]))
    phi=np.linalg.lstsq(np.array(rows),np.array(rhs),rcond=None)[0].reshape(shape)
    P=[phi-avg(phi,m) for m in range(n)]
    H=[h-p for h,p in zip(hat,P)]
    return N,P,H,phi
def W(mus):
    w=np.ones(())
    for mu in mus: w=np.multiply.outer(w,mu)
    return w
def wsize(part,mus):
    w=W(mus); return float(sum((w*a*a).sum() for a in part))
def wshares(us,mus):
    w=W(mus)
    cen=[u-(w*u).sum() for u in us]
    N,P,H,_=wparts(cen,mus)
    a,b,c=wsize(N,mus),wsize(P,mus),wsize(H,mus)
    t=a+b+c
    return a/t,b/t,c/t,abs(wsize(cen,mus)-t)/t

def vote_game(U, rule, w):
    n,k=U.shape; us=[np.zeros((k,)*n) for _ in range(n)]
    for p in itertools.product(range(k),repeat=n):
        tally=np.zeros(k)
        for m in range(n): tally[p[m]]+=w[m]
        if rule=='ballot': lot=tally
        else:
            win=np.flatnonzero(np.isclose(tally,tally.max())); lot=np.zeros(k); lot[win]=1/len(win)
        for m in range(n): us[m][p]=lot@U[m]
    return us


def square(us, m, j, p, a2, b2):
    def at(x, y):
        q = list(p); q[m] = x; q[j] = y
        return tuple(q)
    a, b = p[m], p[j]
    return ((us[m][at(a2, b)] - us[m][at(a, b)]) + (us[j][at(a2, b2)] - us[j][at(a2, b)])
            + (us[m][at(a, b2)] - us[m][at(a2, b2)]) + (us[j][at(a, b)] - us[j][at(a, b2)]))


def mean_square(us, mus, m, j, p):
    return sum(mus[m][a2] * mus[j][b2] * square(us, m, j, p, a2, b2)
               for a2 in range(us[0].shape[m]) for b2 in range(us[0].shape[j]))


rng = np.random.default_rng(1)
w0 = w1 = w2 = w3 = 0.0
for _ in range(60):
    n = int(rng.integers(2, 4)); k = int(rng.integers(2, 4))
    us = [rng.normal(size=(k,) * n) for _ in range(n)]
    N, P, H, _ = gp.parts(us); N2, P2, H2, _ = wparts(us, [np.ones(k) / k] * n)
    w0 = max(w0, max(np.abs(a - b).max() for a, b in zip(P + H, P2 + H2)))
    mus = [rng.dirichlet(np.ones(k)) for _ in range(n)]
    N3, P3, H3, _ = wparts(us, mus)
    w1 = max(w1, np.abs(sum(H3)).max())
    for m in range(n):
        a = H3[m]
        for j in range(n):
            if j != m:
                a = (a * mus[j].reshape([-1 if i == j else 1 for i in range(n)])).sum(axis=j, keepdims=True)
        w2 = max(w2, np.ptp(a))
    w3 = max(w3, wshares(us, mus)[3])
print("0. uniform standpoint against game_parts.py: %.1e; payoffs of the part that goes around add up to %.1e;" % (w0, w1))
print("   every choice paid alike against mu in it: %.1e; the sizes add up: %.1e" % (w2, w3))

worst = 0.0
for _ in range(100):
    h1, h2 = rng.integers(2, 5, size=2)
    us = [rng.normal(size=(h1, h2)) for _ in range(2)]
    mus = [rng.dirichlet(np.ones(h1)), rng.dirichlet(np.ones(h2))]
    H = wparts(us, mus)[2]
    F = np.array([[-mean_square(us, mus, 0, 1, (a, b)) / 2 for b in range(h2)] for a in range(h1)])
    worst = max(worst, np.abs(H[0] - F).max(), np.abs(H[1] + F).max())
print("1. two participants, 100 random games and standpoints: H_1 = -E K / 2, largest error %.1e" % worst)
res = []
for _ in range(5):
    us = [rng.normal(size=(2, 2, 2)) for _ in range(3)]; mus = [rng.dirichlet(np.ones(2)) for _ in range(3)]
    H = wparts(us, mus)[2]
    prof = list(itertools.product(range(2), repeat=3))
    xs = np.array([sum(mean_square(us, mus, 0, j, p) for j in (1, 2)) for p in prof])
    ys = np.array([H[0][p] for p in prof])
    c = (xs @ ys) / (xs @ xs)
    res.append(np.abs(ys - c * xs).max() / np.abs(ys).max())
print("   three participants: the sum over the two others, with the best factor, misses by %.2f to %.2f of the largest payoff" % (min(res), max(res)))

worst = 0.0
for _ in range(200):
    A = rng.normal(size=(2, 2))
    mus = [rng.dirichlet(np.ones(2)) for _ in range(2)]
    worst = max(worst, wsize(wparts([A, A.T], mus)[2], [np.ones(2)] * 2))
print("2. symmetric games of two choices, 200 with random standpoints: largest size of the part that goes around %.1e" % worst)
T, R, Pp, S = 5.0, 3.0, 1.0, 0.0
A = np.array([[R, S], [T, Pp]])
for x in (0.1, 0.5, 0.9):
    N, P, H, _ = wparts([A, A.T], [np.array([x, 1 - x])] * 2)
    print("   dilemma 5, 3, 1, 0 from cooperation with chance %.1f: the other's cooperation is worth %.2f = x(R-S) + (1-x)(T-P) = %.2f;"
          " gain from defecting %.2f and %.2f" % (x, N[0][0, 0] - N[0][0, 1], x * (R - S) + (1 - x) * (T - Pp),
                                                  P[0][1, 0] - P[0][0, 0], P[0][1, 1] - P[0][0, 1]))

w = np.array([.4, .35, .25])
cases = {'a cycle': np.array([[1, .5, 0], [0, 1, .5], [.5, 0, 1]]),
         'two ends and a middle': np.array([[1, .5, 0], [0, .5, 1], [.5, 1, .5]]),
         'all agree': np.array([[1, .5, 0]] * 3)}
print("3. three sides of 40, 35 and 25 per cent; shares (without strategic effect, potential, around):")
prof = list(itertools.product(range(3), repeat=3)); ix = {p: i for i, p in enumerate(prof)}
for name, U in cases.items():
    for rule in ('ballot', 'plurality'):
        us = vote_game(U, rule, w)
        sh = np.array([wshares(us, [rng.dirichlet(np.ones(3)) for _ in range(3)])[:3] for _ in range(300)])
        uni = wshares(us, [np.ones(3) / 3] * 3)[:3]
        Adj = np.zeros((27, 27))
        for p in prof:
            for m in range(3):
                for s in range(3):
                    q = p[:m] + (s,) + p[m + 1:]
                    if us[m][q] > us[m][p] + 1e-12:
                        Adj[ix[p], ix[q]] = 1
        Rch = np.linalg.matrix_power(Adj + np.eye(27), 27) > 0
        cyc = sum(1 for p in prof if any(Adj[ix[p], j] and Rch[j, ix[p]] for j in range(27)))
        rest = sum(1 for p in prof if Adj[ix[p]].sum() == 0)
        Ks = [abs(square(us, m, j, p, a2, b2)) for p in prof for m in range(3) for j in range(m + 1, 3)
              for a2 in range(3) for b2 in range(3) if a2 != p[m] and b2 != p[j]]
        print("   %-22s %-9s uniform %.2f %.2f %.2f; over 300 standpoints %.2f-%.2f, %.2f-%.2f, %.2f-%.2f;"
              % (name, rule, *uni, sh[:, 0].min(), sh[:, 0].max(), sh[:, 1].min(), sh[:, 1].max(), sh[:, 2].min(), sh[:, 2].max()))
        print("   %32s squares with K not zero %d of %d, largest %.2f; on a cycle of improving changes %d, at rest %d"
              % ("", sum(k > 1e-12 for k in Ks), len(Ks), max(Ks), cyc, rest))

worst = 0.0
for _ in range(40):
    U = rng.random((3, 3)); ww = rng.dirichlet(np.ones(3) * 4)
    for rule in ('ballot', 'plurality'):
        us = vote_game(U, rule, ww)
        for m in range(3):
            sec = gp.security(us[m], m)
            best = -np.inf
            for _t in range(200):
                mu = rng.dirichlet(np.ones(3) * 0.5)
                mus = [np.ones(3) / 3] * 3; mus[m] = mu
                Nm = np.tensordot(mu, np.moveaxis(us[m], m, 0), axes=1)
                best = max(best, Nm.min())
                worst = max(worst, Nm.min() - sec)
print("4. floors, 40 random votes: least value of the part without strategic effect never above the floor (largest excess %.1e)" % worst)
