"""The leader rule with remembered polls, four candidates on one strong component
(The Leader Rule with Memory as Fictitious Play, Section 7, "A second weighted deficit").

Candidates a, b, c, d with a > b, a > c, b > c, b > d, c > d, d > a and odd margins drawn at
random.  Two of the four triples are cycles.  One of them, E, carries the maximal lottery pi;
the fourth candidate o loses to pi by gamma.  The other cycle T contains o and leaves out a
member z of E, who beats the maximal lottery w of T by theta.

With d_y the deficit of y (half the sum of the two highest scores less the score of y, zero
for the leader) and n_u the number of rounds led by u, checked at every round of every play:

1.  sum_T w_y d_y - theta n_z never falls (it is the handicaps of T weighted by w);
2.  sum_E pi_y d_y + gamma n_o never falls (the handicaps of E weighted by pi).

Reported at 10^3, 10^4 and 10^5 rounds: the changes of poll, the frequencies of the leaders
against pi, the deficit of o over the rounds against gamma, and the two weighted deficits.

Needs numpy.  Takes about a minute.
"""
import numpy as np

rng = np.random.default_rng(0)
PAIRS = [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (3, 0)]


def margins():
    M = np.zeros((4, 4))
    for x, y in PAIRS:
        m = float(rng.choice([1, 3, 5, 7]))
        M[x, y] = m
        M[y, x] = -m
    return M


def cycle_lottery(M, X):
    A = M[np.ix_(X, X)]
    w = np.array([abs(A[1, 2]), abs(A[0, 2]), abs(A[0, 1])])
    p = np.zeros(4)
    p[X] = w / w.sum()
    return p


def play(M, T, Z, pi, w, o, z, gamma, theta, marks):
    n = np.zeros(4)
    polls = 0
    last = None
    low1 = low2 = -np.inf
    ok = True
    out = []
    for t in range(1, T + 1):
        order = np.argsort(-Z, kind="stable")
        L, R = order[0], order[1]
        if (L, R) != last:
            polls += 1
            last = (L, R)
        n[L] += 1
        inc = M[:, L].copy()
        inc[L] = M[L, R]
        Z = Z + inc
        s = np.sort(Z)
        d = (s[-1] + s[-2]) / 2 - Z
        d[np.argmax(Z)] = 0.0
        v1 = w @ d - theta * n[z]
        v2 = pi @ d + gamma * n[o]
        ok &= v1 >= low1 - 1e-7 and v2 >= low2 - 1e-7
        low1, low2 = v1, v2
        if t in marks:
            out.append((t, polls, np.abs(n / t - pi).max(), d[o] / t, w @ d, theta * n[z], pi @ d))
    return ok, out


allok = True
for trial in range(8):
    M = margins()
    for X in ([0, 1, 3], [0, 2, 3]):
        p = cycle_lottery(M, X)
        if (M @ p <= 1e-9).all():
            E, pi = X, p
    T = [0, 2, 3] if E == [0, 1, 3] else [0, 1, 3]
    o = [x for x in range(4) if x not in E][0]
    z = [x for x in range(4) if x not in T][0]
    w = cycle_lottery(M, T)
    theta = float((M @ w)[z])
    gamma = float(-(M @ pi)[o])
    start = rng.integers(-30, 31, size=4).astype(float) if trial % 2 else np.zeros(4)
    ok, out = play(M, 10 ** 5, start, pi, w, o, z, gamma, theta, (10 ** 3, 10 ** 4, 10 ** 5))
    allok &= ok
    print("play %d: gamma %.2f, theta %.2f, both quantities never fall: %s" % (trial + 1, gamma, theta, ok))
    for t, polls, dist, do, om, tn, ps in out:
        print("   t = %6d: changes of poll %4d, frequencies within %.3f of pi, deficit of o over t %.3f, "
              "weighted deficit of T %.0f against theta n_z %.0f, of E %.0f" % (t, polls, dist, do, om, tn, ps))
print("all plays:", allok)
