"""A loop with a ground at a random depth.

A program answers outright by a lottery g with probability eps and otherwise
goes once around a loop with channel K and asks again.  The law x of its
answer solves  x = eps g + (1 - eps) x K.

Checked here (see notes/loops/runs-models-grounds.md, Section 6):

1.  The solution is  sum_t eps (1 - eps)^t g K^t,  a lottery, and the answers
    given within k rounds have total probability 1 - (1 - eps)^k.
2.  It is moved by K by at most 2 eps in total.
3.  As eps goes to zero it approaches g carried to the long-run average of the
    run of K started at g, a lottery that K leaves in place.
4.  Examples: two programs that copy (the ground), a copy and a reverse
    (1/(2 - eps), towards one half), the turn of m places (towards the
    uniform lottery), and the slide, where the answer is geometric along the
    line and no lottery is approached.
5.  Two programs with their own grounds reduce to one loop with
    eps = 1 - (1 - eps_p)(1 - eps_q).

Needs numpy.
"""
import numpy as np


def solve(K, g, eps):
    n = len(g)
    return eps * g @ np.linalg.inv(np.eye(n) - (1 - eps) * K)


def series(K, g, eps, terms):
    x = np.zeros(len(g)); v = g.copy()
    for t in range(terms):
        x += eps * (1 - eps) ** t * v
        v = v @ K
    return x


def cesaro(K, g, N=200000):
    # long-run average of g K^t, by the averaged resolvent at a tiny eps
    return solve(K, g, 1.0 / N)


def main():
    rng = np.random.default_rng(11)
    ok = True
    w1 = w2 = w3 = 0.0
    for _ in range(200):
        n = int(rng.integers(2, 6))
        K = rng.dirichlet(np.ones(n) * 0.3, size=n)
        if rng.random() < 0.3:
            K = np.eye(n)[rng.permutation(n)]
        g = rng.dirichlet(np.ones(n))
        eps = float(rng.uniform(0.02, 1.0))
        x = solve(K, g, eps)
        w1 = max(w1, np.abs(x - series(K, g, eps, 3000)).max(), abs(x.sum() - 1), max(0.0, -x.min()))
        w2 = max(w2, np.abs(x - x @ K).sum() - 2 * eps)
        lim = cesaro(K, g)
        w3 = max(w3, np.abs(lim @ K - lim).max())
    print("200 random channels and grounds:")
    print("  solution = series, a lottery: largest error %.1e" % w1)
    print("  moved by at most 2 eps: largest excess %.1e" % w2)
    print("  the limit for small eps is left in place: largest error %.1e" % w3)
    ok &= w1 < 1e-9 and w2 < 1e-12 and w3 < 1e-4

    C = np.array([1.0, 0.0])
    I2 = np.eye(2); N2 = np.array([[0.0, 1.0], [1.0, 0.0]])
    print("examples, probability of C with ground C:")
    for eps in (0.5, 0.1, 0.01):
        a = solve(I2, C, eps)[0]; b = solve(N2, C, eps)[0]
        print("  eps = %.2f: copy and copy %.4f, copy and reverse %.4f (1/(2 - eps) = %.4f)" % (eps, a, b, 1 / (2 - eps)))
        ok &= abs(a - 1) < 1e-12 and abs(b - 1 / (2 - eps)) < 1e-12
    m = 5
    T = np.roll(np.eye(m), 1, axis=1)
    g = np.eye(m)[0]
    print("the turn of five places, ground at place 0:")
    for eps in (0.5, 0.1, 0.01):
        x = solve(T, g, eps)
        print("  eps = %.2f:" % eps, np.round(x, 4), " distance from uniform %.4f" % np.abs(x - 1 / m).sum())
    ok &= np.abs(solve(T, g, 1e-6) - 1 / m).max() < 1e-5
    print("the slide (a long line), ground at place 0: weight eps (1 - eps)^t at place t;")
    for eps in (0.5, 0.1, 0.01):
        L = 4000
        x = np.array([eps * (1 - eps) ** t for t in range(L)])
        moved = np.abs(x - np.concatenate([[0.0], x[:-1]])).sum()
        print("  eps = %.2f: largest weight %.4f, moved by the slide by %.4f (2 eps = %.2f)" % (eps, x.max(), moved, 2 * eps))
        ok &= abs(moved - 2 * eps) < 1e-9
    # two programs with their own grounds
    w = 0.0
    for _ in range(100):
        n = int(rng.integers(2, 5))
        Rp = rng.dirichlet(np.ones(n), size=n); Rq = rng.dirichlet(np.ones(n), size=n)
        gp = rng.dirichlet(np.ones(n)); gq = rng.dirichlet(np.ones(n))
        ep, eq = rng.uniform(0, 1), rng.uniform(0.05, 1)
        # c_p = ep gp + (1 - ep) c_q Rp ;  c_q = eq gq + (1 - eq) c_p Rq
        A = np.block([[np.eye(n), -(1 - eq) * Rq], [-(1 - ep) * Rp, np.eye(n)]])
        sol = np.concatenate([ep * gp, eq * gq]) @ np.linalg.inv(A)
        cp = sol[:n]
        eps = 1 - (1 - ep) * (1 - eq)
        g = (ep * gp + (1 - ep) * eq * gq @ Rp) / eps
        w = max(w, np.abs(cp - solve(Rq @ Rp, g, eps)).max())
    print("two programs with their own grounds reduce to one loop: largest error %.1e" % w)
    ok &= w < 1e-10
    print("all checks passed" if ok else "A CHECK FAILED")


if __name__ == "__main__":
    main()
