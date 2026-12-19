"""The maximal lottery as a model of a loop (notes/loops/maximal-lottery-as-model.md).

For a lottery p over candidates, the channel G_p sends a candidate x to a draw y from p with
the probability that a voter drawn at random prefers y to x, and leaves x otherwise.

1. On random electorates the maximal lottery is left in place by its own channel, and its
   support is in one piece under the majority relation (Propositions 1 and 3).
2. For a cycle of three: the maximal lottery, the equal currents, and the lottery that the
   channel of the uniform lottery leaves in place, which is another one (Section 3).
3. Every sure candidate is left in place by its own channel (Proposition 1, the converse).
4. The identity of Proposition 4: the flow between two candidates is the sum over third
   candidates of the weights of the triples, plus the differences of the margins against p.
5. The cross flows of Proposition 6 in the two examples with four candidates.
6. Proposition 7: the part of the margins that goes around, from a lottery p.
"""
import itertools
import numpy as np
from scipy.optimize import linprog

rng = np.random.default_rng(1)


def margins(m, n):
    M = np.zeros((m, m))
    for _ in range(n):
        pos = np.argsort(rng.permutation(m))
        for x in range(m):
            for y in range(m):
                if pos[x] < pos[y]:
                    M[x, y] += 1
                    M[y, x] -= 1
    return M / n


def maximal_lottery(M):
    m = len(M)
    res = linprog(np.zeros(m), A_ub=M, b_ub=np.zeros(m), A_eq=np.ones((1, m)), b_eq=[1],
                  bounds=[(0, 1)] * m, method="highs")
    return res.x


def channel(M, p):
    m = len(M)
    K = np.zeros((m, m))
    for x in range(m):
        for y in range(m):
            if y != x:
                K[x, y] = p[y] * (1 + M[y, x]) / 2
        K[x, x] = 1 - K[x].sum()
    return K


def main():
    moved = pieces = supports = 0
    for _ in range(2000):
        m = rng.integers(3, 7)
        n = 2 * rng.integers(1, 15) + 1
        M = margins(m, n)
        p = maximal_lottery(M)
        if abs(p @ channel(M, p) - p).max() > 1e-9:
            moved += 1
        S = [i for i in range(m) if p[i] > 1e-9]
        if len(S) > 1:
            supports += 1
            R = np.array([[1 if (M[x, y] > 0 or x == y) else 0 for y in S] for x in S])
            if (np.linalg.matrix_power(R, len(S)) > 0).all():
                pieces += 1
    print("1. electorates in which the maximal lottery is moved by its channel:", moved, "of 2000")
    print("   supports of more than one candidate:", supports, "; in one piece:", pieces)

    a, b, c = 0.2, 0.5, 0.9  # margins of a over b, b over c, c over a
    M = np.array([[0, a, -c], [-a, 0, b], [c, -b, 0]])
    p = np.array([b, c, a]) / (a + b + c)
    print("2. maximal lottery", p, "; currents", p[0] * p[1] * a, p[1] * p[2] * b, p[2] * p[0] * c,
          "; abc/(a+b+c)^2 =", a * b * c / (a + b + c) ** 2)
    K = channel(M, np.ones(3) / 3)
    w, v = np.linalg.eig(K.T)
    st = np.real(v[:, np.argmax(np.real(w))])
    st /= st.sum()
    print("   left in place by the channel of the uniform lottery:", st)
    print("   chance that the holder stays, (1 + |p|^2)/2:", (1 + p @ p) / 2,
          "=", float(p @ np.diag(channel(M, p))))
    e = np.array([1.0, 0, 0])
    print("3. a sure candidate moved by its channel:", abs(e @ channel(M, e) - e).max())


def triples(M, p):
    m = len(M)
    B = np.zeros((m, m))
    for x, y, z in itertools.combinations(range(m), 3):
        w = p[x] * p[y] * p[z] * (M[x, y] + M[y, z] + M[z, x])
        for a, b in ((x, y), (y, z), (z, x)):
            B[a, b] += w
            B[b, a] -= w
    return B


def several():
    worst = 0
    for _ in range(300):
        m = rng.integers(3, 7)
        M = margins(m, int(rng.integers(2, 20)))
        p = rng.dirichlet(np.ones(m))
        g = M @ p
        worst = max(worst, abs(triples(M, p) - np.outer(p, p) * (M + g[None, :] - g[:, None])).max())
    print("4. identity for random lotteries, largest error:", worst)
    worst = 0
    for _ in range(300):
        m = rng.integers(3, 7)
        M = margins(m, 2 * int(rng.integers(1, 12)) + 1)
        p = maximal_lottery(M)
        worst = max(worst, abs(triples(M, p) - np.outer(p, p) * M).max())
    print("   at the maximal lottery, flow less sum over triples, largest error:", worst)

    worst = 0
    for _ in range(300):
        m = rng.integers(3, 7)
        M = margins(m, int(rng.integers(2, 20)))
        p = rng.dirichlet(np.ones(m))
        g = M @ p
        c = M - g[:, None] + g[None, :]
        first = (p @ c)[None, :] - c    # gain of the first player from a draw from p, at (i, j)
        second = (p @ c)[:, None] - c.T  # gain of the second, who is paid c(j, i)
        worst = max(worst, abs(c @ p).max(), abs(c + c.T).max(), abs(first + second).max(),
                    abs(p @ channel(c, p) - p).max())
    print("6. the part that goes around, from p: paid zero against p, skew, harmonic with the")
    print("   weights p, and its channel leaves p in place; largest error:", worst)

    def cross(M, p, q):
        return (np.outer(p, q) + np.outer(q, p)) * M

    M = np.zeros((4, 4))
    for i in range(4):
        M[i, (i + 1) % 4] = 1
        M[(i + 1) % 4, i] = -1
    p, q = np.array([0.5, 0, 0.5, 0]), np.array([0, 0.5, 0, 0.5])
    print("5. cycle of four with tied diagonals: Mp", M @ p, "Mq", M @ q)
    print("   cross flow\n", cross(M, p, q))
    G = np.zeros((4, 4))
    for x, y, v in ((1, 0, 4), (2, 0, 4), (2, 1, 4), (0, 3, 2), (3, 1, 2), (3, 2, 4)):
        G[x, y], G[y, x] = v, -v
    M = G / 20
    p, q = np.array([0.4, 0, 0.2, 0.4]), np.array([0.25, 0.25, 0, 0.5])
    J = cross(M, p, q)
    print("   20 voters: Mp", M @ p, "Mq", M @ q, "; cross flow times 100\n", 100 * J)
    print("   in less out at each candidate:", J.sum(0))


if __name__ == "__main__":
    main()
    several()
