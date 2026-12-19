"""The maximal lottery as a model of a loop (notes/loops/maximal-lottery-as-model.md).

For a lottery p over candidates, the channel G_p sends a candidate x to a draw y from p with
the probability that a voter drawn at random prefers y to x, and leaves x otherwise.

1. On random electorates the maximal lottery is left in place by its own channel, and its
   support is in one piece under the majority relation (Propositions 1 and 3).
2. For a cycle of three: the maximal lottery, the equal currents, and the lottery that the
   channel of the uniform lottery leaves in place, which is another one (Section 3).
3. Every sure candidate is left in place by its own channel (Proposition 1, the converse).
"""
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


if __name__ == "__main__":
    main()
