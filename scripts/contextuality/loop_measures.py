"""Numbers on loops (Where the Fixed Point Goes, Section 2b; Agreement between Views, Section 7a).

Loop of n contexts, k values, each context a pair of neighbouring variables. Loss = the least mean,
over the contexts, of the divergence (bits) of the given model from the marginals of one
distribution over global assignments.
  1. turn loops (every step but one "equals", the last the turn by one place): the loss against
     log2(n/(n-1)), log2 k, the noncontextual fraction, the quadratic loss, and the whole obtained by
     adding log-coordinates of softened views;
  2. the majority cycle as three certain statements about rankings;
  3. random models: loss <= (1 - noncontextual fraction) log2(n/(n-1)); the mixture of paths cut at
     a random context stays within log2(n/(n-1));
  4. count: the signed number of faces of the simplex left in place by a permutation is 1.
Run: python3 loop_measures.py   (numpy, scipy; under a minute)
"""
import itertools
import math
import numpy as np
from scipy.optimize import linprog, nnls

rng = np.random.default_rng(7)


def matrix(n, k):
    """A[(context, x, y), assignment] = 1 if the assignment shows (x, y) there."""
    S = list(itertools.product(range(k), repeat=n))
    A = np.zeros((n * k * k, len(S)))
    for j, s in enumerate(S):
        for i in range(n):
            A[i * k * k + s[i] * k + s[(i + 1) % n], j] = 1
    return S, A


def mean_div(e, q, n):
    on = e > 0
    return float(np.sum(e[on] * np.log2(e[on] / q[on])) / n)


def loss(e, A, n, rounds=20000, tol=1e-9):
    """Minimise the mean divergence by the multiplicative (EM) iteration; returns value and lower bound."""
    p = np.full(A.shape[1], 1 / A.shape[1])
    on = e > 0
    for _ in range(rounds):
        q = A @ p
        g = A[on].T @ (e[on] / q[on]) / n
        if math.log2(g.max()) < tol:
            break
        p = p * g
    return mean_div(e, A @ p, n), math.log2(max(g.max(), 1)), p


def ncf(e, A):
    r = linprog(-np.ones(A.shape[1]), A_ub=A, b_ub=e, bounds=(0, None), method="highs")
    return -r.fun


def quadratic(e, A, n):
    big = 1e4
    M = np.vstack([A, big * np.ones(A.shape[1])])
    p, _ = nnls(M, np.append(e, big), maxiter=100000)
    return float(np.sum((A @ p - e) ** 2) / n)


def turn(n, k, h=1):
    e = np.zeros((n, k, k))
    for i in range(n):
        for x in range(k):
            e[i, x, (x + (h if i == n - 1 else 0)) % k] = 1 / k
    return e


def added(e, n, k, S, eps=1e-5):
    soft = np.where(e > 0, 1 - eps, eps)
    w = np.array([math.prod(soft[i, s[i], s[(i + 1) % n]] for i in range(n)) for s in S])
    return w / w.sum()


def random_model(n, k):
    """A random circulation: mixture of random closed walks of one or more turns."""
    e = np.zeros((n, k, k))
    for w in rng.dirichlet(np.ones(4)):
        t = int(rng.integers(1, k + 1))
        walk = rng.integers(k, size=n * t)
        for j in range(n * t):
            e[j % n, walk[j], walk[(j + 1) % (n * t)]] += w / t
    return e


def cut_paths(e, n, k, S):
    """Mean over the cut context of the Markov law that respects all other contexts."""
    p = np.zeros(len(S))
    for c in range(n):
        for j, s in enumerate(S):
            w = e[(c + 1) % n, s[(c + 1) % n]].sum()
            for d in range(1, n):
                i = (c + d) % n
                m = e[i, s[i]].sum()
                w = w * e[i, s[i], s[(i + 1) % n]] / m if m > 0 else 0
            p[j] += w / n
    return p


print("1. n contexts, turn of k places: loss, log2(n/(n-1)), log2 k, ncf, quadratic loss, loss of the added whole")
for n, k in [(3, 2), (4, 2), (5, 2), (3, 3), (3, 4), (3, 5), (4, 3)]:
    S, A = matrix(n, k)
    e = turn(n, k)
    f = e.ravel()
    L, gap, _ = loss(f, A, n)
    a = mean_div(f, A @ added(e, n, k, S), n)
    b = math.log2(n / (n - 1))
    assert abs(L - b) < 1e-5 and abs(a - b) < 1e-3 and ncf(f, A) < 1e-9
    print(f"   n={n} k={k}: {L:.4f} {b:.4f} {math.log2(k):.4f} {ncf(f, A):.2f} {quadratic(f, A, n):.5f} "
          f"(2/(n^2 k) = {2 / (n * n * k):.5f}) {a:.4f}")
print("   unit steps three times round m places (majority cycle of three):")
for m in (2, 3, 4, 5):
    S, A = matrix(3, m)
    e = np.zeros((3, m, m))
    for i in range(3):
        for x in range(m):
            e[i, x, (x - 1) % m] = 1 / m
    print(f"   m={m}: loss {loss(e.ravel(), A, 3)[0]:.4f}, rounds until it closes {m // math.gcd(3, m)}")

R = list(itertools.permutations("abc"))
B = np.array([[r.index(x) < r.index(y) for r in R] for x, y in ("ab", "bc", "ca")], float)
p = np.full(6, 1 / 6)
for _ in range(3000):
    p = p * (B.T @ (1 / (B @ p)) / 3)
print("2. rankings nearest to 'a over b, b over c, c over a', each certain:",
      {"".join(r): round(float(x), 4) for r, x in zip(R, p) if x > 1e-6}, f"loss {-np.log2(B @ p).mean():.4f}")

worst = worst_cut = -9.0
N = 0
for n, k, trials in [(3, 2, 60), (4, 2, 40), (3, 3, 40)]:
    S, A = matrix(n, k)
    for _ in range(trials):
        e = random_model(n, k)
        f = e.ravel()
        b = math.log2(n / (n - 1))
        L, gap, _ = loss(f, A, n, 4000)
        worst = max(worst, L - gap - (1 - ncf(f, A)) * b)
        q = cut_paths(e, n, k, S)
        assert abs(q.sum() - 1) < 1e-9 and np.all(A @ q >= (n - 1) / n * f - 1e-9)
        worst_cut = max(worst_cut, mean_div(f, A @ q, n) - b)
        N += 1
assert worst < 1e-6 and worst_cut < 1e-9
print(f"3. {N} random models: loss minus (1 - ncf) log2(n/(n-1)) at most {worst:.1e}; cut paths within the bound")
S, A = matrix(3, 2)
for a in (1, .95, .9, .8, .7, 2 / 3):
    e = np.array([[[(1 - a) / 2, a / 2], [a / 2, (1 - a) / 2]]] * 3)
    L, _, _ = loss(e.ravel(), A, 3)
    print(f"   three contexts, opposite with probability {a:.3f}: loss {L:.4f}, (1 - ncf) log2(3/2) = "
          f"{(1 - ncf(e.ravel(), A)) * math.log2(1.5):.4f}")

for m in range(1, 7):
    for s in itertools.permutations(range(m)):
        total = 0
        for r in range(1, m + 1):
            for F in itertools.combinations(range(m), r):
                if {s[x] for x in F} == set(F):
                    img = [s[x] for x in F]
                    sign = (-1) ** sum(img[i] > img[j] for i in range(r) for j in range(i + 1, r))
                    total += (-1) ** (r - 1) * sign
        assert total == 1
print("4. every permutation of up to 6 values: signed count of the faces left in place is 1")
