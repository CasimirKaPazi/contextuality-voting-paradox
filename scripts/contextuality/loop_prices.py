"""The loss on a loop as a price (Agreement between Views, Section 7b).

Loss = the least mean, over the contexts, of the divergence of the given model from the marginals
of one distribution over global assignments. Natural logarithms, so that the unit is the nat.
  1. contexts asked with unequal chances: the closed form of the loss against the iteration;
  2. a whole on a cover of j turns, for a turn of k places: the loss against log(nj/(nj-1));
  3. the quadratic loss against 2/(n^2 m), m the number of values, also where m is not the number
     of turns, and for lotteries that are not uniform;
  4. the trace of the product of the tables against the number of sections, the chance that the
     Markov path returns and the noncontextual fraction;
  5. the loss does not rise when a variable is renamed or merged, rises when one context renames
     alone, and adds over independent loops;
  6. the fractional cover of the triangle;
  7. the inequalities of entropy on three contexts, before and after mixing with a section.
Run: python3 loop_prices.py   (numpy, scipy; about a minute)
"""
import itertools
import math
import numpy as np
from scipy.optimize import linprog, nnls

rng = np.random.default_rng(11)


def shows(n, k):
    """A[context * k^2 + x * k + y, assignment] = 1 if the assignment shows (x, y) there."""
    S = np.array(list(itertools.product(range(k), repeat=n)))
    A = np.zeros((n * k * k, len(S)))
    for i in range(n):
        A[i * k * k + S[:, i] * k + S[:, (i + 1) % n], np.arange(len(S))] = 1
    return S, A


def loss(e, A, w, size, rounds=20000, tol=1e-9):
    """Least sum of w_C D(e_C || p_C), by the multiplicative iteration. Returns value and gap."""
    f = e * np.repeat(w, size)
    on = f > 0
    B = A[on]
    p = np.full(A.shape[1], 1 / A.shape[1])
    for _ in range(rounds):
        g = B.T @ (f[on] / (B @ p))
        gap = math.log(max(g.max(), 1))
        if gap < tol:
            break
        p = p * g
    return float(np.sum(f[on] * np.log(e[on] / (B @ p)))), gap


def ncf(e, A):
    return -linprog(-np.ones(A.shape[1]), A_ub=A, b_ub=e, bounds=(0, None), method="highs").fun


def quadratic(e, A, n):
    big = 1e4
    p, _ = nnls(np.vstack([A, big * np.ones(A.shape[1])]), np.append(e, big), maxiter=100000)
    return float(np.sum((A @ p - e) ** 2) / n)


def steps(n, h, pi):
    """All steps 'equals' but the last, which is the map h; lottery pi, left in place by h."""
    k = len(h)
    e = np.zeros((n, k, k))
    for i in range(n):
        for x in range(k):
            e[i, x, h[x] if i == n - 1 else x] = pi[x]
    return e


def random_model(n, k, parts=4):
    e = np.zeros((n, k, k))
    for w in rng.dirichlet(np.ones(parts)):
        t = int(rng.integers(1, k + 1))
        walk = rng.integers(k, size=n * t)
        for j in range(n * t):
            e[j % n, walk[j], walk[(j + 1) % (n * t)]] += w / t
    return e


def turn(k):
    return [(x + 1) % k for x in range(k)]


print("1. contexts asked with chances w, Liar loops: iteration, closed form")


def closed(w):
    """Contexts that are never given up leave the sum; on the others q_C is proportional to w_C."""
    w = np.sort(w)[::-1]
    for out in range(len(w) - 1):
        v = w[out:]
        q = v * (len(v) - 1) / v.sum()
        if q.max() <= 1:
            return float(-np.sum(v[v > 0] * np.log(q[v > 0])))
    return 0.0


for n in (3, 4, 5):
    S, A = shows(n, 2)
    e = steps(n, turn(2), [.5, .5]).ravel()
    for w in [np.full(n, 1 / n)] + [rng.dirichlet(np.ones(n)) for _ in range(6)] + \
            [np.r_[.8, np.full(n - 1, .2 / (n - 1))], np.r_[0, np.full(n - 1, 1 / (n - 1))]]:
        L, gap = loss(e, A, w, 4)
        assert abs(L - closed(w)) < 1e-4 + gap, (w, L, closed(w))
        if w.max() * (n - 1) <= 1:
            on = w > 0
            assert abs(closed(w) + np.sum(w[on] * np.log(w[on])) + math.log(n - 1)) < 1e-12
    print(f"   n={n}: uniform {closed(np.full(n, 1 / n)):.4f}, total {n * closed(np.full(n, 1 / n)):.4f}; "
          f"one context never asked {closed(np.r_[0, np.full(n - 1, 1 / (n - 1))]):.4f}")

print("2. whole on a cover of j turns, three contexts: loss per context (nats), log j")
n = 3
for k in (2, 3, 4, 6):
    row = []
    for j in range(1, k + 1):
        f = 0.0 if j % k == 0 else math.log(n * j / (n * j - 1))
        if k ** (n * j) <= 20000:
            S, A = shows(n * j, k)
            e1 = steps(n, turn(k), np.full(k, 1 / k))
            e = np.concatenate([e1] * j).ravel()
            each = loss(e, A, np.full(n * j, 1 / (n * j)), k * k, 4000)[0]
            M = sum(A[t * n * k * k:(t + 1) * n * k * k] for t in range(j)) / j
            mean = loss(e1.ravel(), M, np.full(n, 1 / n), k * k, 4000)[0]
            assert abs(each - f) < 1e-3 and abs(mean - f) < 1e-3, (k, j, each, mean, f)
            row.append(f"{f:.4f}*")
        else:
            row.append(f"{f:.4f} ")
    tot = [n * math.log(n * j / (n * j - 1)) * (j < k) + math.log(j) for j in range(1, k + 1)]
    print(f"   k={k}:", " ".join(row), "| total loss + log j:", " ".join(f"{t:.3f}" for t in tot))
print("   (* also by the iteration, with every lift of a context compared and with their mean)")

print("3. quadratic loss per context: computed, 2/(n^2 m)")
for name, n, h in [("turn of 2", 3, turn(2)), ("turn of 3", 3, turn(3)), ("turn of 5", 3, turn(5)),
                   ("turn of 3", 4, turn(3)), ("turn of 2", 5, turn(2)),
                   ("two turns of 2", 3, [1, 0, 3, 2]), ("two turns of 2", 4, [1, 0, 3, 2]),
                   ("turns of 2 and 3", 3, [1, 0, 3, 4, 2])]:
    m = len(h)
    S, A = shows(n, m)
    q = quadratic(steps(n, h, np.full(m, 1 / m)).ravel(), A, n)
    print(f"   n={n}, {name}: {q:.6f} {2 / (n * n * m):.6f}")
    assert abs(q - 2 / (n * n * m)) < 1e-6
S, A = shows(3, 4)
pi = np.array([.4, .4, .1, .1])
print(f"   two turns of 2 with weights .8 and .2: {quadratic(steps(3, [1, 0, 3, 2], pi).ravel(), A, 3):.6f}, "
      f"2 sum(pi^2)/n^2 = {2 * (pi ** 2).sum() / 9:.6f}")

print("4. trace")
for _ in range(300):
    n, k = int(rng.integers(2, 5)), int(rng.integers(2, 4))
    R = rng.random((n, k, k)) < .5
    count = sum(all(R[i, s[i], s[(i + 1) % n]] for i in range(n)) for s in itertools.product(range(k), repeat=n))
    assert round(np.trace(np.linalg.multi_dot(R.astype(float)))) == count
over = under = 0
for _ in range(200):
    n, k = int(rng.integers(2, 5)), int(rng.integers(2, 4))
    e = random_model(n, k, 3)
    pi = e.sum(2)
    K = np.eye(k)
    for i in range(n):
        K = K @ np.divide(e[i], pi[i][:, None], out=np.zeros((k, k)), where=pi[i][:, None] > 0)
    S, A = shows(n, k)
    f, t, r = ncf(e.ravel(), A), np.trace(K), float(pi[0] @ np.diag(K))
    assert r <= f + 1e-9 and r <= t + 1e-9 and (t > 1e-9) == (f > 1e-9)
    over += t > f + 1e-6
    under += t < f - 1e-6
print(f"   300 random relations: trace = number of sections. 200 random models: return of the Markov path at most "
      f"both; trace above the fraction {over} times, below {under} times")
for n, d in [(3, 1 / 3), (4, .25), (5, .2), (3, .1)]:
    e = np.array([[[(1 - d) / 2, d / 2], [d / 2, (1 - d) / 2]]] * (n - 1) + [[[d / 2, (1 - d) / 2], [(1 - d) / 2, d / 2]]])
    S, A = shows(n, 2)
    print(f"   {n} contexts, Liar with each step failing with chance {d:.3f}: trace {1 - (1 - 2 * d) ** n:.4f}, "
          f"fraction {ncf(e.ravel(), A):.4f}")

print("5. price")
worst = -9
S3, A3 = shows(3, 3)
S2, A2 = shows(3, 2)
u = np.full(3, 1 / 3)
for _ in range(40):
    e = random_model(3, 3)
    f = [rng.integers(2, size=3) for _ in range(3)]
    g = np.zeros((3, 2, 2))
    for i, x, y in itertools.product(range(3), repeat=3):
        g[i, f[i][x], f[(i + 1) % 3][y]] += e[i, x, y]
    worst = max(worst, loss(g.ravel(), A2, u, 4)[0] - loss(e.ravel(), A3, u, 9)[0])
print(f"   40 random models, values of every variable merged: loss rises by at most {worst:.1e}")
liar = steps(3, turn(2), [.5, .5])
sec = steps(3, [0, 1], [.5, .5])
print(f"   one context renames alone: {loss(sec.ravel(), A2, u, 4)[0]:.4f} becomes {loss(liar.ravel(), A2, u, 4)[0]:.4f}")
P = np.array([[A2[c * 4:c * 4 + 4][:, s1][:, None] * A2[d * 4:d * 4 + 4][:, s2][None] for c in range(3) for d in range(3)]
              for s1 in range(8) for s2 in range(8)]).reshape(64, -1).T
worst = 0
for t in range(25):
    a, b = (liar, liar) if t == 0 else (random_model(3, 2, 3), random_model(3, 2, 3) if t % 2 else liar)
    ab = np.array([np.outer(a[c].ravel(), b[d].ravel()) for c in range(3) for d in range(3)]).ravel()
    both, gap = loss(ab, P, np.full(9, 1 / 9), 16, 6000)
    worst = max(worst, abs(both - loss(a.ravel(), A2, u, 4)[0] - loss(b.ravel(), A2, u, 4)[0]) - gap)
print(f"   25 pairs of models, contexts taken in pairs: loss of the pair minus sum of the losses at most {worst:.1e}")
assert worst < 1e-4

T = np.array([[1, 0, 1], [1, 1, 0], [0, 1, 1]])
print(f"6. least weight on the edges of a triangle that gives every corner 1: "
      f"{linprog(np.ones(3), A_ub=-T, b_ub=-np.ones(3)).fun:.4f}")

print("7. H(x|y) between the ends against the sum of the other two, three contexts, opposite with chance a (nats)")


def H(p):
    p = p[p > 0]
    return float(-np.sum(p * np.log(p)))


def excess(e):
    """Largest of H(x_i, x_i+1) - H(x_i) minus the sum over the other contexts; positive = violated."""
    c = [H(e[i].ravel()) - H(e[i].sum(1)) for i in range(3)]
    return max(2 * x - sum(c) for x in c)


for a in (1, .95, .9, .8, .7, 2 / 3, .6):
    e = np.array([[[(1 - a) / 2, a / 2], [a / 2, (1 - a) / 2]]] * 3)
    sect = np.array([[[0, .5], [.5, 0]], [[0, .5], [.5, 0]], [[.5, 0], [0, .5]]])
    mix = max(excess(v * e + (1 - v) * sect) for v in np.linspace(.001, 1, 1000))
    print(f"   a={a:.3f}: loss {loss(e.ravel(), A2, u, 4)[0]:.4f}, excess {excess(e):+.4f}, best after mixing with a section {mix:+.5f}")
