"""What amplitudes hold on a loop of three contexts with unsharp questions (What Amplitudes Hold).

A question of sharpness eta on a two-level system has the effects (1 +- eta n.s)/2, n a unit vector of
the ball of states: a disc for real amplitudes, a ball of dimension three for complex and of dimension
five for quaternionic ones. A joint measurement of two questions with vectors a, b has the four effects
((1 + xy Z) + (x a + y b + xy g).s)/4, x, y = +-1, which are positive when |x a + y b + xy g| <= 1 + xy Z.

1. One question read twice: the largest chance that the two readings differ, by optimisation and by
   matrices, against 1 - eta^2; with g along n (everything commutes) against 1 - eta.
2. Three questions in a triangle, each pair read jointly: the largest mean chance of different answers,
   over the axes, the state and the joint measurements, for the three kinds of amplitudes, against
   1 - eta^2/3 (one question asked three times, once negated), the value for three axes at 120 degrees
   with the state at right angles to them, and 1 - eta/3 (noise alone).
3. The models of 2: the noncontextual fraction and the loss in nats.
Run: python3 unsharp_readings.py   (numpy, scipy; about two minutes)
"""
import itertools
import math
import numpy as np
from scipy.optimize import linprog, minimize

rng = np.random.default_rng(5)
PAIRS = [(0, 1), (1, 2), (2, 0)]


def slack(a, b, Z, g):
    return [1 + Z - np.linalg.norm(a + b + g), 1 + Z - np.linalg.norm(-a - b + g),
            1 - Z - np.linalg.norm(a - b - g), 1 - Z - np.linalg.norm(-a + b - g)]


# 1. one question twice
print("1. one question read twice: largest chance of different readings")
sx = np.array([[0, 1], [1, 0]]); sz = np.array([[1, 0], [0, -1]]); I2 = np.eye(2)
for eta in (0.0, 0.3, 0.6, 0.9, 1.0):
    n = np.array([1.0, 0, 0])
    res = []
    for commuting in (False, True):
        best = 0
        for _ in range(20):
            def unpack(p):
                g = p[1] * n if commuting else p[1:4]
                r = p[4:7] / max(1, np.linalg.norm(p[4:7]))
                return p[0], g, r
            obj = lambda p: -0.5 * (1 - unpack(p)[0] - unpack(p)[1] @ unpack(p)[2])
            con = {"type": "ineq", "fun": lambda p: np.array(slack(eta * n, eta * n, unpack(p)[0], unpack(p)[1]))}
            s = minimize(obj, rng.normal(size=7) * 0.3, constraints=[con], method="SLSQP", options={"maxiter": 500, "ftol": 1e-13})
            if min(con["fun"](s.x)) > -1e-7:
                best = max(best, -s.fun)
        res.append(best)
    # by matrices: D = c |psi><psi| with psi an equal superposition of the two answers
    c = (1 - eta ** 2) / 2
    psi = np.array([1, 1]) / math.sqrt(2)
    D = c * np.outer(psi, psi)
    ok = all(np.linalg.eigvalsh((I2 + s * eta * sz) / 2 - D).min() > -1e-12 for s in (1, -1))
    print(f"   eta {eta}: {res[0]:.5f} against 1 - eta^2 = {1 - eta ** 2:.5f} (construction valid: {ok}); "
          f"commuting {res[1]:.5f} against 1 - eta = {1 - eta:.5f}")


# 2. the triangle
def triangle(eta, D, tries):
    N = 4 * D + 3 * (1 + D)
    def unpack(p):
        return p[:3 * D].reshape(3, D), p[3 * D:4 * D], p[4 * D:].reshape(3, 1 + D)
    def obj(p):
        n, r, q = unpack(p)
        return -np.mean([0.5 * (1 - q[k, 0] - q[k, 1:] @ r) for k in range(3)])
    def c(p):
        n, r, q = unpack(p)
        return np.array(sum((slack(eta * n[i], eta * n[j], q[k, 0], q[k, 1:]) for k, (i, j) in enumerate(PAIRS)), []))
    cons = [{"type": "eq", "fun": lambda p: (unpack(p)[0] ** 2).sum(1) - 1},
            {"type": "ineq", "fun": lambda p: 1 - (unpack(p)[1] ** 2).sum()}, {"type": "ineq", "fun": c}]
    best = 0
    for _ in range(tries):
        p0 = rng.normal(size=N); p0[4 * D:] *= 0.1
        s = minimize(obj, p0, constraints=cons, method="SLSQP", options={"maxiter": 800, "ftol": 1e-13})
        if c(s.x).min() > -1e-7 and abs((unpack(s.x)[0] ** 2).sum(1) - 1).max() < 1e-7:
            best = max(best, -s.fun)
    return best


def trine(eta):
    A = 1 - eta ** 2 / 2
    return 1 - 0.5 * (A - math.sqrt(A * A - eta ** 2)) if A >= eta else float("nan")


print("2. triangle: largest mean chance of different answers")
print("   eta    real    complex quatern.  1-eta^2/3  120 degrees  1-eta/3")
for eta in (0.1, 0.3, 0.5, 0.55, 0.6, 0.7, 0.9):
    v = [triangle(eta, D, 25) for D in (2, 3, 5)]
    print(f"   {eta:<5} {v[0]:.5f} {v[1]:.5f} {v[2]:.5f}  {1 - eta ** 2 / 3:.5f}    {trine(eta):.5f}      {1 - eta / 3:.5f}")
lo, hi = 0.5, 0.6
for _ in range(60):
    mid = (lo + hi) / 2
    lo, hi = (mid, hi) if trine(mid) > 1 - mid ** 2 / 3 else (lo, mid)
print(f"   the axes at 120 degrees give more than 1 - eta^2/3 below eta = {lo:.4f}")

# 3. fraction and loss of the models
S = list(itertools.product(range(2), repeat=3))
A = np.zeros((12, 8))
for j, s in enumerate(S):
    for i, (a, b) in enumerate(PAIRS):
        A[i * 4 + s[a] * 2 + s[b], j] = 1


def model(ps):
    return np.concatenate([[(1 - p) / 2, p / 2, p / 2, (1 - p) / 2] for p in ps])


def fraction(e):
    return -linprog(-np.ones(8), A_ub=A, b_ub=e, bounds=(0, None), method="highs").fun


def loss(e):
    p = np.full(8, 1 / 8)
    on = e > 0
    for _ in range(200000):
        q = A @ p
        g = A[on].T @ (e[on] / q[on]) / 3
        if g.max() < 1 + 1e-12:
            break
        p = p * g
    q = A @ p
    return float(np.sum(e[on] * np.log(e[on] / q[on])) / 3)


print("3. the models: noncontextual fraction and loss per context in nats (log 3/2 = %.5f)" % math.log(1.5))
print("   eta    one question three times       axes at 120 degrees")
for eta in (0.0, 0.1, 0.3, 0.5, 0.7, 0.9, 1.0):
    e1 = model([1 - eta ** 2, 1, 1])
    line = f"   {eta:<5}  fraction {fraction(e1):.4f} (eta^2 = {eta ** 2:.4f}), loss {loss(e1):.5f}"
    t = trine(eta)
    if t == t:
        e2 = model([t, t, t])
        line += f"    fraction {fraction(e2):.4f}, loss {loss(e2):.5f}"
    print(line)
