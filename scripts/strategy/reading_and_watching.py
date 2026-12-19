"""Reading and watching (notes/alignment/reading-and-watching.md).

A weaker side W stakes x_t at stage t; the stronger side S honours (W + a x_t,
S + b x_t) or takes (W - x_t, S + c x_t), c > b > 0, a > 0.  After each stage
the process goes on with probability delta.  W is a watcher: it follows its
plan of stakes until it sees a take and stakes nothing afterwards.  A take is
seen d stages after it happened (d = 1: at once).

The stage game is played out for every stage at which S might first take, and
never; the totals are compared with the statements of the note.

Part 1. The floor: W loses at most d stakes, whatever S does.
Part 2. Stage by stage, in exact arithmetic: taking first at t is no better
        for S than never taking exactly when (c - b) x_t <= b * (the
        discounted stakes still to come).
Part 3. A known last stage: every best reply takes the last positive stake,
        and honouring throughout is a best reply only for stakes all zero.
        With the last stake as a price, S honours up to it exactly when at
        every earlier stage a take gains no more than the stakes to come,
        the last counted at c.
Part 4. Constant stakes and a long horizon: honoured exactly when
        delta^d >= 1 - b/c.
"""
import random
from fractions import Fraction


def play(x, delta, a, b, c, tau, d=1):
    """S takes from stage tau on while it can (tau = None: never); W stops staking d stages after the first take"""
    w = s = 0
    for t, xt in enumerate(x):
        p = delta ** t
        if tau is None or t < tau:
            w += p * a * xt; s += p * b * xt
        elif t < tau + d:
            w -= p * xt; s += p * c * xt
    return w, s


def part1(rng, cases=2000):
    for _ in range(cases):
        N = rng.randint(1, 12); d = rng.randint(1, 3)
        x = [rng.choice([0, rng.random(), 5 * rng.random()]) for _ in range(N)]
        delta = rng.random(); a = rng.random() * 2; b = rng.random(); c = b + rng.random() + 1e-3
        top = sum(sorted(x)[-d:])
        for tau in range(N):
            w, _ = play(x, delta, a, b, c, tau, d)
            assert w >= -top - 1e-12
    print(f"part 1: {cases} plans, every stage of a first take, a delay of 1 to 3 stages: W never lost more than its d largest stakes")


def part2(rng, cases=1500):
    """exact arithmetic; stage by stage: taking first at t is no better than never taking, exactly when the condition holds at t"""
    F = Fraction
    holds = fails = 0
    for _ in range(cases):
        N = rng.randint(2, 14)
        x = [F(rng.randint(0, 20), 10) for _ in range(N)]
        if rng.random() < 0.5:
            x = sorted(x) + [x[-1] if rng.random() < 0.5 else max(x)] * rng.randint(0, 25); N = len(x)   # stakes that grow, then stay
        delta = F(rng.choice([1, 5, 9, 19, rng.randint(1, 19)]), 20); b = F(rng.randint(1, 20), 10); c = b + F(rng.randint(1, 30), 10)
        never = play(x, delta, 1, b, c, None)[1]
        for t in range(N):
            better = play(x, delta, 1, b, c, t)[1] <= never
            cond = (c - b) * x[t] <= b * sum(delta ** (s - t) * x[s] for s in range(t + 1, N))
            assert better == cond
            holds += cond; fails += not cond
    print(f"part 2: {cases} plans, exact arithmetic: at every stage, taking first there is no better for S than never taking "
          f"exactly when (c - b) x_t <= b (discounted stakes to come); the condition held at {holds} stages and failed at {fails}")


def part3(rng, cases=3000):
    for _ in range(cases):
        N = rng.randint(1, 10)
        x = [rng.choice([0, rng.random()]) for _ in range(N)]
        delta = rng.random() * 0.98 + 0.01; b = rng.random() + 1e-3; c = b * (1 + rng.random()) + 1e-3
        vals = {tau: play(x, delta, 1, b, c, tau)[1] for tau in list(range(N)) + [None]}
        m = max(vals.values())
        if any(x):
            last = max(t for t in range(N) if x[t] > 0)
            # no best reply honours the last positive stake
            for tau, v in vals.items():
                if v >= m - 1e-12:
                    assert tau is not None and tau <= last
            assert vals[None] < m - 1e-15
    # the last stake as a price: any plan, exact arithmetic
    F = Fraction; ok = 0
    for _ in range(cases):
        N = rng.randint(1, 10); delta = F(rng.randint(1, 19), 20); b = F(rng.randint(1, 20), 10); c = b + F(rng.randint(1, 30), 10)
        plan = [F(rng.randint(1, 20), 10) for _ in range(N)] + [F(rng.randint(0, 80), 10)]
        vals = {tau: play(plan, delta, 1, b, c, tau)[1] for tau in range(N + 1)}
        honoured = all(vals[tau] <= vals[N] for tau in range(N))
        cond = all(c * plan[t] <= b * sum(delta ** (s - t) * plan[s] for s in range(t, N)) + delta ** (N - t) * c * plan[N] for t in range(N))
        assert honoured == cond
        ok += honoured
    print(f"part 3: {cases} plans with a known last stage: no best reply honours the last positive stake; "
          f"with the last stake as a price, S honours up to it exactly when at every earlier stage c x_t <= b (stakes from t to the last but one) + c (the last), discounted ({ok} of {cases} plans)")


def part4():
    N = 4000; rows = []
    for d in (1, 2, 4):
        for b, c in ((1.0, 1.5), (1.0, 3.0), (0.2, 1.0)):
            thr = (1 - b / c) ** (1 / d)
            for delta in (thr - 0.02, thr + 0.02):
                x = [1.0] * N
                never = play(x, delta, 1, b, c, None, d)[1]
                best = all(play(x, delta, 1, b, c, tau, d)[1] <= never + 1e-9 for tau in range(0, 50))
                assert best == (delta ** d >= 1 - b / c)
            rows.append(f"d={d}, b/c={b / c:.2f}: delta >= {thr:.3f}")
    print("part 4: constant stakes are honoured exactly when delta^d >= 1 - b/c; thresholds: " + "; ".join(rows))


if __name__ == "__main__":
    rng = random.Random(4)
    part1(rng); part2(rng); part3(rng); part4()
