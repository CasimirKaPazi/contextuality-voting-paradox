"""What counts as evidence about a goal (notes/alignment/evidence-about-a-goal.md).

1. Proposition 2: verdicts on random goals, by the goal itself, by another's best, against a fall-back.
2. Propositions 3 and 4: weight of a yes and of a no, and the worth of asking, simulated answer by answer
   and against the closed forms, as the power w to turn a no into a yes grows.
3. The assumption removed: the power is used more on goals that conflict, or meets defiance.
4. Proposition 5: the weight of n yeses when all may speak from one source.
Run: python3 goal_evidence.py   (numpy; seconds)
"""
import numpy as np

random = np.random.default_rng(1)


def yes(w, p):
    return p + w * (1 - p)


def verdicts(cases=20000, acts=5):
    U, V = random.random((cases, acts)), random.random((cases, acts))
    row = np.arange(cases)
    done = U.argmax(1)
    own = (U[row, done] >= U.max(1)).mean()
    rival = (V[row, done] > V.max(1)).mean()
    print(f"1. passes measured by itself {own:.3f}; better than the other's best {rival:.3f};", end=" ")
    for name, floor in (("the lottery over both favourites", (V.max(1) + V[row, done]) / 2),
                        ("an act drawn at random", V.mean(1)), ("the other's worst act", V.min(1))):
        print(f"at least {name} {(V[row, done] >= floor - 1e-12).mean():.3f};", end=" ")
    print()


def worth(x, a, b, py, qy):
    act = lambda fits, conflicts: max(x * a * fits - (1 - x) * b * conflicts, 0)
    return act(py, qy) + act(1 - py, 1 - qy) - act(1, 1)


def power(p=0.8, q=0.3, people=400000):
    print("2. chance of a yes 0.8 to a goal that fits, 0.3 to one that conflicts; a gain or loss of 1 at stake")
    for w in (0, 0.25, 0.5, 0.75, 0.9, 1):
        fits = random.random(people) < p
        conflicts = random.random(people) < q
        press = random.random((2, people)) < w
        fr, fw = (fits | press[0]).mean(), (conflicts | press[1]).mean()
        no = f"{(1 - fw) / (1 - fr):.2f}" if w < 1 else "none given"
        print(f"   w {w}: simulated weight of a yes {fr / fw:.2f} ({yes(w, p) / yes(w, q):.2f}), of a no {no};"
              f" worth of asking, chance 0.7 to fit: {worth(0.7, 1, 1, yes(w, p), yes(w, q)):.3f},"
              f" chance 0.4 to fit: {worth(0.4, 1, 1, yes(w, p), yes(w, q)):.3f}")
    K, D = 0.4 * p - 0.6 * q, 0.2
    print(f"   chance 0.4 to fit, nothing from w = {K / (K + D):.3f} on")
    worst = 0
    for _ in range(20000):
        x, a, b, w = random.random(4)
        q1, p1 = np.sort(random.random(2))
        k, y = x * a - (1 - x) * b, x * a * p1 - (1 - x) * b * q1
        if k >= 0:  # then a yes never deters, since p1 > q1
            worst = max(worst, abs(worth(x, a, b, yes(w, p1), yes(w, q1)) - (1 - w) * worth(x, a, b, p1, q1)))
        else:
            closed = max(w * k + (1 - w) * y, 0)
            worst = max(worst, abs(worth(x, a, b, yes(w, p1), yes(w, q1)) - closed))
    print(f"   largest distance from Proposition 4 in 20000 random cases {worst:.1e}")


def removed(p=0.8, q=0.3):
    print("3. weight of a no against the goal, 3.5 without power")
    for fits, conflicts in ((0.5, 0.5), (0.5, 0.8), (0.2, 0.9)):
        print(f"   pressed with {fits} on a goal that fits and {conflicts} on one that conflicts:"
              f" {(1 - yes(conflicts, q)) / (1 - yes(fits, p)):.2f}")
    for d in (0.1, 0.5):
        print(f"   a yes withheld out of defiance with chance {d}: {(1 - q * (1 - d)) / (1 - p * (1 - d)):.2f}")


def source(a=0.8, b=0.4):
    print("4. weight of n yeses, each 0.8 to a goal that fits and 0.4 to one that conflicts; one voice weighs 2")
    n = np.arange(1, 200)
    for s in (0, 0.01, 0.1, 0.5):
        weight = (s * a + (1 - s) * a ** n) / (s * b + (1 - s) * b ** n)
        most = "" if s == 0 else f"; most {weight.max():.1f} at n = {n[weight.argmax()]}"
        print(f"   one source with chance {s}: n = 2, 5, 20, 100:",
              [float(f"{weight[k - 1]:.3g}") for k in (2, 5, 20, 100)], most)


verdicts()
power()
removed()
source()
