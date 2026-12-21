"""Calling against a vote (notes/consent/calling-against-a-vote.md).

1. Propositions 1 and 2: the most a proposer keeps when all but k - 1 voters have to be contented,
   by a linear program for every set of voters, against its dual; group counts at the optimum.
2. Two blocs: the optimum against the closed form 1 - (1 - q)(1 - v)/w.
3. Proposition 3: one compromise (the k-th largest need) and options of one's own.
4. Proposition 4: three blocs in a cycle: who prefers the random ballot to the maximal lottery, and
   the largest total gain among lotteries that content all three.
5. Propositions 7 and 8: exceptions over levels; shares taken in steps in which everyone who does
   not lose gains strictly.
Run: python3 calls_against_a_vote.py   (numpy, scipy; under a minute)
"""
from itertools import combinations

import numpy as np
from scipy.optimize import linprog

random = np.random.default_rng(3)


def best(objective, utilities, claims):
    """Largest value of the objective over lotteries that give the voters (rows) their claims."""
    options = len(objective)
    result = linprog(-objective, A_ub=-utilities, b_ub=-claims,
                     A_eq=np.ones((1, options)), b_eq=[1], method="highs")
    return -result.fun, result.x


def best_by_prices(objective, utilities, claims):
    """The dual: the least W with objective + prices * (utilities - claims) <= W at every option."""
    voters, options = utilities.shape
    result = linprog(np.r_[np.zeros(voters), 1],
                     A_ub=np.c_[(utilities - claims[:, None]).T, -np.ones(options)],
                     b_ub=-objective, bounds=[(0, None)] * voters + [(None, None)], method="highs")
    return result.fun


def electorates(runs=150):
    worst_gap, group_failures, kept = 0, 0, {k: [] for k in range(1, 6)}
    for _ in range(runs):
        utilities = random.random((5, 4)) ** random.choice([0.3, 1, 3])
        utilities -= utilities.min(1, keepdims=True)
        utilities /= utilities.max(1, keepdims=True)
        ballot = np.bincount(utilities.argmax(1), minlength=4) / 5
        claims = utilities @ ballot
        # the proposer is the group behind the option with most first places
        x = ballot.argmax()
        objective = utilities[utilities.argmax(1) == x].mean(0)
        for k in range(1, 6):
            top = None
            for chosen in combinations(range(5), 6 - k):
                chosen = list(chosen)
                value, lottery = best(objective, utilities[chosen], claims[chosen])
                worst_gap = max(worst_gap, abs(value - best_by_prices(
                    objective, utilities[chosen], claims[chosen])))
                if top is None or value > top[0]:
                    top = value, lottery
            content = utilities @ top[1] >= claims - 1e-9
            for size in range(k, 6):
                for group in combinations(range(5), size):
                    group_failures += content[list(group)].sum() < size - k + 1
            kept[k].append(objective[x] - top[0])
            assert objective[x] - top[0] <= 1 - ballot[x] + 1e-9
    print("1. largest gap between optimum and prices", f"{worst_gap:.1e}",
          "| groups with too few contented", group_failures)
    print("   mean cost to the proposer for k = 1..5:", [round(float(np.mean(kept[k])), 3) for k in kept])


def two_blocs(runs=2000):
    gap = 0
    for _ in range(runs):
        q, v, w = random.uniform(0.5, 1), random.random(), random.random()
        if w < 1 - q or v + w <= 1:
            continue
        value, _ = best(np.array([1, 0, v]), np.array([[0, 1, w]]), np.array([1 - q]))
        gap = max(gap, abs(value - (1 - (1 - q) * (1 - v) / w)))
    print("2. two blocs, largest distance from the closed form", f"{gap:.1e}")


def compromises(runs=300):
    failures = 0
    for _ in range(runs):
        n = random.integers(3, 9)
        short, ahead = random.uniform(0.01, 1, n), random.uniform(0, 1, n)
        need = np.sort(short / (short + ahead))[::-1]
        for k in range(1, n + 1):
            for weight in (need[k - 1] + 1e-9, need[k - 1] - 1e-9):
                callers = ((1 - weight) * -short + weight * ahead < 0).sum()
                failures += (callers < k) != (weight > need[k - 1])
    own = 0
    voters, outsiders = 10, 4
    for k in range(1, outsiders + 2):
        chosen = outsiders - k + 1
        utilities = np.c_[np.zeros(outsiders), np.eye(outsiders)][:chosen]
        value, _ = best(np.r_[1, np.zeros(outsiders)], utilities, np.full(chosen, 1 / voters)) \
            if chosen else (1, None)
        own = max(own, abs(value - (1 - chosen / voters)))
    print("3. one compromise, failures", failures, "| options of one's own, largest distance", f"{own:.1e}")


def cycles(runs=4000):
    callers, majority, gain = {}, 0, 0
    for run in range(runs):
        share = random.dirichlet([1, 1, 1])
        if share.max() >= 0.5:
            continue
        m, n, l = random.random(3) ** random.choice([0.02, 0.2, 1, 5, 50])
        utilities = np.array([[1, m, 0], [0, 1, n], [l, 0, 1]])
        maximal = np.array([1 - 2 * share[2], 1 - 2 * share[0], 1 - 2 * share[1]])
        below = utilities @ maximal < utilities @ share
        callers[int(below.sum())] = callers.get(int(below.sum()), 0) + 1
        if run % 8 == 0:
            value, _ = best(utilities.sum(0), utilities, utilities @ share)
            gain = max(gain, value - utilities.sum(0) @ share)
    print("4. cycles by number of blocs that prefer the random ballot to the maximal lottery", callers,
          "| largest total gain when all three are contented", f"{gain:.1e}")


def taken_in_steps(voters=21, k=3, left=1e-4, growth=1.01):
    shares = np.full(voters, 1 / voters)
    steps = 0
    for start in range(1, voters, k - 1):
        new = shares * growth
        new[start:start + k - 1] = left
        new[0] = 1 - new[1:].sum()
        assert (new < shares).sum() < k and (new[:start] > shares[:start]).all()
        shares, steps = new, steps + 1
    print("5. ", voters, "voters, threshold", k, "| steps", steps, "| voter 0 ends with", round(shares[0], 4))
    y = [np.full(10, 0.1)]
    for victims in ([1, 2], [3]):
        z = y[-1].copy(); z[0] += z[victims].sum(); z[victims] = 0; y.append(z)
    print("   two levels with thresholds 3 and 2: voters below the first fall-back", int((y[2] < y[0]).sum()))


electorates()
two_blocs()
compromises()
cycles()
taken_in_steps()
