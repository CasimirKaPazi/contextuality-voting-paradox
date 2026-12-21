"""How much has to be let go (notes/alignment/how-much-to-let-go.md).

1. Proposition 1: random loops without section, any steps; a whole with limits u exists iff
   sum(u) >= 1 (linear program over the sets of claims that can hold together).
2. Proposition 2: claims that exclude each other; the smallest equal limit is 1 - 1/n.
3. Proposition 3: yes-or-no loops with lower and upper limits.
4. Proposition 4: misses that add up to a fixed number; entropies and the case of one uniform doubt.
5. Proposition 5: resting points of the game of offers for two and three, with and without refund.
6. Proposition 7: gains over the draw for proportional and for other weights.
7. Proposition 8: best replies from several starts against the maximum of the Nash product.
Run: python3 how_much_to_let_go.py   (numpy, scipy; under a minute)
"""
import itertools

import numpy as np
from scipy.optimize import brentq, linprog

random = np.random.default_rng(7)


def whole_exists(false_sets, lower, upper):
    """Is there a lottery over the rows of false_sets with lower <= chance of each claim <= upper?"""
    false_sets = np.array(false_sets, float)
    result = linprog(
        np.zeros(len(false_sets)),
        A_ub=np.vstack([false_sets.T, -false_sets.T]),
        b_ub=np.concatenate([upper, -np.asarray(lower)]),
        A_eq=np.ones((1, len(false_sets))), b_eq=[1], method="highs")
    return result.status == 0


def random_loop_without_section():
    """Random steps in which every value has a successor and a predecessor; its possible false sets."""
    while True:
        length, values = random.integers(2, 5), random.integers(2, 4)
        steps = [random.random((values, values)) < 0.45 for _ in range(length)]
        if not all(step.any(0).all() and step.any(1).all() for step in steps):
            continue
        false_sets = {
            tuple(int(not steps[i][x[i], x[(i + 1) % length]]) for i in range(length))
            for x in itertools.product(range(values), repeat=length)}
        if (0,) * length not in false_sets:
            return length, sorted(false_sets)


def check_limits():
    wrong = cases = 0
    for _ in range(400):
        length, false_sets = random_loop_without_section()
        for _ in range(5):
            upper = random.uniform(0, 1, length)
            upper = np.minimum(1, upper / upper.sum() * random.uniform(0.8, 1.2))
            if abs(upper.sum() - 1) < 1e-6:
                continue
            cases += 1
            wrong += whole_exists(false_sets, np.zeros(length), upper) != (upper.sum() >= 1)
    print(f"1. loops with limits: {cases} cases, {wrong} against the condition")


def check_exclusive_claims():
    for count in (2, 3, 4, 5):
        false_sets = 1 - np.eye(count)
        below = whole_exists(false_sets, np.zeros(count), np.full(count, 1 - 1 / count - 1e-3))
        at = whole_exists(false_sets, np.zeros(count), np.full(count, 1 - 1 / count + 1e-9))
        print(f"2. {count} exclusive claims: whole just below 1 - 1/n {below}, at 1 - 1/n {at}")
    pair_sums_hold = whole_exists(1 - np.eye(3), np.zeros(3), np.full(3, 0.5))
    print(f"   three exclusive claims with limits 1/2: whole {pair_sums_hold}")


def check_yes_or_no():
    wrong = cases = possible = 0
    for _ in range(1500):
        length = random.integers(2, 6)
        lower = random.uniform(0, 0.5, length) * random.integers(0, 2, length)
        spread = random.random(length) * random.integers(0, 2, length) * random.random()
        upper = lower + (1 - lower) * spread
        if abs(upper.sum() - 1) < 1e-6:
            continue
        odd_sets = [e for e in itertools.product((0, 1), repeat=length) if sum(e) % 2]
        found = whole_exists(odd_sets, lower, upper)
        cases, possible = cases + 1, possible + found
        wrong += found != (upper.sum() >= 1)
    print(f"3. yes or no: {cases} cases, {possible} with a whole, {wrong} against the condition")


def entropy(chances):
    chances = np.asarray(chances)[np.asarray(chances) > 0]
    return -(chances * np.log(chances)).sum()


def check_mutual_doubt():
    wrong = cases = 0
    for values, length in itertools.product((2, 3, 4), (2, 3, 4)):
        misses = np.array([e for e in itertools.product(range(values), repeat=length)
                           if sum(e) % values == 1])
        for _ in range(300):
            law = random.dirichlet(np.full(len(misses), 0.15))
            entropies = np.array([
                entropy([law[misses[:, i] == v].sum() for v in range(values)])
                for i in range(length)])
            cases += 1
            wrong += (2 * entropies > entropies.sum() + 1e-9).any()
    print(f"4. entropies: {cases} cases, {wrong} against the bound")
    for values in (2, 3, 4, 5):
        misses = np.array([e for e in itertools.product(range(values), repeat=3)
                           if sum(e) % values == 1])
        result = linprog((misses[:, 1:] != 0).sum(1),
                         A_eq=[misses[:, 0] == v for v in range(values)],
                         b_eq=np.full(values, 1 / values))
        print(f"   {values} values, one uniform doubt: the others give up {result.fun:.4f}")


def price(doubt):
    return -np.log(1 - doubt)


def check_resting_points():
    parts = 12  # doubts in twelfths, from 0 to 1/2
    for count, refund in itertools.product((2, 3), (True, False)):
        def payoff(i, offers):
            cost = price(offers[i] / parts)
            if sum(offers) >= parts:
                return 1 - cost
            return 0 if refund else -cost
        agree = fail = 0
        for offers in itertools.product(range(parts // 2 + 1), repeat=count):
            at_rest = all(
                payoff(i, offers) >= payoff(i, offers[:i] + (other,) + offers[i + 1:]) - 1e-12
                for i in range(count) for other in range(parts // 2 + 1))
            agree += at_rest and sum(offers) >= parts
            fail += at_rest and sum(offers) < parts
        print(f"5. {count} participants, refund {refund}: at rest with agreement {agree}, without {fail}")


def largest_gain(weights):
    """Largest total gain over the draw if nobody may lose, for weights[participant, contradiction]."""
    count, contradictions = weights.shape
    own_loss = np.zeros((count, count * contradictions))
    for i in range(count):
        own_loss[i, i * contradictions:(i + 1) * contradictions] = weights[i]
    total = np.zeros((contradictions, count * contradictions))
    for l in range(contradictions):
        total[l, l::contradictions] = 1
    result = linprog(weights.ravel(), A_ub=own_loss, b_ub=weights.sum(1) / count,
                     A_eq=total, b_eq=np.ones(contradictions), bounds=(0, 1))
    return weights.sum() / count - result.fun


def check_trades():
    proportional = max(largest_gain(np.outer(random.uniform(0.2, 2, 3), random.uniform(0.2, 2, 3)))
                       for _ in range(200))
    other = min(largest_gain(random.uniform(0.2, 2, (3, 3))) for _ in range(500))
    print(f"6. largest gain with proportional weights {proportional:.1e}, least with others {other:.3f}")


def resting_offers(worth, width, start):
    """Damped best replies on a grid; success is logistic in the sum of the offers, around 1."""
    worth, offers = np.array(worth, float), np.array(start, float)
    most = np.minimum(0.5, 1 - np.exp(-worth))
    for _ in range(4000):
        before = offers.copy()
        for i in range(len(worth)):
            options = np.linspace(0, 1, 20001)[:-1] * most[i]
            sums = offers.sum() - offers[i] + options
            value = -np.logaddexp(0, -(sums - 1) / width) + np.log(worth[i] - price(options))
            offers[i] = (offers[i] + options[np.argmax(value)]) / 2
        if abs(offers - before).max() < 1e-7:
            break
    return offers


def nash_offers(worth, total):
    """Maximum of the product of the gains at a given sum of offers, each at most 1/2."""
    def replies(slope):
        return np.array([
            0 if 1 / b >= slope else min(0.5, brentq(
                lambda t: 1 / ((1 - t) * (b - price(t))) - slope, 0, (1 - np.exp(-b)) * (1 - 1e-12)))
            for b in worth])
    return replies(brentq(lambda slope: replies(slope).sum() - total, 1e-3, 1e7))


def check_unknown_need():
    for worth in ([1, 1, 1], [0.6, 1, 2], [0.3, 0.3, 0.3]):
        most = np.minimum(0.5, 1 - np.exp(-np.array(worth)))
        for width in (0.1, 0.02):
            ends = np.array([resting_offers(worth, width, random.random(3) * most) for _ in range(6)])
            offers = ends.mean(0)
            gap = abs(offers - nash_offers(worth, offers.sum())).max()
            print(f"7. worth {worth}, width {width}: {offers.round(3)}, "
                  f"spread over starts {np.ptp(ends, axis=0).max():.4f}, distance to Nash {gap:.4f}")
        if most.sum() >= 1:
            print(f"   Nash product at sum 1: {nash_offers(worth, 1).round(3)}")
        else:
            print(f"   most they would give together: {most.sum():.3f}")


if __name__ == "__main__":
    check_limits()
    check_exclusive_claims()
    check_yes_or_no()
    check_mutual_doubt()
    check_resting_points()
    check_trades()
    check_unknown_need()
