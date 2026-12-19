"""A process without a fixed end (notes/alignment/process-without-end.md).

Part 1. The rule of weights: at stage t every action a has the weight
        exp(eta * what a would have earned so far), and the lottery of the
        stage is proportional to the weights.  For payoffs in [0, 1] and
        eta = sqrt(8 ln m / T):  sum_t <p_t, u_t>  >=  max_a sum_t u_t(a)
        - sqrt(T ln m / 2), for every sequence of payoffs, also one chosen
        at each stage with the lottery of that stage in view.  Checked on
        random sequences, on sequences at the corners (payoffs 0 or 1),
        and against opponents who see the lottery and answer what is worst
        for it, with several ways of breaking ties.
Part 2. Matching pennies against an opponent who can run the rule.  A rule
        without draws is predicted at every stage and earns nothing.  The
        rule of weights, with draws the opponent does not see, keeps the
        mean near 1/2; a predictor that is right at the share rho of the
        stages holds the total to (1 - rho) T.
Part 3. The game of margins.  Polls that follow the rule of weights against
        themselves: the mean of the first T polls is beaten by no candidate
        by more than sqrt(2 ln m / T).  Random electorates of 3 to 7
        candidates, and tournaments with strong components of four and
        more; the leader rule with memory (the best reply to the mean of
        the earlier polls) beside it.
Part 4. Stages that are not the same decision: at stage t the action
        t mod m earns 1 and the others 0.  The floor of every stage is 1;
        every single action earns 1/m, and so does the rule of weights.
Part 5. Without draws: the opponent in matching pennies follows one of a
        list of rules that look back up to three stages; a strategist who
        can run the whole list loses at most k - 1 stages, k the place of
        the opponent's rule.
"""
import math
import random
import numpy as np


def weights_rule(U, eta):
    z = eta * (U - U.max())
    w = np.exp(z)
    return w / w.sum()


def run(payoff_of, m, T, eta):
    """payoff_of(t, p) -> payoff vector of stage t, chosen with the lottery p in view"""
    U = np.zeros(m); got = 0.0
    for t in range(T):
        p = weights_rule(U, eta)
        u = payoff_of(t, p)
        got += float(p @ u)
        U += u
    return got, U.max()


def part1():
    rng = np.random.default_rng(5)
    worst = -1.0; cases = 0
    for m in (2, 3, 5, 10):
        for T in (10, 100, 1000):
            eta = math.sqrt(8 * math.log(m) / T)
            bound = math.sqrt(T * math.log(m) / 2)
            advs = []
            for _ in range(20):                                   # random payoffs
                seq = rng.random((T, m)); advs.append(lambda t, p, s=seq: s[t])
            for _ in range(20):                                   # corners
                seq = (rng.random((T, m)) < rng.random()).astype(float); advs.append(lambda t, p, s=seq: s[t])
            # answers that see the lottery: nothing to the likeliest action(s), 1 to the others
            advs.append(lambda t, p: (p < p.max() - 1e-12).astype(float))
            advs.append(lambda t, p: (np.arange(len(p)) != int(np.argmax(p))).astype(float))
            advs.append(lambda t, p: (np.arange(len(p)) != len(p) - 1 - int(np.argmax(p[::-1]))).astype(float))
            # 1 to the least likely action only; and the two turned around every stage
            advs.append(lambda t, p: (np.arange(len(p)) == int(np.argmin(p))).astype(float))
            advs.append(lambda t, p: (np.arange(len(p)) == t % len(p)).astype(float))
            advs.append(lambda t, p: (np.arange(len(p)) == (t // 7) % len(p)).astype(float))
            for adv in advs:
                got, best = run(adv, m, T, eta)
                gap = (best - got) / bound
                assert gap <= 1 + 1e-9, (m, T, gap)
                worst = max(worst, gap); cases += 1
    print(f"part 1: {cases} sequences; the largest share of the bound sqrt(T ln m / 2) used in them was {worst:.3f}")


def part2(T=4000):
    # the strategist wins 1 when its side differs from the opponent's guess
    # a rule without draws: the side with the larger weight (ties: the first)
    U = np.zeros(2); det = 0.0
    for t in range(T):
        a = int(np.argmax(U))
        guess = a                                   # the opponent runs the rule
        u = (np.arange(2) != guess).astype(float)
        det += u[a]; U += u
    rng = random.Random(11)
    eta = math.sqrt(8 * math.log(2) / T)
    U = np.zeros(2); drawn = 0.0; mean = 0.0
    for t in range(T):
        p = weights_rule(U, eta)
        guess = int(np.argmax(p))                   # the opponent sees the lottery and not the draw
        u = (np.arange(2) != guess).astype(float)
        a = 0 if rng.random() < p[0] else 1
        drawn += u[a]; mean += float(p @ u); U += u
    print(f"part 2: {T} stages of matching pennies against an opponent who runs the rule: without draws {det / T:.3f} per stage; "
          f"with the rule of weights {mean / T:.3f} in the mean and {drawn / T:.3f} as drawn (floor 1/2, bound {math.sqrt(math.log(2) / (2 * T)):.3f})")
    for rho in (0.5, 0.75, 1.0):
        print(f"        a predictor right at the share {rho} of the stages holds the mean to {1 - rho}")


def margins_random(rng, m):
    n = 2 * rng.integers(2, 15) + 1
    M = np.zeros((m, m))
    for _ in range(n):
        r = rng.permutation(m)
        pos = np.empty(m, int); pos[r] = np.arange(m)
        M += np.sign(pos[None, :] - pos[:, None])
    return M / n                                    # M[a, b]: margin of a over b


def margins_cyclic(m, rng):
    """a tournament in one strong component: a beats the next (m - 1) // 2 in a circle, margins at random levels"""
    M = np.zeros((m, m))
    for a in range(m):
        for k in range(1, (m - 1) // 2 + 1):
            b = (a + k) % m
            v = rng.choice([0.02, 0.3, 1.0])
            M[a, b], M[b, a] = v, -v
    return M


def part3():
    rng = np.random.default_rng(2)
    worst = 0.0; cases = 0; fp_above = 0
    for T in (100, 1000, 10000):
        for trial in range(40):
            m = int(rng.integers(3, 8))
            M = margins_random(rng, m) if trial % 2 else margins_cyclic(m if m % 2 else m + 1, rng)
            m = len(M)
            eta = math.sqrt(8 * math.log(m) / T) / 2          # payoffs in [-1, 1]
            U = np.zeros(m); mean = np.zeros(m)
            for t in range(T):
                p = weights_rule(U, eta)
                mean += p / T
                U += M @ p
            eps = float((M @ mean).max())
            bound = math.sqrt(2 * math.log(m) / T)
            assert eps <= bound + 1e-9
            worst = max(worst, eps / bound); cases += 1
            # the leader rule with memory: the best reply to the mean of the earlier polls
            cnt = np.zeros(m); cnt[0] = 1
            for t in range(1, T):
                cnt[int(np.argmax(M @ cnt))] += 1
            fp_above += float((M @ (cnt / T)).max()) > bound
    print(f"part 3: {cases} electorates and tournaments: the mean of the polls is beaten by at most the bound sqrt(2 ln m / T) in all; "
          f"the largest share of the bound was {worst:.3f}; the leader rule with memory was above the bound in {fp_above} of them")


def part4(T=6000):
    out = []
    for m in (2, 3, 5):
        eta = math.sqrt(8 * math.log(m) / T)
        got, best = run(lambda t, p, m=m: (np.arange(m) == t % m).astype(float), m, T, eta)
        assert abs(best - T / m) <= 1 and got <= T / m + 1 and got >= best - math.sqrt(T * math.log(m) / 2)
        out.append(f"m = {m}: {got / T:.3f} (1/m = {1 / m:.3f})")
    print("part 4: the action t mod m earns 1, the floor of every stage is 1; the rule of weights earns per stage " + "; ".join(out))


def part5(T=200, lists=300, size=12):
    rng = random.Random(3)
    most = 0; full = 0
    for _ in range(lists):
        # a rule: a table from the last three stages (both sides) to a guess, with a guess for shorter histories
        rules = [({}, rng.randrange(2), random.Random(rng.random())) for _ in range(size)]

        def give(rule, hist):
            table, first, r = rule
            if len(hist) < 3:
                return first
            key = tuple(hist[-3:])
            if key not in table:
                table[key] = r.randrange(2)
            return table[key]
        k = rng.randrange(1, size + 1)                   # the place of the opponent's rule, counted from 1
        alive = list(range(1, size + 1)); hist = []; lost = 0
        for t in range(T):
            guess = give(rules[k - 1], hist)             # the opponent guesses the strategist's side
            forecast = give(rules[alive[0] - 1], hist)   # the strategist runs the first rule not yet struck
            a = 1 - forecast                             # and takes the other side
            lost += a == guess
            alive = [j for j in alive if give(rules[j - 1], hist) == guess]
            hist.append((a, guess))
        assert k in alive and lost <= k - 1
        most = max(most, lost); full += lost == k - 1
    print(f"part 5: {lists} lists of {size} rules without draws, {T} stages: the strategist who runs the list lost at most k - 1 stages in all "
          f"(most lost: {most}; exactly k - 1 in {full} lists)")


if __name__ == "__main__":
    part1(); part2(); part3(); part4(); part5()
