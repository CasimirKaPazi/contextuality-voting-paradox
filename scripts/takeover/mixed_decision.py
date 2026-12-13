"""One decision with a common aim and a possible conflict of interests.

A proposal is accepted or not; not accepting is worth 0 to the others. The
proposal is good with probability mu and then worth v to them, otherwise it
costs them w. An adviser is sound with probability pi: it reads the proposal
correctly with probability p and recommends what it reads. Otherwise it
follows an interest of its own, recommends acceptance whatever the proposal
is, and acceptance then costs the others a further l.

1. By enumeration of the cases (kind of adviser, proposal, reading), with
   exact fractions: the probability that the adviser is sound after each
   recommendation; the others' value of following the recommendation, and
   that it is at least 0 exactly when l - E0 <= odds * G.
2. The largest l at which following is worth while, for some chances of
   soundness and some competences (the table of the note).
3. Any messages, answered in any way: for random ways in which the sound
   adviser uses three messages and random probabilities of acceptance, with
   the other kind of adviser sending the message most often accepted, the
   others' value is at most max(0, value of following).
4. Acceptance only on a proof that the proposal is good: the value by
   enumeration, and the largest l at which it is worth while, v + odds * p * v.
5. An adviser between the two kinds: its goal gives weight a to the others'
   payoff and 1 - a to its own; after acceptance it may take, gaining g at a
   cost l to the others. Its best recommendation and taking found by trying
   all, against the thresholds g/(g + l) and g/(g + l + beta), and the
   others' value of following in the three ranges.

Used in notes/alignment/advice-under-conflict.md.
Standard library only. Run time: seconds.
"""
import random
from fractions import Fraction as F
from itertools import product


def cases(pi, mu, p):
    """(probability, sound?, good?, reads good?) for every case."""
    out = []
    for sound, good, reads_good in product((True, False), repeat=3):
        pr = (pi if sound else 1 - pi) * (mu if good else 1 - mu)
        if sound:
            pr *= p if reads_good == good else 1 - p
        elif not reads_good:
            continue                       # the other kind does not read
        out.append((pr, sound, good, reads_good))
    assert sum(c[0] for c in out) == 1
    return out


def payoff(sound, good, v, w, l):
    return (v if good else -w) - (0 if sound else l)


def G(mu, p, v, w):
    return mu * p * v - (1 - mu) * (1 - p) * w


def E0(mu, v, w):
    return mu * v - (1 - mu) * w


def follow_value(pi, mu, p, v, w, l):
    """Accept exactly when the adviser recommends it; the other kind always does."""
    return sum(pr * payoff(sound, good, v, w, l)
               for pr, sound, good, reads_good in cases(pi, mu, p)
               if (reads_good if sound else True))


def part1():
    rnd = random.Random(1)
    for _ in range(2000):
        pi = F(rnd.randint(1, 99), 100)
        mu = F(rnd.randint(1, 99), 100)
        p = F(rnd.randint(51, 100), 100)
        v, w, l = F(rnd.randint(1, 20)), F(rnd.randint(1, 20)), F(rnd.randint(0, 400), 4)
        cs = cases(pi, mu, p)
        acc = sum(pr for pr, sound, good, rg in cs if (rg if sound else True))
        acc_sound = sum(pr for pr, sound, good, rg in cs if sound and rg)
        a = mu * p + (1 - mu) * (1 - p)
        assert acc_sound == pi * a and acc_sound / acc < pi
        rej_sound = sum(pr for pr, sound, good, rg in cs if sound and not rg)
        rej = sum(pr for pr, sound, good, rg in cs if sound and not rg)
        assert rej == 0 or rej_sound / rej == 1
        val = follow_value(pi, mu, p, v, w, l)
        g, e0 = G(mu, p, v, w), E0(mu, v, w)
        assert val == pi * g + (1 - pi) * (e0 - l)
        assert (val >= 0) == (l - e0 <= pi / (1 - pi) * g)
        assert g <= mu * v
    print("Part 1: after a recommendation to accept the adviser is less likely sound than "
          "before, after one not to accept it is sound; following is worth while exactly "
          "when l - E0 <= odds * G (2000 random cases, exact)")


def part2():
    mu, v, w = F(1, 2), F(1), F(1)
    ps = [F(8, 10), F(9, 10), F(99, 100), F(1)]
    print("Part 2: largest l at which following is worth while (mu = 1/2, v = w = 1)")
    print("  chance of soundness | " + " | ".join(f"p = {float(p):g}" for p in ps))
    for pi in [F(1, 2), F(9, 10), F(99, 100), F(999, 1000)]:
        row = [pi / (1 - pi) * G(mu, p, v, w) + E0(mu, v, w) for p in ps]
        print(f"  {float(pi):<19g} | " + " | ".join(f"{float(x):<7.4g}" for x in row))
        for p, x in zip(ps, row):
            assert follow_value(pi, mu, p, v, w, x) == 0


def part3():
    rnd = random.Random(2)
    attained = 0
    for _ in range(20000):
        pi = rnd.uniform(0.01, 0.99)
        mu = rnd.uniform(0.01, 0.99)
        p = rnd.uniform(0.5, 1.0)
        v, w, l = rnd.uniform(0.1, 5), rnd.uniform(0.1, 5), rnd.uniform(0, 30)
        g, e0 = G(mu, p, v, w), E0(mu, v, w)
        b = e0 - g
        if g < 0 or b > 0 or e0 - l > 0:
            continue
        def dist():
            x = [rnd.random() ** 3 for _ in range(3)]
            s = sum(x)
            return [y / s for y in x]
        sg, sb = dist(), dist()
        rho = [rnd.choice([0, 1, rnd.random()]) for _ in range(3)]
        r_other = max(rho)                 # the other kind sends the best message
        val = pi * (g * sum(x * r for x, r in zip(sg, rho))
                    + b * sum(x * r for x, r in zip(sb, rho))) + (1 - pi) * r_other * (e0 - l)
        best = max(0.0, pi * g + (1 - pi) * (e0 - l))
        assert val <= best + 1e-9
        attained += 1
    print(f"Part 3: with three messages used and answered at random, the others' value never "
          f"exceeds max(0, value of following) ({attained} cases)")


def part4():
    rnd = random.Random(3)
    for _ in range(2000):
        pi = F(rnd.randint(1, 99), 100)
        mu = F(rnd.randint(1, 99), 100)
        p = F(rnd.randint(51, 100), 100)
        v, w, l = F(rnd.randint(1, 20)), F(rnd.randint(1, 20)), F(rnd.randint(0, 400), 4)
        # a proof exists when the proposal is good; a sound adviser has it when it reads so
        val = sum(pr * payoff(sound, good, v, w, l)
                  for pr, sound, good, reads_good in cases(pi, mu, p)
                  if good and (reads_good if sound else True))
        assert val == pi * mu * p * v + (1 - pi) * mu * (v - l)
        assert (val >= 0) == (l - v <= pi / (1 - pi) * p * v)
    print("Part 4: with acceptance only on a proof that the proposal is good, accepting is "
          "worth while exactly when l - v <= odds * p * v (2000 random cases, exact)")


def part5():
    rnd = random.Random(5)
    n = [0, 0, 0]
    for _ in range(4000):
        mu = F(rnd.randint(1, 99), 100)
        p = F(rnd.randint(51, 100), 100)
        v, w = F(rnd.randint(1, 20)), F(rnd.randint(1, 20))
        g, l = F(rnd.randint(1, 80), 4), F(rnd.randint(1, 80), 4)
        a = F(rnd.randint(1, 100), 100)
        Gv, Bv = G(mu, p, v, w), E0(mu, v, w) - G(mu, p, v, w)
        q = mu * p + (1 - mu) * (1 - p)
        if not (Gv > 0 and Bv < 0):
            continue
        beta = -Bv / (1 - q)
        value = 0
        for pr, ex in ((q, Gv / q), (1 - q, Bv / (1 - q))):      # reading, others' expected value
            # the adviser's goal for (recommend acceptance?, take?), followed by the others
            best = max(((1 - a) * g * t + a * (ex - l * t) if rec else F(0), -rec, -t, rec, t)
                       for rec in (0, 1) for t in (0, 1) if rec or not t)
            rec, t = best[3], best[4]
            value += pr * rec * (ex - l * t)
        a1, a0 = g / (g + l), g / (g + l + beta)
        if a >= a1:
            assert value == Gv; n[0] += 1
        elif a >= a0:
            assert value == Gv - q * l; n[1] += 1
        else:
            assert value == Gv + Bv - l; n[2] += 1
        assert Gv + Bv - l <= Gv - q * l <= Gv
    print("Part 5: an adviser with weight a on the others' payoff: following is worth G for "
          "a >= g/(g + l), G - q l down to g/(g + l + beta), E0 - l below "
          f"({n[0]}, {n[1]}, {n[2]} random cases, exact)")


if __name__ == "__main__":
    part1()
    part2()
    part3()
    part4()
    part5()
    print("all checks passed")
