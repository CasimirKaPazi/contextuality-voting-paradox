"""Questions with a common aim: one judge deciding alone, or a shared rule.

Each judge is right independently with a known probability. The optimal rule
is a weighted majority with weights log(p / (1 - p)) (Nitzan and Paroush
1982). One judge deciding alone is optimal exactly when her weight exceeds
the sum of the others'.

1. Accuracy of an agent alone, of equal-weight majority and of the optimal
   rule, for an agent of competence c beside k overseers of competence rho.
2. The competence above which deciding alone is optimal.
3. Effective competence when the agent is sound with probability 1 - d
   (right with probability p) and has drifted with probability d (right with
   probability q), and cannot tell which from inside.

Used in notes/alignment/refusing-takeover.md, Section 3.
Standard library only. Run time: seconds.
"""
import itertools
import math


def logit(p):
    return math.log(p / (1 - p))


def accuracy(ps, weights):
    """Probability that the weighted majority is right; ties count half."""
    total = 0.0
    for right in itertools.product((1, 0), repeat=len(ps)):
        pr, s = 1.0, 0.0
        for r, p, w in zip(right, ps, weights):
            pr *= p if r else 1 - p
            s += w if r else -w
        total += pr * (1.0 if s > 0 else 0.5 if s == 0 else 0.0)
    return total


if __name__ == "__main__":
    print("1. c, k x rho: alone / majority / optimal / alone is optimal")
    for c, rho, k in ((0.8, 0.8, 2), (0.9, 0.8, 2), (0.95, 0.8, 2),
                      (0.99, 0.8, 2), (0.99, 0.8, 4), (0.999, 0.8, 4)):
        ps = [c] + [rho] * k
        print(f"   {c:<6} {k} x {rho}: {c:.4f}  "
              f"{accuracy(ps, [1] * (k + 1)):.4f}  "
              f"{accuracy(ps, [logit(p) for p in ps]):.4f}  "
              f"{logit(c) > k * logit(rho)}")
    print("2. deciding alone is optimal above")
    for rho, k in ((0.8, 2), (0.8, 4), (0.9, 4), (0.8, 10)):
        t = k * logit(rho)
        print(f"   {k} x {rho}: c > {1 / (1 + math.exp(-t)):.6f}")
    print("3. effective competence with undetected drift")
    print(f"   (four overseers at 0.8 weigh {4 * logit(0.8):.2f})")
    for p, q, d in ((0.99, 0.5, 0.01), (0.99, 0.5, 0.1), (0.999, 0.2, 0.01),
                    (0.999, 0.2, 0.1), (0.9999, 0.2, 0.001)):
        e = (1 - d) * p + d * q
        print(f"   p={p} q={q} d={d}: {e:.4f}, weight {logit(e):.2f}")
