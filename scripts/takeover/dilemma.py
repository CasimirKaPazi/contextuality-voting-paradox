"""The prisoner's dilemma as a vote between two sides.

Two sides of sizes a > b. Each side cooperates or defects as one. Outcomes:
CC (both cooperate), DC (the larger side defects on the smaller), CD (the
reverse), DD. A member's payoffs are T > R > P > S with 2R > T + S: T for
defecting on a cooperator, R for mutual cooperation, P for mutual defection,
S for being defected on.

Checked on 20000 random cases (payoffs and share p = a / (a + b) of the
larger side):
1. Majority: the larger side's favourite DC beats every other outcome,
   whatever the payoffs.
2. The random ballot (DC with probability p, CD otherwise) can always be
   improved for both sides at once.
3. Mutual cooperation for certain is acceptable to both sides exactly when
   p <= (R - S) / (T - S).
4. The acceptable lottery with the highest total puts no weight on DD, and
   gives the smaller side at least its random-ballot value, which exceeds S.

Used in notes/alignment/refusing-takeover.md, Section 5.
Needs numpy and scipy. Run time: about a minute.
"""
import numpy as np
from scipy.optimize import linprog

OUTCOMES = ("CC", "DC", "CD", "DD")


def payoffs(T, R, P, S):
    """Rows: a member of the larger side, a member of the smaller side."""
    return np.array([[R, T, S, P], [R, S, T, P]])


if __name__ == "__main__":
    rng = np.random.default_rng(0)
    counts = dict(majority=0, improvable=0, threshold=0, no_dd=0, share=0)
    cases = 0
    while cases < 20000:
        S, P, R, T = np.sort(rng.random(4))
        if not 2 * R > T + S + 1e-6 or min(T - R, R - P, P - S) < 1e-3:
            continue
        p = rng.uniform(0.5, 1.0)
        if abs(p - (R - S) / (T - S)) < 1e-6 or p < 0.5 + 1e-6 or p > 1 - 1e-6:
            continue
        cases += 1
        U = payoffs(T, R, P, S)
        # 1. DC is the larger side's top, so it wins every comparison by p > 1/2
        counts["majority"] += int(np.argmax(U[0]) == 1)
        ballot = np.array([0, p, 1 - p, 0])
        base = U @ ballot
        # 2. a lottery that both sides strictly prefer: maximise the least gain
        c = np.zeros(5); c[-1] = -1
        res = linprog(c, A_ub=np.hstack([-U, np.ones((2, 1))]), b_ub=-base,
                      A_eq=[[1, 1, 1, 1, 0]], b_eq=[1],
                      bounds=[(0, None)] * 4 + [(None, None)])
        counts["improvable"] += int(res.x[-1] > 1e-9)
        # 3. CC acceptable to both exactly below the threshold
        acceptable = bool(np.all(U[:, 0] >= base - 1e-12))
        counts["threshold"] += int(acceptable == (p <= (R - S) / (T - S)))
        # 4. the acceptable lottery with the highest total
        res = linprog(-(p * U[0] + (1 - p) * U[1]), A_ub=-U, b_ub=-base + 1e-12,
                      A_eq=[[1, 1, 1, 1]], b_eq=[1], bounds=[(0, None)] * 4)
        counts["no_dd"] += int(res.x[3] < 1e-9)
        counts["share"] += int(U[1] @ res.x >= base[1] - 1e-9 and base[1] > S)
    print(f"{cases} cases")
    print(f"1. larger side's favourite is the majority winner: {counts['majority']}")
    print(f"2. random ballot improvable for both sides:        {counts['improvable']}")
    print(f"3. CC acceptable exactly below (R-S)/(T-S):        {counts['threshold']}")
    print(f"4. best acceptable lottery avoids DD:              {counts['no_dd']}")
    print(f"   and keeps the smaller side at or above its share: {counts['share']}")
