"""Where reports can rest under a Condorcet-consistent rule: a check of the general statements on small cases.

n voters (n odd) have sincere strict rankings of m candidates and report rankings. A rule is
Condorcet-consistent if it elects the Condorcet winner of the reports whenever there is one.
A profile of reports is at rest against coalitions of size up to k if no such coalition can
change its members' reports so that every member strictly gains, by the sincere preferences
(k = 1: Nash equilibrium; k = n: strong equilibrium).

Checked, for every sincere profile of a family and every profile of reports:
 1. coalitions smaller than half: every candidate is elected at some profile at rest;
 2. all coalitions, deterministic rules: the outcomes at rest are exactly the sincere
    Condorcet winner, and there is none when the sincere profile has no Condorcet winner;
 3. all coalitions, rules with lotteries as outcomes, voters with utilities: at every profile at
    rest, no candidate is preferred to the outcome by a majority; and if the sincere Condorcet
    winner a is such that no majority has a lottery that all its members prefer to a, then a
    is elected at some profile at rest. Reported besides: how often a sincere Condorcet winner
    fails that condition and whether it is then still elected at rest, and how often nothing
    is at rest;
 4. the same setting: at every profile at rest, the probability that the draw is better than
    its own expected utility is below one half on average over the voters; and under maximal
    lotteries (three candidates) every outcome at rest is a sure candidate or the uniform lottery.
Rules. Deterministic: the Condorcet winner, otherwise the first member of the Smith set, the
Borda winner or the plurality winner (ties to the first candidate). Lotteries: the Condorcet
winner, otherwise the uniform lottery on the Smith set; maximal lotteries (three candidates).
Utilities: 1 for the favourite, 0 for the last candidate, the others uniform in between.
Families: m = 3 with n = 3 (all sincere profiles) and n = 5 (a sample), m = 4 with n = 3
(a sample). Used in notes/alignment/where-strategy-rests.md. Needs numpy, scipy. About a minute.
"""
import itertools
import sys
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

EPS = 1e-9


def margins(prof, m):
    M = [[0] * m for _ in range(m)]
    for r in prof:
        for i in range(m):
            for j in range(i + 1, m):
                M[r[i]][r[j]] += 1; M[r[j]][r[i]] -= 1
    return M


def condorcet(M, m):
    for x in range(m):
        if all(M[x][y] > 0 for y in range(m) if y != x): return x
    return None


def smith(M, m):
    order = sorted(range(m), key=lambda x: -sum(M[x][y] > 0 for y in range(m)))
    for size in range(1, m + 1):
        S = order[:size]
        if all(M[x][y] > 0 for x in S for y in range(m) if y not in S): return sorted(S)


def sure(x, m): return tuple(F(int(y == x)) for y in range(m))


def rule(name, prof, m):
    M = margins(prof, m); w = condorcet(M, m)
    if w is not None: return sure(w, m)
    if name == "first of Smith": return sure(smith(M, m)[0], m)
    if name == "Borda": return sure(max(range(m), key=lambda x: (sum(M[x]), -x)), m)
    if name == "plurality": return sure(max(range(m), key=lambda x: (sum(r[0] == x for r in prof), -x)), m)
    if name == "uniform on Smith":
        S = smith(M, m); return tuple(F(int(y in S), len(S)) for y in range(m))
    if name == "maximal lottery":      # m = 3, n odd: a cycle; the weight of x is the margin between the other two
        p = [abs(M[1][2]), abs(M[0][2]), abs(M[0][1])]; return tuple(F(v, sum(p)) for v in p)


class Game:
    def __init__(self, name, m, n):
        self.m, self.n = m, n; self.R = list(itertools.permutations(range(m))); R = len(self.R)
        index = {}; W = np.zeros((R,) * n, dtype=np.int16)
        for idx in itertools.product(range(R), repeat=n):
            W[idx] = index.setdefault(rule(name, [self.R[i] for i in idx], m), len(index))
        self.W = W; self.lots = np.array([[float(v) for v in l] for l in index], dtype=float); self.K = len(index)
        self.coalitions = [C for k in range(1, n + 1) for C in itertools.combinations(range(n), k)]
        self.reach = {C: np.stack([(W == z).any(axis=C, keepdims=True) for z in range(self.K)]) for C in self.coalitions}
        self.is_o = [W == o for o in range(self.K)]

    def rest_outcomes(self, U, kmax):
        """U: n x m utilities. Outcome indices at profiles at rest against coalitions of size up to kmax."""
        V = U @ self.lots.T; rest = np.ones(self.W.shape, dtype=bool)
        for C in self.coalitions:
            if len(C) > kmax: continue
            for o in range(self.K):
                better = [z for z in range(self.K) if all(V[i, z] > V[i, o] + EPS for i in C)]
                if better: rest &= ~(self.is_o[o] & self.reach[C][better].any(axis=0))
        return set(np.unique(self.W[rest]).tolist())

    def sure_index(self, x):
        for k in range(self.K):
            if self.lots[k][x] == 1: return k


def majority_prefers_candidate(U, p):
    n, m = U.shape
    return any(sum(U[i, x] > U[i] @ p + EPS for i in range(n)) > n / 2 for x in range(m))


def lottery_stable(U, a):
    """No majority has a lottery that all its members strictly prefer to the sure candidate a."""
    n, m = U.shape
    for C in itertools.combinations(range(n), (n + 1) // 2):
        # maximise t subject to U_i q - U_i(a) >= t for i in C, q a lottery
        A = np.hstack([-U[list(C)], np.ones((len(C), 1))]); b = -U[list(C), a]
        res = linprog([0] * m + [-1], A_ub=A, b_ub=b, A_eq=[[1] * m + [0]], b_eq=[1], bounds=[(0, 1)] * m + [(None, None)], method="highs")
        if -res.fun > 1e-7: return False
    return True


def utilities(rng, prof, m, cardinal):
    U = np.zeros((len(prof), m))
    for i, r in enumerate(prof):
        mid = np.sort(rng.random(m - 2))[::-1] if cardinal else np.linspace(1, 0, m)[1:-1]
        U[i, list(r)] = np.concatenate([[1], mid, [0]])
    return U


def main(sample=150):
    rng = np.random.default_rng(11)
    for m, n in ((3, 3), (3, 5), (4, 3)):
        R = list(itertools.permutations(range(m)))
        profs = list(itertools.product(R, repeat=n))
        if len(profs) > 216: profs = [profs[i] for i in rng.choice(len(profs), sample, replace=False)]
        for name in ("first of Smith", "Borda", "plurality"):
            g = Game(name, m, n); ok1 = ok2 = True; cw = 0
            for prof in profs:
                U = utilities(rng, prof, m, False); a = condorcet(margins(prof, m), m); cw += a is not None
                small = {int(np.argmax(g.lots[k])) for k in g.rest_outcomes(U, (n - 1) // 2)}
                ok1 &= small == set(range(m))
                strong = {int(np.argmax(g.lots[k])) for k in g.rest_outcomes(U, n)}
                ok2 &= strong == (set() if a is None else {a})
            print(f"m = {m}, n = {n}, {name}: {len(profs)} sincere profiles, {cw} with a Condorcet winner; every candidate at rest against "
                  f"coalitions below half: {ok1}; against all coalitions exactly the sincere Condorcet winner, or nothing: {ok2}")
        for name in ("uniform on Smith",) + (("maximal lottery",) if m == 3 else ()):
            g = Game(name, m, n); ok3 = ok4 = ok5 = ok6 = True; cw = unstable = kept = none = none_cycle = cycles = 0
            for prof in profs:
                U = utilities(rng, prof, m, True); a = condorcet(margins(prof, m), m)
                strong = g.rest_outcomes(U, n)
                ok3 &= not any(majority_prefers_candidate(U, g.lots[k]) for k in strong)
                ok5 &= all(np.mean([g.lots[k][U[i] > U[i] @ g.lots[k] + EPS].sum() for i in range(n)]) < 0.5 for k in strong)
                ok6 &= all(max(g.lots[k]) == 1 or np.ptp(g.lots[k]) < EPS for k in strong)
                none += not strong
                if a is None: cycles += 1; none_cycle += not strong; continue
                cw += 1
                if lottery_stable(U, a): ok4 &= g.sure_index(a) in strong
                else: unstable += 1; kept += g.sure_index(a) in strong
            print(f"m = {m}, n = {n}, {name}: {len(profs)} sincere profiles with drawn utilities; at rest no majority prefers a candidate: {ok3}; "
                  f"a sincere Condorcet winner that no majority would exchange for a lottery is elected at rest: {ok4}; "
                  f"of {cw} Condorcet winners {unstable} fail that condition, of which {kept} are still elected at rest; "
                  f"nothing at rest in {none} profiles, {none_cycle} of the {cycles} without a Condorcet winner; "
                  f"at rest the draw beats its expectation with probability below one half on average: {ok5}"
                  + (f"; every outcome at rest is a sure candidate or uniform: {ok6}" if name == "maximal lottery" else ""))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 150)
