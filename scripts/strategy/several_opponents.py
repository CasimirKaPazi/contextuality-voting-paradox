"""Two opponents who answer a lottery and each other (Loops inside a System, Section 10b).

The strategist chooses one of two rows, by a lottery that the opponents read. Each of two opponents
chooses one of two actions, and their answer is a pair of actions from which neither gains by
changing alone (ties count). A lottery is right if there is such an answer and, at every one, every
row in its support gives the strategist its best outcome. Three outcomes, strict preferences, the
opponents' utilities 9, 3, 1. All weights at which the set of answers can change are computed
exactly, with one point between each two.

1. The example of Proposition 5: the weights at which the lottery is right, against the two
   opponents and against one opponent who chooses both actions.
2. Over all forms of this size with three outcomes and all preferences:
   a. opponents with one preference: a lottery right against the two / against one who chooses both;
   b. a list in the sense of Proposition 4 (the order of the weights alone) against a right lottery;
   c. opponents with different preferences: a lottery right against the two and against neither of
      them choosing both actions;
   d. single rows to which there is no answer.
Run: python3 several_opponents.py [number of forms, default all]   (about ten minutes for all)
"""
import itertools
import random
import sys
from fractions import Fraction as Fr

ORD = list(itertools.permutations(range(3)))            # an order, best first
COLS = list(itertools.product(range(2), repeat=2))


def util(Q):
    return {o: Fr(3) ** (2 - Q.index(o)) for o in range(3)}


def weights(g, vs):
    T = {Fr(0), Fr(1)}
    for v in vs:
        outs = [(v[g[(0,) + c]], v[g[(1,) + c]]) for c in COLS]
        for (a0, a1), (b0, b1) in itertools.combinations(outs, 2):
            den = (a0 - a1) - (b0 - b1)
            if den != 0 and 0 < (b1 - a1) / den < 1:
                T.add((b1 - a1) / den)
    T = sorted(T)
    return sorted(set(T) | {(x + y) / 2 for x, y in zip(T, T[1:])})


def answers(g, p, v1, v2):
    pay = lambda v, c: p * v[g[(0,) + c]] + (1 - p) * v[g[(1,) + c]]
    return [(c1, c2) for c1, c2 in COLS if pay(v1, (c1, c2)) >= pay(v1, (1 - c1, c2))
            and pay(v2, (c1, c2)) >= pay(v2, (c1, 1 - c2))]


def joint(g, p, v):
    pay = lambda c: p * v[g[(0,) + c]] + (1 - p) * v[g[(1,) + c]]
    m = max(pay(c) for c in COLS)
    return [c for c in COLS if pay(c) == m]


def good(g, rows, A, P):
    if not A:
        return False
    return all(P.index(g[(b,) + c]) == min(P.index(g[(0,) + c]), P.index(g[(1,) + c])) for c in A for b in rows)


def right(g, P, Q1, Q2=None):
    """The weights of row 0, among those tried, at which the lottery is right."""
    v1 = util(Q1)
    out = []
    for p in weights(g, (v1,) if Q2 is None else (v1, util(Q2))):
        A = joint(g, p, v1) if Q2 is None else answers(g, p, v1, util(Q2))
        if good(g, [b for b, w in ((0, p), (1, 1 - p)) if w > 0], A, P):
            out.append(p)
    return out


def listed(g, P, Q1, Q2):
    """A list of rows that is right when earlier rows count before later ones."""
    for rows in ([0], [1], [0, 1], [1, 0]):
        key = lambda Q, c: tuple(-Q.index(g[(b,) + c]) for b in rows)
        A = [(c1, c2) for c1, c2 in COLS if key(Q1, (c1, c2)) >= key(Q1, (1 - c1, c2))
             and key(Q2, (c1, c2)) >= key(Q2, (c1, 1 - c2))]
        if good(g, rows, A, P):
            return True
    return False


def form(t):
    return dict(zip([(b,) + c for b in range(2) for c in COLS], t))


if __name__ == "__main__":
    a, b, c = 0, 1, 2
    g = form((c, b, a, b, b, c, c, b))
    P, Q = (a, c, b), (a, b, c)
    print("1. rows T = c b a b, B = b c c b over the answers Ll, Lr, Rl, Rr; strategist a > c > b, both opponents a > b > c")
    print("   weights of T tried:", [str(p) for p in weights(g, (util(Q), util(Q)))])
    print("   right against the two:", [str(p) for p in right(g, P, Q, Q)])
    print("   right against one who chooses both:", [str(p) for p in right(g, P, Q)])
    print("   a list:", listed(g, P, Q, Q))
    forms = [form(t) for t in itertools.product(range(3), repeat=8) if len(set(t)) == 3]
    if len(sys.argv) > 1:
        random.seed(0)
        forms = random.sample(forms, int(sys.argv[1]))
    n = dict(same=0, one=0, two=0, two_not_one=0, pairs=0, lottery=0, lst=0, list_only=0, lottery_only=0,
             different=0, two_only=0, rows=0, no_answer=0)
    for g in forms:
        for P in ORD:
            single = {Q: bool(right(g, P, Q)) for Q in ORD}
            for Q1 in ORD:
                for Q2 in ORD:
                    r = right(g, P, Q1, Q2)
                    l = listed(g, P, Q1, Q2)
                    n["pairs"] += 1
                    n["lottery"] += bool(r)
                    n["lst"] += l
                    n["list_only"] += l and not r
                    n["lottery_only"] += bool(r) and not l
                    if Q1 == Q2:
                        n["same"] += 1
                        n["one"] += single[Q1]
                        n["two"] += bool(r)
                        n["two_not_one"] += bool(r) and not single[Q1]
                    else:
                        n["different"] += 1
                        n["two_only"] += bool(r) and not single[Q1] and not single[Q2]
        for Q1 in ORD:
            for Q2 in ORD:
                for p in (Fr(0), Fr(1)):
                    n["rows"] += 1
                    n["no_answer"] += not answers(g, p, util(Q1), util(Q2))
    print(f"2. {len(forms)} forms")
    print(f"   a. one preference: {n['same']} cases; a right lottery against one who chooses both {n['one']},"
          f" against the two {n['two']}, against the two and not against one {n['two_not_one']}")
    print(f"   b. all preferences: {n['pairs']} cases; a right lottery {n['lottery']}, a list {n['lst']},"
          f" a list and no lottery {n['list_only']}, a lottery and no list {n['lottery_only']}")
    print(f"   c. different preferences: {n['different']} cases; right against the two and against neither alone {n['two_only']}")
    print(f"   d. single rows with a pair of preferences: {n['rows']}; without an answer {n['no_answer']}")
