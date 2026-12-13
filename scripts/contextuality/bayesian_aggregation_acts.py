"""Aggregating expected-utility preferences under the strong Pareto condition, on finitely
many acts.

Checks for *A Table of Conflicts by Level and Exit* (notes/consistency/table-of-conflicts.md, Section 3.5).

Four states, three consequences a, b, c, two members with expected-utility preferences:

    weights of member 1 on the states: 3, 2, 3, 2      utilities: a 2, b 1, c 0
    weights of member 2 on the states: 3, 3, 2, 2      utilities: a 2, b 0, c 1

With A = {0, 1} and A' = {0, 2}: member 1 finds A as likely as its complement and member 2
does not; member 2 finds A' as likely as its complement and member 1 does not. Both prefer a
to b; they disagree on b and c.

An observer's relation on the 81 acts is asked to be a weak order and to satisfy
  P3': if the consequences x and y are indifferent, so are the acts that differ only in having
       x or y on an event;
  P4:  if x is better than y and x' better than y', then "x on A, else y" is at least as good
       as "x on B, else y" exactly when the same holds with x', y';
  a Pareto condition with respect to the two members.

Part 1: the comparisons that the strong Pareto condition fixes, and the three cases.
Part 2: by satisfiability on all 81 acts, there is no such relation under the strong Pareto
        condition, and there is one under the weak Pareto condition and under Pareto
        indifference with weak preference.
Part 3: on a state space where member 1 finds no two events equally likely and is indifferent
        between no two consequences, the observer who follows member 1 and breaks ties by
        member 2 satisfies Savage's P2, P3 and P4 and the strong Pareto condition.

Part 4: members who order the consequences alike (three examples, one with three members and
        with states of weight zero): the observer who follows the first member, then the
        second, and so on, satisfies P2, P3 on every event that is not null to it, P4, P7,
        the strong Pareto condition and Pareto indifference. The sum of the two members'
        expected utilities does not satisfy P4 in the first example.
Part 5: that observer against Savage's P6 on the four states: it prefers "a on A, else b" to
        "a on the complement, else b" by the second member alone, and changing the first act
        to b on any event that meets A reverses the preference, so no partition is as P6 asks.
Part 6: by satisfiability on the 81 acts, for a first member with a above b above c and each
        of the six strict orders of the second: an observer (weak order, P3', P4, strong
        Pareto) exists when the orders are the same or reversed, and not in the four cases
        with one pair ordered alike and one oppositely.
Part 7: a member indifferent between two consequences that the other orders: an observer
        exists under the strong Pareto condition, and none if Pareto indifference is added.
        With orders exactly reversed and all weights positive, following the first member and
        then the second satisfies P2, P3, P4 and the strong Pareto condition.

Needs python-sat.
"""

from itertools import combinations, product

from pysat.solvers import Cadical153


def setting(w1, w2, u1, u2):
    S = range(len(w1))
    X = range(len(u1))
    acts = list(product(X, repeat=len(w1)))
    U1 = {f: sum(w1[s] * u1[f[s]] for s in S) for f in acts}
    U2 = {f: sum(w2[s] * u2[f[s]] for s in S) for f in acts}
    events = [frozenset(c) for k in range(len(w1) + 1) for c in combinations(S, k)]
    return S, X, acts, U1, U2, events


def mix(x, E, f):
    """x on E, f elsewhere (f an act or a consequence)."""
    return tuple(x if s in E else (f[s] if isinstance(f, tuple) else f) for s in range(4 if not isinstance(f, tuple) else len(f)))


W1, W2 = (3, 2, 3, 2), (3, 3, 2, 2)
UT1, UT2 = (2, 1, 0), (2, 0, 1)
a, b, c = 0, 1, 2
A, Ac, A2, A2c = frozenset({0, 1}), frozenset({2, 3}), frozenset({0, 2}), frozenset({1, 3})


def part1():
    S, X, acts, U1, U2, events = setting(W1, W2, UT1, UT2)

    def strong(f, g):
        return U1[f] >= U1[g] and U2[f] >= U2[g] and (U1[f] > U1[g] or U2[f] > U2[g])
    const = lambda x: (x,) * 4
    fixed = [(const(a), const(b)),
             (mix(a, A, b), mix(a, Ac, b)),
             (mix(b, Ac, c), mix(b, A, c)),
             (mix(a, A2, b), mix(a, A2c, b)),
             (mix(b, A2, c), mix(b, A2c, c))]
    for f, g in fixed:
        assert strong(f, g)
    assert U1[mix(a, A, b)] == U1[mix(a, Ac, b)] and U2[mix(a, A2, b)] == U2[mix(a, A2c, b)]
    assert mix(c, A2, b) == mix(b, A2c, c) and mix(c, A2c, b) == mix(b, A2, c)
    assert mix(c, A, c) == const(c)
    print("Part 1: the five comparisons are fixed by the strong Pareto condition; in each "
          "the other member is indifferent or agrees")


def observer_exists(pareto, u1=UT1, u2=UT2, indifference=False):
    S, X, acts, U1, U2, events = setting(W1, W2, u1, u2)
    idx = {f: i for i, f in enumerate(acts)}
    n = len(acts)
    R = lambda f, g: idx[f] * n + idx[g] + 1      # f at least as good as g
    s = Cadical153()
    for f in acts:
        for g in acts:
            s.add_clause([R(f, g), R(g, f)])
            for h in acts:
                s.add_clause([-R(f, g), -R(g, h), R(f, h)])
    for f in acts:
        for g in acts:
            ge1, ge2 = U1[f] >= U1[g], U2[f] >= U2[g]
            gt1, gt2 = U1[f] > U1[g], U2[f] > U2[g]
            if pareto == 'strong' and ge1 and ge2 and (gt1 or gt2):
                s.add_clause([R(f, g)])
                s.add_clause([-R(g, f)])
            if pareto == 'weak':
                if gt1 and gt2:
                    s.add_clause([R(f, g)])
                    s.add_clause([-R(g, f)])
                if ge1 and ge2:
                    s.add_clause([R(f, g)])
            if indifference and U1[f] == U1[g] and U2[f] == U2[g]:
                s.add_clause([R(f, g)])
    const = lambda x: (x,) * 4
    for x in X:
        for y in X:
            for E in events:
                for f in acts:
                    s.add_clause([-R(const(x), const(y)), -R(const(y), const(x)),
                                  R(mix(x, E, f), mix(y, E, f))])
    for x, y, x2, y2 in product(X, repeat=4):
        pre = [-R(const(x), const(y)), R(const(y), const(x)),
               -R(const(x2), const(y2)), R(const(y2), const(x2))]
        for E in events:
            for F in events:
                l, r = R(mix(x, E, y), mix(x, F, y)), R(mix(x2, E, y2), mix(x2, F, y2))
                s.add_clause(pre + [-l, r])
                s.add_clause(pre + [l, -r])
    return s.solve()


def part2():
    strong, weak = observer_exists('strong'), observer_exists('weak')
    print(f"Part 2: an observer on the 81 acts exists under the strong Pareto condition: "
          f"{strong}; under weak Pareto with Pareto weak preference: {weak}")
    assert not strong and weak


def part3():
    w1, w2 = (1, 2, 4), (4, 1, 2)          # member 1: all events have different weights
    u1, u2 = (0, 1, 3), (1, 3, 0)          # member 1: no two consequences indifferent
    S, X, acts, U1, U2, events = setting(w1, w2, u1, u2)
    key = lambda f: (U1[f], U2[f])
    R = lambda f, g: key(f) >= key(g)
    P = lambda f, g: key(f) > key(g)
    const = lambda x: (x,) * 3
    mx = lambda x, E, f: tuple(x if s in E else f[s] for s in S)
    for f in acts:
        for g in acts:
            if U1[f] >= U1[g] and U2[f] >= U2[g] and (U1[f] > U1[g] or U2[f] > U2[g]):
                assert P(f, g)
    # P2: acts that agree outside E compare as they do with any other common part outside E
    for E in events:
        for f, g in product(acts, repeat=2):
            if all(f[s] == g[s] for s in S if s not in E):
                for h in acts:
                    f2 = tuple(f[s] if s in E else h[s] for s in S)
                    g2 = tuple(g[s] if s in E else h[s] for s in S)
                    assert R(f, g) == R(f2, g2)
    # P3: on a non-empty event (every such event is non-null here)
    for E in events:
        if E:
            for x in X:
                for y in X:
                    for f in acts:
                        assert R(const(x), const(y)) == R(mx(x, E, f), mx(y, E, f))
    # P4
    for x, y, x2, y2 in product(X, repeat=4):
        if P(const(x), const(y)) and P(const(x2), const(y2)):
            for E in events:
                for F in events:
                    assert R(mx(x, E, const(y)), mx(x, F, const(y))) == \
                        R(mx(x2, E, const(y2)), mx(x2, F, const(y2)))
    print("Part 3: with a first member who has no ties among events or consequences, the "
          "observer who follows that member and then the second satisfies P2, P3, P4 and the "
          "strong Pareto condition")


def lex_checks(weights, utils, key=None, p3=True):
    """Brute-force check of P2, P3, P4, P7, strong Pareto and Pareto indifference for the
    relation given by `key` (default: the members' expected utilities in order). Returns the
    name of the first condition that fails, or None."""
    n = len(weights[0])
    S, X = range(n), range(len(utils[0]))
    acts = list(product(X, repeat=n))
    U = [{f: sum(w[s] * u[f[s]] for s in S) for f in acts} for w, u in zip(weights, utils)]
    key = key or (lambda vals: tuple(vals))
    k = {f: key([Ui[f] for Ui in U]) for f in acts}
    R = lambda f, g: k[f] >= k[g]
    P = lambda f, g: k[f] > k[g]
    events = [frozenset(c) for r in range(n + 1) for c in combinations(S, r)]
    const = lambda x: (x,) * n
    mx = lambda x, E, f: tuple(x if s in E else f[s] for s in S)
    splice = lambda f, E, h: tuple(f[s] if s in E else h[s] for s in S)
    for f, g in product(acts, repeat=2):
        ge = [Ui[f] >= Ui[g] for Ui in U]
        gt = [Ui[f] > Ui[g] for Ui in U]
        if all(ge) and any(gt) and not P(f, g):
            return "strong Pareto"
        if all(Ui[f] == Ui[g] for Ui in U) and not (R(f, g) and R(g, f)):
            return "Pareto indifference"
    null = {E: all(R(f, g) for f, g in product(acts, repeat=2)
                   if all(f[s] == g[s] for s in S if s not in E)) for E in events}
    for E in events:
        for f, g in product(acts, repeat=2):
            if all(f[s] == g[s] for s in S if s not in E):
                for h in acts:
                    if R(f, g) != R(splice(f, E, h), splice(g, E, h)):
                        return "P2"
    if p3:
        for E in events:
            if not null[E]:
                for x, y in product(X, repeat=2):
                    for f in acts:
                        if R(const(x), const(y)) != R(mx(x, E, f), mx(y, E, f)):
                            return "P3"
    for x, y, x2, y2 in product(X, repeat=4):
        if P(const(x), const(y)) and P(const(x2), const(y2)):
            for E in events:
                for F in events:
                    if R(mx(x, E, const(y)), mx(x, F, const(y))) != \
                            R(mx(x2, E, const(y2)), mx(x2, F, const(y2))):
                        return "P4"
    # P7: if f is at least as good, given E, as every consequence of g on E, then as g given E
    base = const(0)
    for E in events:
        if E:
            for f, g in product(acts, repeat=2):
                if all(R(splice(f, E, base), splice(const(g[s]), E, base)) for s in E) and \
                        not R(splice(f, E, base), splice(g, E, base)):
                    return "P7"
    return None


def part4():
    examples = [
        ((W1, W2), ((3, 1, 0), (3, 2, 0))),
        ((W1, W2), ((1, 1, 0), (2, 2, 0))),                       # a common indifference
        (((0, 2, 3), (1, 0, 3), (2, 2, 1)), ((5, 1, 0), (5, 4, 0), (2, 1, 0))),
    ]
    for weights, utils in examples:
        assert lex_checks(weights, utils) is None
    total = lambda vals: sum(vals)
    assert lex_checks((W1, W2), ((3, 1, 0), (3, 2, 0)), key=total) == "P4"
    print("Part 4: for members who order the consequences alike, following the first member, "
          "then the next, satisfies P2, P3, P4, P7, the strong Pareto condition and Pareto "
          "indifference; the sum of the expected utilities fails P4")


def part5():
    u1, u2 = (3, 1, 0), (3, 2, 0)
    S, X, acts, U1, U2, events = setting(W1, W2, u1, u2)
    key = lambda f: (U1[f], U2[f])
    f, g = mix(a, A, b), mix(a, Ac, b)
    assert U1[f] == U1[g] and U2[f] > U2[g]
    for E in events:
        if E & A:
            changed = tuple(b if s in E else f[s] for s in S)
            assert key(changed) < key(g)
    print("Part 5: the preference for a on A over a on its complement rests on the second "
          "member alone, and changing the first act to b on any event that meets A reverses it")


def part6():
    from itertools import permutations
    found = {}
    for order in permutations(range(3)):           # order[0] is the second member's best
        u2 = [0, 0, 0]
        for rank, x in enumerate(order):
            u2[x] = (3, 2, 0)[rank]
        found[order] = observer_exists('strong', (3, 1, 0), tuple(u2))
    for order, exists in found.items():
        alike = order == (0, 1, 2)
        reversed_ = order == (2, 1, 0)
        assert exists == (alike or reversed_)
    print("Part 6: an observer exists for the second member's order", 
          ", ".join("".join("abc"[x] for x in o) + (": yes" if e else ": no")
                    for o, e in found.items()))


def part7():
    u1, u2 = (2, 1, 1), (2, 1, 0)
    strong = observer_exists('strong', u1, u2)
    both = observer_exists('strong', u1, u2, indifference=True)
    assert strong and not both
    assert lex_checks(((3, 2, 3, 2), (3, 3, 2, 2)), ((3, 1, 0), (0, 2, 3)), p3=True) is None
    print("Part 7: with one member indifferent between b and c an observer exists under the "
          f"strong Pareto condition: {strong}; with Pareto indifference added: {both}; "
          "with orders exactly reversed, following the first member and then the second "
          "satisfies P2, P3, P4 and the strong Pareto condition")


if __name__ == "__main__":
    part1()
    part2()
    part3()
    part4()
    part5()
    part6()
    part7()
    print("all checks passed")
