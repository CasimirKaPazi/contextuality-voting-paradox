"""Two-stage procedures and the barrier against rational opponents.

Checks for *What Cannot Be Defined from Inside* (notes/alignment/undefinability.md, Section 7a).

Two players. A first stage h selects one of the second stages g_j, both players seeing which.
Player 1 plays (s, t): a first-stage strategy and a plan t_j for every second stage; player 2
plays (u, w). Preferences are strict, given by utilities P for player 1 and Q for player 2.
A strategy of player 1 is *safe* if it is a best reply to every rational reply to it; player 1
meets the barrier (a rational diagonal) when it has no safe strategy. Two readings of a
rational reply:

  in the play that occurs:  (u, w) is a best reply to (s, t) in the whole as one game form;
  after every result:       every w_j is a best reply to t_j in g_j, and u is a best reply to
                            s once every second stage is replaced by its outcome; (s, t) is
                            then asked to be right in the same sense.

Part 1: on random two-stage forms, the definitions against the criteria of the note:
        after every result, (s, t) is safe exactly when every t_j is safe in g_j and s is safe
        in the reduced first stage; in the play that occurs, the criteria for a first stage
        decided by player 1 alone and by player 2 alone.
Part 2: one player vetoes one of three alternatives and the other picks one of the rest:
        the barrier in the play that occurs for 12 of the 36 pairs of preferences (those in
        which the first player's favourite is the second's last choice), and for none after
        every result.
Part 3: how often player 1 meets the barrier under each reading, on random forms.
"""

import itertools
import random


def br2(g, Q, a):
    best = max(Q[x] for x in g[a])
    return [b for b in range(len(g[a])) if Q[g[a][b]] == best]


def br1(g, P, b):
    best = max(P[row[b]] for row in g)
    return [a for a in range(len(g)) if P[g[a][b]] == best]


def safe_rows(g, P, Q):
    return [a for a in range(len(g)) if all(a in br1(g, P, b) for b in br2(g, Q, a))]


def strategies(h, gs, player):
    n1, n2 = len(h), len(h[0])
    first = range(n1) if player == 1 else range(n2)
    plans = list(itertools.product(*[range(len(g) if player == 1 else len(g[0])) for g in gs]))
    return [(s, t) for s in first for t in plans]


def whole(h, gs):
    S1, S2 = strategies(h, gs, 1), strategies(h, gs, 2)
    K = [[gs[h[s][u]][t[h[s][u]]][w[h[s][u]]] for (u, w) in S2] for (s, t) in S1]
    return K, S1, S2


def reduced(h, gs, t, w):
    return [[gs[j][t[j]][w[j]] for j in row] for row in h]


def safe_after_every_result(h, gs, P, Q, s, t):
    """By the definition."""
    for w in itertools.product(*[br2(g, Q, t[j]) for j, g in enumerate(gs)]):
        r = reduced(h, gs, t, w)
        for u in br2(r, Q, s):
            if any(t[j] not in br1(g, P, w[j]) for j, g in enumerate(gs)):
                return False
            if s not in br1(r, P, u):
                return False
    return True


def criterion_after_every_result(h, gs, P, Q, s, t):
    if any(t[j] not in safe_rows(g, P, Q) for j, g in enumerate(gs)):
        return False
    w = tuple(br2(g, Q, t[j])[0] for j, g in enumerate(gs))
    return s in safe_rows(reduced(h, gs, t, w), P, Q)


def random_form(rng, rows, cols, outcomes):
    return [[rng.choice(outcomes) for _ in range(cols)] for _ in range(rows)]


def part1(rng, trials=300):
    for _ in range(trials):
        k = rng.choice([2, 3])
        X = list(range(rng.choice([3, 4])))
        gs = [random_form(rng, rng.choice([1, 2]), rng.choice([1, 2]), X) for _ in range(k)]
        P, Q = X[:], X[:]
        rng.shuffle(P)
        rng.shuffle(Q)
        # general first stage: after every result
        h = random_form(rng, 2, 2, list(range(k)))
        if set(j for row in h for j in row) == set(range(k)):
            for s, t in strategies(h, gs, 1):
                assert safe_after_every_result(h, gs, P, Q, s, t) == \
                    criterion_after_every_result(h, gs, P, Q, s, t)
        # player 1 alone selects: in the play that occurs
        h1 = [[j] for j in range(k)]
        K, S1, _ = whole(h1, gs)
        safe = safe_rows(K, P, Q)
        for i, (j, t) in enumerate(S1):
            crit = t[j] in safe_rows(gs[j], P, Q) and all(
                P[x] <= P[gs[j][t[j]][b]]
                for b in br2(gs[j], Q, t[j])
                for j2 in range(k) if j2 != j for row in gs[j2] for x in row)
            assert (i in safe) == crit
        # player 2 alone selects: in the play that occurs
        h2 = [list(range(k))]
        K, S1, _ = whole(h2, gs)
        safe = safe_rows(K, P, Q)
        for i, (_, t) in enumerate(S1):
            top = max(Q[x] for j in range(k) for x in gs[j][t[j]])
            crit = all(t[j] in br1(gs[j], P, b)
                       for j in range(k) for b in range(len(gs[j][0]))
                       if Q[gs[j][t[j]][b]] == top)
            assert (i in safe) == crit
    print(f"Part 1: the criteria agree with the definitions on {trials} random two-stage forms")


def part2():
    X = [0, 1, 2]
    h = [[0], [1], [2]]                                   # player 1 vetoes j
    gs = [[[x for x in X if x != j]] for j in X]          # player 2 picks one of the rest
    occurs, every = [], 0
    for p in itertools.permutations(X):
        for q in itertools.permutations(X):
            P = {x: 2 - p.index(x) for x in X}
            Q = {x: 2 - q.index(x) for x in X}
            K, S1, _ = whole(h, gs)
            if not safe_rows(K, P, Q):
                occurs.append((p, q))
            if not any(safe_after_every_result(h, gs, P, Q, s, t) for s, t in S1):
                every += 1
    assert len(occurs) == 12 and all(p[0] == q[2] for p, q in occurs) and every == 0
    print(f"Part 2: veto, then pick: the barrier in the play that occurs for {len(occurs)} of "
          f"36 pairs of preferences, all with the first player's favourite last for the "
          f"second; after every result for {every}")


def part3(rng, trials=2000):
    count = {'occurs': 0, 'every': 0, 'both': 0, 'stage': 0}
    for _ in range(trials):
        X = [0, 1, 2, 3]
        gs = [random_form(rng, 2, 2, X) for _ in range(2)]
        h = random_form(rng, 2, 2, [0, 1])
        P, Q = X[:], X[:]
        rng.shuffle(P)
        rng.shuffle(Q)
        K, S1, _ = whole(h, gs)
        a = not safe_rows(K, P, Q)
        b = not any(safe_after_every_result(h, gs, P, Q, s, t) for s, t in S1)
        count['occurs'] += a
        count['every'] += b
        count['both'] += a and b
        count['stage'] += any(not safe_rows(g, P, Q) for g in gs)
    print(f"Part 3: of {trials} random forms (two second stages of size 2 x 2, four outcomes, "
          f"random strict preferences), player 1 meets the barrier in the play that occurs in "
          f"{count['occurs']}, after every result in {count['every']}, in both in "
          f"{count['both']}; some second stage has it in {count['stage']}")


if __name__ == "__main__":
    rng = random.Random(0)
    part1(rng)
    part2()
    part3(rng)
    print("all checks passed")
