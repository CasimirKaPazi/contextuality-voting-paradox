"""Strategic approval voting with exact best replies, against the maximal lottery.

The electorate is 31 voter types with integer utilities, each replicated four
times (124 voters). A poll is the vector of intended tallies. Each mark on a
ballot is lost with probability 1/20, independently, and the winner is drawn
among the highest realised tallies (the model of ballot_mistakes.py, whose
exact arithmetic is used). In each round every voter recalls one earlier poll
at random and answers it, so the new poll is the average of the replies to all
earlier polls. The play starts from the poll of voters who approve what they
rate above their own average.

Three ways of answering a poll are compared:
  leader   the leader rule;
  weights  a threshold against the candidates ranked above, with the limiting
           weights of the mistakes model (weighted_rule in ballot_mistakes.py);
  exact    the exact best reply, counting every tie.

The outcome of a play is the lottery of winners that the mistakes produce at
its polls, averaged over the second half of 600 rounds. Reported, for 40
profiles with and 40 without a Condorcet winner, for three and four
candidates: mean welfare (0 for a random candidate, 1 for the best) of the
maximal lottery and of each play; in how many profiles the play is better or
worse than the maximal lottery by more than 0.01; in how many it puts more
than 0.99 on one candidate; and the probability with which a Condorcet winner
is not elected.

Used in notes/alignment/strategy-and-maximal-lotteries.md, Section 5.
Needs numpy and scipy. Run time: about four minutes.
"""
import itertools
import sys

import numpy as np

sys.path.insert(0, "../information")
from ballot_mistakes import best_replies, pmf_lost, weighted_rule, win_numerators
from leader_history import margins, maximal_lottery

RULES = ("leader", "weights", "exact")


def admissible(u):
    """Ballots that approve the favourite and not the least preferred."""
    order = sorted(range(len(u)), key=lambda x: -u[x])
    return [b for b in itertools.product((0, 1), repeat=len(u))
            if b[order[0]] == 1 and b[order[-1]] == 0]


def leader_rule(u, counts):
    order = sorted(range(len(u)), key=lambda x: (-counts[x], x))
    L, R = order[0], order[1]
    return tuple(int(u[x] > u[L]) if x != L else int(u[L] > u[R])
                 for x in range(len(u)))


def replies(U, counts, copies, rule):
    total = np.zeros(U.shape[1])
    for row in U:
        u = [int(x) for x in row]
        if rule == "exact":
            ballot = min(best_replies(counts, u, admissible(u)), key=sum)
        elif rule == "weights" and len(set(counts)) == len(counts):
            ballot = weighted_rule(u, counts)
        else:
            ballot = leader_rule(u, counts)
        total += copies * np.array(ballot)
    return total


def winner_lottery(counts):
    w = win_numerators([pmf_lost(n) for n in counts])
    s = sum(w)
    return np.array([float(x / s) if s else 0.0 for x in w])


def play(U, rule, copies=4, rounds=600):
    m = U.shape[1]
    total = copies * (U > U.mean(axis=1, keepdims=True)).sum(axis=0).astype(float)
    polls, lottery, counted, cache = 1, np.zeros(m), 0, {}
    for t in range(rounds):
        counts = tuple(int(round(x)) for x in total / polls)
        if counts not in cache:
            cache[counts] = (replies(U, list(counts), copies, rule),
                             winner_lottery(counts))
        reply, lot = cache[counts]
        total += reply
        polls += 1
        if t >= rounds // 2:
            lottery += lot
            counted += 1
    return lottery / counted


def batch(m, want, with_winner, seed):
    rng = np.random.default_rng(seed)
    rows, locked, missed = [], dict.fromkeys(RULES, 0), dict.fromkeys(RULES, 0.0)
    while len(rows) < want:
        U = rng.permutation(4000)[:31 * m].reshape(31, m) + 1
        prof = [(tuple(np.argsort(-U[v])), 1) for v in range(31)]
        p = maximal_lottery(margins(prof, m))
        if (p.max() > 0.999) != with_winner:
            continue
        W = U.sum(axis=0)
        welfare = lambda f: (f @ W - W.mean()) / (W.max() - W.mean())
        row = [welfare(p)]
        for rule in RULES:
            f = play(U, rule)
            row.append(welfare(f))
            locked[rule] += f.max() > 0.99
            if with_winner:
                missed[rule] += 1 - f[np.argmax(p)]
        rows.append(row)
    R = np.array(rows)
    print(f"m={m}, {want} profiles {'with' if with_winner else 'without'}"
          f" a Condorcet winner: maximal lottery {R[:, 0].mean():.3f}")
    for j, rule in enumerate(RULES, 1):
        d = R[:, j] - R[:, 0]
        line = (f"   {rule:8s} welfare {R[:, j].mean():.3f}, better {(d > 0.01).sum()},"
                f" worse {(d < -0.01).sum()}, on one candidate {locked[rule]}")
        if with_winner:
            line += f", winner not elected {missed[rule] / want:.3f}"
        print(line, flush=True)


if __name__ == "__main__":
    for m in (3, 4):
        batch(m, 40, False, 100 + m)
        batch(m, 40, True, 200 + m)
