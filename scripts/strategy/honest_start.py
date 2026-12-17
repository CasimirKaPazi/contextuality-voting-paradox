"""Can exact strategic approval play reach a bad poll from an honest one?

Used in notes/strategy/strategic-information/loss-under-approval.md, Section 4. The exact play is that of exact_play.py
(marks lost with probability 1/20, every tie counted, every voter answers the average of all earlier
polls). Candidates without votes are left out when winners are computed; they win only if every
mark is lost. Three first polls are compared:
  honest   every voter approves what is above the mean of her utilities;
  score    the tallies are the total utilities;
  maximal  x gets one half of the voters plus half of its margin against the maximal lottery.

1. The family of separated_tallies.py with candidates added whom everybody values at 0: from the
   honest poll, with and without them, and from the other two.
2. Four candidates s1, s2, w, b, where b has the largest total and w is the Condorcet winner, from the
   score poll and from that of the maximal lottery; and in how many of the near ties of s2 with b,
   with nobody ahead of both, w is level with them (within one vote). An electorate in which voters
   who weigh ties of two alone are misled by the score poll is in score_start.py.
3. Random electorates with three candidates, 31 types of four voters, 40 with and 40 without a
   Condorcet winner: utility lost from each of the first polls and by the maximal lottery.

Needs numpy and scipy. Takes some minutes.
"""
import itertools
import sys
from fractions import Fraction

import numpy as np

from exact_play import winner_lottery
from leader_history import maximal_lottery

sys.path.insert(0, "../information")
from ballot_mistakes import best_replies, pmf_lost


def margins(U, size):
    return np.array([[size @ (np.sign(U[:, x] - U[:, y])) for y in range(U.shape[1])]
                     for x in range(U.shape[1])], float)


def first_poll(kind, U, size):
    n = size.sum()
    if kind == 'honest':
        return size @ (U > U.mean(1, keepdims=True) + 1e-12).astype(float)
    if kind == 'score':
        return size @ U
    M = margins(U, size)
    return n / 2 + M @ np.array(maximal_lottery(M)) / 2


def reply(V, size, c):
    """Exact best replies, among ballots without the least liked candidates."""
    live = [x for x in range(V.shape[1]) if c[x] > 0]
    out = np.zeros(V.shape[1])
    for row, s in zip(V, size):
        u = [int(row[x]) for x in live]
        free = [i for i in range(len(u)) if min(row) < u[i] < max(row)]
        ballots = []
        for t in itertools.product((0, 1), repeat=len(free)):
            b = [int(x == max(row)) for x in u]
            for i, a in zip(free, t):
                b[i] = a
            ballots.append(tuple(b))
        best = min(best_replies([c[x] for x in live], u, ballots), key=sum)
        out[live] += s * np.array(best)
    return out


def play(U, size, start, rounds=100):
    V = np.rint(U * 10**6).astype(int)
    total, cache, polls = np.array(start, float), {}, []
    for t in range(rounds):
        c = tuple(int(round(x)) for x in total / (t + 1))
        if c not in cache:
            cache[c] = reply(V, size, c)
        total = total + cache[c]
        polls.append(c)
    live = [x for x in range(U.shape[1]) if polls[-1][x] > 0]
    lot = np.zeros(U.shape[1])
    lot[live] = winner_lottery([polls[-1][x] for x in live])
    u = size @ U / size.sum()
    return polls, lot, u.max() - lot @ u


def ml_loss(U, size):
    u = size @ U / size.sum()
    return u.max() - np.array(maximal_lottery(margins(U, size))) @ u


def part1():
    for h, D in ((.1, 0), (.1, 9), (.25, 0), (.25, 3)):
        U = np.array([[0, h, 1], [h, 0, 1], [h, h, 0]] )
        U = np.hstack([U, np.zeros((3, D))])
        size = np.array([36, 40, 44])
        for kind in ('honest', 'score', 'maximal'):
            polls, lot, loss = play(U, size, first_poll(kind, U, size))
            print(f"1. h {h}, {D} added, {kind} start {polls[0][:3]}: last poll {polls[-1][:3]},"
                  f" moved {len(set(polls)) > 1}, loss {loss:.3f}, maximal lottery {ml_loss(U, size):.3f}", flush=True)


def level_too(c, s, b, w):
    """Share of the near ties of s and b on top in which w is level as well."""
    p = [pmf_lost(n) for n in c]
    two = three = 0
    for i, x in enumerate(p[s]):
        for j in (i - 1, i, i + 1):
            if not 0 <= j < len(p[b]):
                continue
            top = max(i, j)
            three += x * p[b][j] * sum(p[w][max(top - 1, 0):top + 1])
            two += x * p[b][j] * sum(p[w][:max(top - 1, 0)])
    return float(Fraction(three, two + three))


def part2():
    for n, h, v in ((200, .2, .5), (400, .2, .5), (400, .15, .35), (1000, .2, .5)):
        U = np.array([[0, h, v, 0], [h, 0, v, 0], [h, h, 0, 1]])
        size = np.array([.27 * n, .28 * n, .45 * n]).round().astype(int)
        for kind in ('score', 'maximal'):
            polls, lot, loss = play(U, size, first_poll(kind, U, size), 12)
            print(f"2. {n} voters, h {h}, v {v}, {kind} start: polls {polls[:3]} ... {polls[-1]}; loss {loss:.3f},"
                  f" maximal lottery {ml_loss(U, size):.3f}; near ties of s2 and b in which w is level:"
                  f" {level_too(polls[0], 1, 3, 2):.4f}", flush=True)


def part3(rng):
    for winner in (True, False):
        rows = []
        while len(rows) < 40:
            U = rng.random((31, 3))
            size = np.full(31, 4)
            p = np.array(maximal_lottery(margins(U, size)))
            if (p.max() > .999) != winner:
                continue
            rows.append([play(U, size, first_poll(k, U, size), 60)[2] for k in ('honest', 'score', 'maximal')]
                        + [ml_loss(U, size)])
        R = np.array(rows)
        print(f"3. 40 electorates {'with' if winner else 'without'} a Condorcet winner; mean loss from the honest,"
              f" score and maximal start {R[:, :3].mean(0).round(3)}, maximal lottery {R[:, 3].mean():.3f};"
              f" largest excess over it {(R[:, :3] - R[:, 3:]).max(0).round(3)};"
              f" starts differ by more than 0.01 in {(np.ptp(R[:, :3], axis=1) > .01).sum()}", flush=True)


if __name__ == '__main__':
    part1()
    part2()
    part3(np.random.default_rng(5))
