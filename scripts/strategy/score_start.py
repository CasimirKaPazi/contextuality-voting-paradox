"""Honest score ballots against honest approval ballots, as a count and as a first poll.

Used in notes/strategy/strategic-information/loss-under-approval.md, Section 5. An honest score ballot with range R gives
every candidate her utility rounded to the nearest multiple of 1/R.

1. The honest count: utility lost per voter by the winner on random electorates (101 voters, five
   candidates, utilities uniform), for approval above the mean and for score with several ranges;
   the same with ten candidates added whom everybody values below 0.1; and the largest loss for
   given R by a linear program, against 1/R.
2. The family of honest_start.py with nine candidates added whom nobody values: the exact play from
   the honest approval poll and from the honest score poll with several ranges.
3. Voters who weigh ties of two candidates alone (Gumbel errors of scale 0.002, answers to the
   average of all earlier polls): an electorate in which the score poll leads to a bad poll, and the
   exact play of the same electorate, which counts ties of three.
4. Random electorates with three candidates and two added whom everybody values below 0.1 (31 types
   of four voters): loss of the exact play from both first polls and of the maximal lottery.

Needs numpy and scipy. Takes some minutes.
"""
import itertools

import numpy as np
from scipy.optimize import linprog

from honest_start import first_poll, level_too, ml_loss, play
from two_camps import gains


def score(U, R):
    return np.floor(U * R + .5) / R


def part1(rng):
    names = ['approval above the mean', 1, 2, 5, 10, 100]
    for added in (0, 10):
        loss = {k: [] for k in names}
        for _ in range(4000):
            U = np.hstack([rng.random((101, 5)), .1 * rng.random((101, added))])
            u = U.mean(0)
            for k in names:
                B = (U > U.mean(1, keepdims=True)) if k == names[0] else score(U, k)
                T = B.sum(0)
                top = np.isclose(T, T.max())
                loss[k].append(u.max() - u[top].mean())
        print(f"1. {added} added: mean and largest loss of the honest winner: "
              + '; '.join(f"{'score ' + str(k) if k != names[0] else k} {np.mean(v):.4f}, {np.max(v):.3f}"
                          for k, v in loss.items()))
    for R in (1, 2, 3, 5, 10):
        e = 1e-6
        pts = sorted({min(1, max(0, (j + d) / R)) for j in range(R + 1) for d in (-.5, .5 - e)} | {0, 1})
        c, g = [], []
        for a, b in itertools.product(pts, repeat=2):
            r = score(np.array([a, b]), R)
            c.append(a - b)
            g.append(r[1] - r[0])
        w = -linprog(c, A_ub=[g], b_ub=[0], A_eq=np.ones((1, len(c))), b_eq=[1]).fun
        print(f"1. range {R}: largest loss of the honest score winner {w:.4f}, 1/R = {1 / R:.4f}")


def part2():
    U = np.hstack([np.array([[0, .1, 1], [.1, 0, 1], [.1, .1, 0]]), np.zeros((3, 9))])
    size = np.array([36, 40, 44])
    for name, start in [('approval', first_poll('honest', U, size))] + [
            (f'score {R}', size @ score(U, R)) for R in (2, 5, 10, 100)]:
        polls, lot, loss = play(U, size, start)
        print(f"2. honest {name}: first poll {polls[0][:3]}, last {polls[-1][:3]}, loss {loss:.3f},"
              f" maximal lottery {ml_loss(U, size):.3f}", flush=True)


def replies_two(T, s, U):
    """Answers to ties of two with weights exp((T_x + T_y)/s); each row brought to its own scale."""
    m = len(T)
    P = np.zeros((m, m))
    for x in range(m):
        rest = [y for y in range(m) if y != x]
        P[x, rest] = np.exp((T[rest] - T[rest].max()) / s)
    return np.array([gains(P, u) > 0 for u in U])


def part3():
    e, h, v = .01, .05, .3
    U = np.array([[e, h, v, 0], [h, e, v, 0], [h, h, 0, 1], [h, h, 0, 0]])
    w = np.array([.2725, .2775, .30, .15])
    u = w @ U
    print(f"3. totals of s1, s2, w, b {u.round(3)}; w preferred to b by {w[:2].sum():.2f} against {w[2]:.2f},"
          f" to s1 by {w[:2].sum():.2f}")
    s, total, polls = .002, w @ U, []
    for t in range(2000):
        T = total / (t + 1)
        total = total + w @ replies_two(T, s, U)
        polls.append(T)
    a = int(polls[-1].argmax())
    print("3. ties of two: polls", *[p.round(3) for p in polls[:3]], '...', polls[-1].round(3),
          f"leader {'s1 s2 w b'.split()[a]}, loss {u.max() - u[a]:.3f}, the Condorcet winner w loses {u.max() - u[2]:.3f}")
    for n in (200, 400, 800):
        size = (w * n).round().astype(int)
        polls, lot, loss = play(U, size, first_poll('score', U, size), 15)
        print(f"3. exact play, {n} voters: polls {polls[:3]} ... {polls[-1]}, loss {loss:.3f},"
              f" maximal lottery {ml_loss(U, size):.3f}; near ties of s2 and b with w level"
              f" {level_too(polls[0], 1, 3, 2):.4f}", flush=True)


def part4(rng, want=30):
    rows = []
    for _ in range(want):
        U = np.hstack([rng.random((31, 3)), .1 * rng.random((31, 2))])
        size = np.full(31, 4)
        rows.append([play(U, size, first_poll(k, U, size), 30)[2] for k in ('honest', 'score')] + [ml_loss(U, size)])
    R = np.array(rows)
    print(f"4. {want} electorates: mean loss from honest approval, honest score {R[:, :2].mean(0).round(4)},"
          f" maximal lottery {R[:, 2].mean():.4f}; largest {R.max(0).round(3)};"
          f" starts differ by more than 0.01 in {(abs(R[:, 0] - R[:, 1]) > .01).sum()}")


if __name__ == '__main__':
    rng = np.random.default_rng(6)
    part1(rng)
    part2()
    part3()
    part4(rng)
