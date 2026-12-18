"""An electorate in which every first poll ends at the same bad poll, with a Condorcet winner last.

Used in notes/strategy/strategic-information/mean-with-memory.md, Section 3a. Three candidates c, x, y.
Under the rule of the mean a voter approves the better of the two first of the poll, and the last
one if it is better than the mean of the two others; voters answer the average of all earlier
polls (memory_of_the_mean.py). An end is a lottery over the last candidate that lies on the least
tallies only.

1. Six camps of 400 voters, with c the Condorcet winner and the candidate with the largest total:
   the tallies by the last candidate, the ends, and the play from the corners and 200 random starts.
2. The same electorate in exact play (one mark in 100 lost, every tie counted, memory) from the
   honest approval poll, the poll of total utilities, the poll of the maximal lottery and a poll
   with c far ahead; for supporters of c who value their second choice at 0.75 and at 0.6.
3. Random electorates (shares of the twelve classes: ranking, and middle candidate above or below
   the mean) with a Condorcet winner c: how often no end has c leading, and how often the only end is
   a resting poll with c last; the proposition that some end has c leading if one of the others would
   be approved by at most half when last; and whether the play from a poll with c ahead ends with c.

Needs numpy and scipy. Takes about two minutes.
"""
import itertools
import sys

import numpy as np

sys.path.insert(0, "../information")
from memory_of_the_mean import equilibria, matrix, run
from ties_of_three import bm, exact, set_rate
from honest_start import first_poll, margins, maximal_lottery

SIZE = np.array([84, 76, 70, 66, 54, 50])


def camps(second):
    """Utilities of c, x, y: two camps for c, two that rank c last, two that have c in the middle."""
    return np.array([[1, second, 0], [1, 0, second], [.9, 1, .96], [.9, .96, 1], [.4, 1, 0], [.4, 0, 1]])


def part1(rng):
    U, n = camps(.75), SIZE.sum()
    A = matrix(U, SIZE / n)
    u = SIZE @ U / n
    print("1. tallies of c, x, y (rows) when c, x, y is last (columns):")
    print((A * n).round(0))
    print("1. ends: " + "; ".join(f"last {q.round(3)}, tallies {(x * n).round(1)}" for q, x in equilibria(A)))
    print(f"1. total utilities {u.round(3)}; maximal lottery {np.round(maximal_lottery(margins(U, SIZE)), 3)};"
          f" loss of x {u.max() - u[1]:.3f}")
    starts = [np.eye(3)[i] for i in range(3)] + list(rng.random((200, 3)))
    far = max(np.abs(run(A, s, 20000)[0] - A[:, 0]).max() for s in starts)
    print(f"1. play from the corners and 200 random starts, 20,000 rounds: the average poll is within {far * n:.2f}"
          f" votes of {(A[:, 0] * n).round(0)}")


def part2():
    set_rate(100)
    for second in (.75, .6):
        U = camps(second)
        u = SIZE @ U / SIZE.sum()
        starts = {k: first_poll(k, U, SIZE) for k in ('honest', 'score', 'maximal')}
        starts['c far ahead'] = [300, 150, 100]
        for name, start in starts.items():
            total, c, cache, polls = np.array(start, float), np.array(start, float), {}, []
            for t in range(1, 151):
                key = tuple(int(round(v)) for v in c)
                if key not in cache:
                    cache[key] = exact(U, SIZE, key)
                polls.append(key)
                total += cache[key]
                c = total / (t + 1)
            W = bm.win_numerators([bm.pmf_lost(k) for k in key])
            win = np.array([float(v / sum(W)) for v in W])
            print(f"2. second choice at {second}, {name} start {polls[0]}: polls {polls[1]}, {polls[5]}, {polls[20]}, ...,"
                  f" {polls[-1]}; winners {win.round(3)}, loss {u.max() - win @ u:.3f}", flush=True)


RK = list(itertools.permutations(range(3)))
CL = [(r, m) for r in RK for m in (0, 1)]


def class_matrix(w):
    A, M = np.zeros((3, 3)), np.zeros((3, 3))
    for k, (r, m) in enumerate(CL):
        for z in range(3):
            x, y = [c for c in range(3) if c != z]
            if r[0] == z or (r[1] == z and m):
                A[z, z] += w[k]
            A[x if r.index(x) < r.index(y) else y, z] += w[k]
        for i, j in ((0, 1), (0, 2), (1, 2)):
            M[r[i], r[j]] += w[k]
            M[r[j], r[i]] -= w[k]
    return A, M


def part3(rng, N=100000):
    count = dict(winner=0, none=0, last=0, half=0, half_fails=0, some=0, held=0)
    for _ in range(N):
        k = rng.integers(3, 13)
        w = np.zeros(12)
        w[rng.choice(12, k, replace=False)] = rng.dirichlet(np.ones(k) * rng.choice([.3, 1, 3]))
        A, M = class_matrix(w)
        c = [x for x in range(3) if all(M[x, y] > 1e-6 for y in range(3) if y != x)]
        if not c:
            continue
        c = c[0]
        a, b = [x for x in range(3) if x != c]
        count['winner'] += 1
        E = equilibria(A)
        leads = [q for q, x in E if q[c] < 1e-9 and x[c] > min(x[a], x[b]) + 1e-9]
        if min(A[a, a], A[b, b]) <= .5:
            count['half'] += 1
            count['half_fails'] += not leads
        if not leads:
            count['none'] += 1
            count['last'] += len(E) == 1 and E[0][0][c] > 1 - 1e-9
        elif count['some'] < 3000:
            count['some'] += 1
            ok = True
            for order in ((a, b), (b, a)):
                s = np.zeros(3)
                s[c], s[order[0]], s[order[1]] = .9, .5, .1
                x = run(A, s, 3000)[0]
                ok &= x[c] >= x.max() - 1e-9
            count['held'] += ok
    print(f"3. {count['winner']} electorates with a Condorcet winner c: no end with c leading in {count['none']}, of which the"
          f" only end is a resting poll with c last in {count['last']}")
    print(f"3. one of the others approved by at most half when last: {count['half']}, without an end led by c: {count['half_fails']}")
    print(f"3. of {count['some']} with an end led by c, the play from a poll with c far ahead ends with c leading in {count['held']}")


if __name__ == '__main__':
    rng = np.random.default_rng(11)
    part1(rng)
    part2()
    part3(rng)
