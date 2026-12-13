"""The leader rule with a memory of the last W polls: no bound on the loss.

Used in notes/alignment/bounds-on-the-loss.md, Proposition 5.  The electorate
is the family of loss_bounds.py: k voters, candidates x_0, ..., x_{k-1} and S;
voter i ranks x_i, x_{i-1}, ..., x_{i-r+1}, then S, then the rest in
descending order, with utility 1 for her first r, 1 - eta for S and 0 for the
rest.  Every voter recalls one of the last W polls, each with equal weight
(fewer while fewer exist), and answers it by the leader rule.

Checked here, in whole numbers:

1.  If r > (W + 3)/2, k > 2W + 1 and k > 2r, then from the poll (x_0, x_1)
    the poll of round t is (x_t, x_{t+1}), at every round, with the scores of
    the proof; S is the Condorcet winner and never leads.  The loss of the
    leaders' lottery is 1 - eta - r/k.
2.  With r one smaller than the proposition asks, what happens (S may or may
    not take the lead).
3.  Memory that fades by a factor lam per round, and half of the voters
    answering the latest poll: the same family with larger r, in floating
    point; where S is kept out and the loss.

Needs numpy.
"""
import numpy as np


def counts(k, r):
    """C[b, x] = number of voters who prefer b to x; S has index k."""
    pos = np.zeros((k, k + 1), dtype=int)       # pos[v, x] = place of x for voter v
    for v in range(k):
        for d in range(k):
            pos[v, (v - d) % k] = d if d < r else d + 1
        pos[v, k] = r
    return (pos[:, :, None] < pos[:, None, :]).sum(axis=0)


def window_play(k, r, W, rounds):
    """Exact play; returns the list of polls and whether the invariant held."""
    C = counts(k, r)
    polls = [(0, 1)]
    ok = True
    for t in range(rounds):
        mem = polls[-W:]
        score = np.zeros(k + 1, dtype=int)      # W' * k times the score
        for L, R in mem:
            s = C[:, L].copy()
            s[L] = C[L, R]
            score += s
        order = np.argsort(-score, kind='stable')
        L, R = int(order[0]), int(order[1])
        strict = score[order[0]] > score[order[1]] > score[order[2]]
        j = t % k
        if (L, R) != ((j + 1) % k, (j + 2) % k) or not strict:
            ok = False
        if ok:
            Wp = len(mem)
            # the scores of the proof, times W' k
            want_next = Wp * k - Wp * (Wp + 1) // 2
            assert score[(j + 1) % k] == want_next, (k, r, W, t)
            assert score[k] == Wp * (k - r)
            assert score[(j + 2) % k] == want_next - Wp
        polls.append((L, R))
    return polls, ok


def float_play(k, r, lam=None, half=False, rounds=4000):
    C = counts(k, r) / k
    m = k + 1
    wl = np.zeros(m); own = np.zeros(m); tot = 1.0
    last = (0, 1)
    wl[0] = 1.0; own[0] = C[0, 1]
    wins = np.zeros(m)
    for t in range(rounds):
        score = (C @ wl + own) / tot
        if half:
            s2 = C[:, last[0]].copy(); s2[last[0]] = C[last[0], last[1]]
            score = 0.5 * score + 0.5 * s2
        order = np.argsort(-score, kind='stable')
        L, R = int(order[0]), int(order[1])
        if lam is not None:
            wl *= lam; own *= lam; tot *= lam
        wl[L] += 1; own[L] += C[L, R]; tot += 1
        last = (L, R)
        if t >= rounds // 2:
            wins[L] += 1
    return wins / wins.sum()


def main():
    ok = True
    print("1. Window of W polls, r = floor((W + 3)/2) + 1 favourites:")
    for W in range(1, 13):
        r = (W + 3) // 2 + 1
        for k in sorted({max(2 * W + 2, 2 * r + 1), 3 * W + 7, 60}):
            if not (k > 2 * W + 1 and k > 2 * r):
                continue
            C = counts(k, r)
            cw = all(C[k, x] > C[x, k] for x in range(k))
            polls, good = window_play(k, r, W, 3 * k + 5)
            never = all(L != k for L, _ in polls)
            ok &= good and cw and never
            if k == 60 or W in (1, 10):
                print("   W = %2d, r = %d, k = %2d: polls (x_t, x_t+1) at every round %s, S Condorcet winner %s, S never leads %s, loss -> 1 - eta - %.3f"
                      % (W, r, k, good, cw, never, r / k))
    print("   all cases: %s" % ok)

    print("2. One favourite fewer than the proposition asks (k = 60): does S ever lead?")
    row = []
    for W in range(1, 13):
        r = (W + 3) // 2
        polls, good = window_play(60, r, W, 200)
        row.append("W=%d r=%d: %s" % (W, r, "yes" if any(L == 60 for L, _ in polls) else "no"))
    print("   " + "; ".join(row))

    print("3. Other memories, same family (frequency of S in the second half, loss with eta = 0):")
    for lam, k, r in ((0.9, 200, 12), (0.9, 200, 8), (0.99, 800, 110), (0.99, 800, 80)):
        q = float_play(k, r, lam=lam)
        print("   fading %.2f, k = %d, r = %d: S leads %.2f, loss %.3f" % (lam, k, r, q[k], (1 - q[k]) * (1 - r / k)))
    for k, r in ((200, 90), (200, 60), (200, 45), (400, 110)):
        q = float_play(k, r, half=True)
        print("   half latest, k = %d, r = %d: S leads %.2f, loss %.3f" % (k, r, q[k], (1 - q[k]) * (1 - r / k)))
    q = float_play(200, 90, rounds=16000)
    print("   all polls (base), k = 200, r = 90, 16000 rounds: S leads %.2f" % q[200])
    ok &= q[200] > 0.99
    print("all checks passed" if ok else "A CHECK FAILED")


if __name__ == "__main__":
    main()
