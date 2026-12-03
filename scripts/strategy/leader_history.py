"""Strategic approval voting with a memory of polls, and the maximal lottery.

Voters have strict rankings. A poll names a leader L and a challenger R. A
voter who answers a poll by the leader rule (Laslier 2009) approves every
candidate she prefers to L, and approves L if she prefers L to R. In each
round every voter recalls one earlier poll, drawn uniformly from the history,
and answers it; the electorate is large, so scores equal their expectations.
The two highest scores give the next poll.

1. Cyclic profiles: long-run frequencies of the winner against the maximal
   lottery, for three variants: voters recall a poll from the history; voters
   answer only the latest poll; voters recall a leader from the history and
   draw the challenger independently from the other past leaders.
2. Random profiles of 31 voters with 3 to 6 candidates: largest difference
   between the frequencies (history variant) and the maximal lottery.
3. One cyclic profile: the difference as the number of rounds grows, and the
   two parts g and h of the score (see the note).

4. Away from the leader rule. Voters have utilities, and weigh a candidate
   other than the leader against a mixture of leader and challenger, with a
   fixed weight on the challenger (weight 0 is the leader rule). On profiles
   without a Condorcet winner: how often the frequencies stay near the
   maximal lottery, and how often the play locks on one candidate.

Used in notes/alignment/strategy-and-maximal-lotteries.md.
Needs numpy and scipy. Run time: about a minute.
"""
import numpy as np
from scipy.optimize import linprog


def margins(profile, m):
    """M[x, y] = voters preferring x to y minus voters preferring y to x."""
    M = np.zeros((m, m))
    for ranking, weight in profile:
        pos = {c: i for i, c in enumerate(ranking)}
        for x in range(m):
            for y in range(m):
                if pos[x] < pos[y]:
                    M[x, y] += weight
                    M[y, x] -= weight
    return M


def maximal_lottery(M):
    m = len(M)
    c = np.zeros(m + 1)
    c[-1] = -1
    res = linprog(c, A_ub=np.hstack([-M.T, np.ones((m, 1))]), b_ub=np.zeros(m),
                  A_eq=[[1] * m + [0]], b_eq=[1],
                  bounds=[(0, None)] * m + [(None, None)])
    return res.x[:m]


def history(M, n, rounds, full=False):
    """Voters recall a past poll (leader, challenger)."""
    m = len(M)
    N = (n + M) / 2
    np.fill_diagonal(N, 0)
    polls = np.ones((m, m))
    np.fill_diagonal(polls, 0)
    wins = np.zeros(m)
    for _ in range(rounds):
        p = polls / polls.sum()
        score = N @ p.sum(axis=1) + (p * N).sum(axis=1)
        order = np.argsort(-score)
        polls[order[0], order[1]] += 1
        wins[order[0]] += 1
    return (wins / rounds, polls / polls.sum()) if full else wins / rounds


def latest_only(M, n, rounds):
    """Voters answer the latest poll."""
    m = len(M)
    N = (n + M) / 2
    L, R = 0, 1
    wins = np.zeros(m)
    for _ in range(rounds):
        score = np.array([N[x, L] if x != L else N[L, R] for x in range(m)])
        order = np.argsort(-score)
        L, R = order[0], order[1]
        wins[L] += 1
    return wins / rounds


def independent_challenger(M, n, rounds):
    """Voters recall a past leader; the challenger is another past leader."""
    m = len(M)
    count = np.ones(m)
    for _ in range(rounds):
        q = count / count.sum()
        score = n / 2 + (M @ q) / (2 * (1 - q))
        count[np.argmax(score)] += 1
    return count / count.sum()


def mixture_scores(U, weight):
    """S[L, R, x]: voters approving x at the poll (L, R)."""
    n, m = U.shape
    S = np.zeros((m, m, m))
    for L in range(m):
        for R in range(m):
            if L == R:
                continue
            threshold = (1 - weight) * U[:, L] + weight * U[:, R]
            for x in range(m):
                S[L, R, x] = ((U[:, L] > U[:, R]).sum() if x == L
                              else (U[:, x] > threshold).sum())
    return S


def history_from_scores(S, rounds):
    m = len(S)
    polls = np.ones((m, m))
    np.fill_diagonal(polls, 0)
    wins = np.zeros(m)
    for _ in range(rounds):
        score = np.tensordot(polls / polls.sum(), S, axes=([0, 1], [0, 1]))
        order = np.argsort(-score)
        polls[order[0], order[1]] += 1
        wins[order[0]] += 1
    return wins / rounds


if __name__ == "__main__":
    np.set_printoptions(precision=3, suppress=True)
    print("1. cyclic profiles (a voters ABC, b voters BCA, c voters CAB)")
    for a, b, c in ((4, 3, 2), (5, 4, 2), (7, 6, 5), (3, 3, 3)):
        prof = [((0, 1, 2), a), ((1, 2, 0), b), ((2, 0, 1), c)]
        M = margins(prof, 3)
        n = a + b + c
        print(f"   {a},{b},{c}: maximal lottery   {maximal_lottery(M)}")
        print(f"          history           {history(M, n, 20000)}")
        print(f"          latest poll only  {latest_only(M, n, 3000)}")
        print(f"          indep. challenger {independent_challenger(M, n, 20000)}")

    print("2. random profiles, 31 voters: largest difference to the lottery")
    rng = np.random.default_rng(11)
    for m in (3, 4, 5, 6):
        errs, cyclic = [], 0
        for _ in range(60):
            prof = [(tuple(rng.permutation(m)), 1) for _ in range(31)]
            M = margins(prof, m)
            p = maximal_lottery(M)
            cyclic += p.max() < 0.999
            errs.append(np.abs(history(M, 31, 20000) - p).max())
        print(f"   m={m}: 60 profiles, {cyclic} without a Condorcet winner,"
              f" median {np.median(errs):.4f}, worst {max(errs):.4f}")

    print("3. profile 7,6,5 as rounds grow")
    M = margins([((0, 1, 2), 7), ((1, 2, 0), 6), ((2, 0, 1), 5)], 3)
    p = maximal_lottery(M)
    for rounds in (1000, 10000, 100000, 400000):
        f, polls = history(M, 18, rounds, full=True)
        print(f"   {rounds:>6}: {f}  difference {np.abs(f - p).max():.5f}")
    q = polls.sum(axis=1)
    print("   poll frequencies (rows leader, columns challenger)")
    print("   " + str(polls).replace("\n", "\n   "))
    print(f"   g = {M @ q}   h = {(polls * M).sum(axis=1)}")

    print("4. away from the leader rule: 40 profiles without a Condorcet")
    print("   winner, 31 voters with random utilities, 6000 rounds")
    for m in (3, 4, 5):
        rng = np.random.default_rng(5)
        cases = []
        while len(cases) < 40:
            U = rng.random((31, m))
            prof = [(tuple(np.argsort(-U[v])), 1) for v in range(31)]
            p = maximal_lottery(margins(prof, m))
            if p.max() < 0.999:
                cases.append((U, p))
        for weight in (0, 0.05, 0.1, 0.25):
            fs = [history_from_scores(mixture_scores(U, weight), 6000)
                  for U, _ in cases]
            near = sum(np.abs(f - p).max() < 0.03
                       for f, (_, p) in zip(fs, cases))
            locked = sum(f.max() > 0.99 for f in fs)
            print(f"   m={m} weight {weight}: {near} near the lottery,"
                  f" {locked} locked on one candidate")
