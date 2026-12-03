"""How badly can strategic approval voting with exact best replies turn out?

Uses the play of exact_play.py (31 voter types replicated four times, marks
lost with probability 1/20, exact best replies, voters recalling past polls).

1. Sixty random profiles with four candidates: welfare of the outcome (0 for a
   random candidate, 1 for the best), and the probability the outcome puts on
   the candidate with the lowest total utility, on a Condorcet loser, and on
   candidates ranked last by a majority of voters.
2. Searches for bad electorates, by changing one voter type at a time and
   keeping the change when the outcome is at least as bad. Two measures: the
   utility lost against the best candidate, per voter, as a fraction of the
   utility scale (three and four candidates); and the probability on a
   Condorcet loser (three candidates). For each electorate found, the same
   loss for the maximal lottery is printed beside it.

The searches are short (200 and 70 steps from one start) and can only show
what exists, not what does not.

Used in notes/alignment/strategy-and-maximal-lotteries.md, Section 6.
Needs numpy and scipy. Run time: about seven minutes.
"""
import numpy as np

from exact_play import margins, maximal_lottery, play, winner_lottery

SCALE = 4000


def describe(U):
    m = U.shape[1]
    M = margins([(tuple(np.argsort(-U[v])), 1) for v in range(len(U))], m)
    losers = [x for x in range(m) if all(M[x, y] < 0 for y in range(m) if y != x)]
    return M, U.sum(axis=0), (losers[0] if losers else None)


def measure(U, rounds=300):
    M, W, loser = describe(U)
    f = play(U, "exact", rounds=rounds)
    p = maximal_lottery(M)
    lost = (W.max() - f @ W) / (len(U) * SCALE)
    lost_ml = (W.max() - p @ W) / (len(U) * SCALE)
    return lost, (f[loser] if loser is not None else -1.0), f, W, loser, M, lost_ml


def search(m, steps, seed, which):
    rng = np.random.default_rng(seed)
    U = rng.integers(1, SCALE + 1, size=(31, m))
    current = measure(U)
    for _ in range(steps):
        V = U.copy()
        V[rng.integers(31)] = rng.integers(1, SCALE + 1, size=m)
        new = measure(V)
        if new[which] >= current[which]:
            U, current = V, new
    return U, measure(U, 600)


if __name__ == "__main__":
    np.set_printoptions(precision=3, suppress=True)
    print("1. sixty random profiles, four candidates")
    rng = np.random.default_rng(904)
    welfare, worst, loser_p, last_p, start = [], [], [], [], []
    for _ in range(60):
        U = rng.permutation(SCALE)[:31 * 4].reshape(31, 4) + 1
        M, W, loser = describe(U)
        f = play(U, "exact")
        scale = W.max() - W.mean()
        welfare.append((f @ W - W.mean()) / scale)
        worst.append(f[np.argmin(W)])
        if loser is not None:
            loser_p.append(f[loser])
        last = np.array([(np.argmin(U, axis=1) == x).sum() for x in range(4)])
        last_p.append(f[last > 15.5].sum())
        honest = 4 * (U > U.mean(axis=1, keepdims=True)).sum(axis=0)
        start.append((winner_lottery(tuple(int(x) for x in honest)) @ W - W.mean()) / scale)
    welfare = np.array(welfare)
    print(f"   welfare: mean {welfare.mean():.3f}, lowest {welfare.min():.3f},"
          f" below a random candidate in {(welfare < 0).sum()};"
          f" honest start {np.mean(start):.3f}")
    print(f"   on the candidate of lowest total utility: mean {np.mean(worst):.4f},"
          f" largest {np.max(worst):.3f}")
    print(f"   on a Condorcet loser ({len(loser_p)} profiles have one):"
          f" mean {np.mean(loser_p):.4f}, largest {np.max(loser_p):.3f}")
    print(f"   on candidates ranked last by a majority: largest {np.max(last_p):.3f}",
          flush=True)

    print("2. searches")
    for m, steps, which, name in ((3, 200, 0, "utility lost"),
                                  (4, 70, 0, "utility lost"),
                                  (3, 200, 1, "probability on a Condorcet loser")):
        U, (lost, on_loser, f, W, loser, M, lost_ml) = search(m, steps, 11, which)
        last = [int((np.argmin(U, axis=1) == x).sum()) for x in range(m)]
        print(f"   m={m}, searching for {name}: outcome {f}")
        print(f"      utility lost {lost:.3f} (maximal lottery {lost_ml:.3f});"
              f" total utilities {W}")
        print(f"      margins of the likeliest winner {M[np.argmax(f)]};"
              f" ranked last by {last}"
              + (f"; Condorcet loser gets {on_loser:.3f}" if loser is not None else ""),
              flush=True)
