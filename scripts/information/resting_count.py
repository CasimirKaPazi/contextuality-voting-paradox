"""What the count holds at a resting poll, in graded form (*The Smooth Model across Methods*, Section 6).

At resting polls of the smooth model (smooth_methods.py; impartial culture, 101 voters, precision 85,
the sincere starting poll only) for plurality, approval, Borda and instant runoff with three candidates:

1. For each pair of candidates, how well the voters' comparison can be read from their ballots.
   `misread`: the share of voters who are in the minority, on that pair, among the voters who cast
   the same ballot (zero exactly when the pair is revealed).  `residual`: the root mean square of what
   remains of the voters' comparison (+1 or -1) after the best linear reading of the count vectors of
   their ballots (zero exactly when the pair is certified on these voters).  Pairs with the winner of
   the poll and the other pair are listed apart.
2. For approval and Borda, the share of voters whose opposite (utilities negated), replying to the
   same poll with the same samples, casts the complementary ballot, and the rank of the sums over the
   pairs beyond a common vector (the number e of *Bounds from Criteria*, Proposition 4), for 6000 and
   for 60000 samples.

Run: python3 resting_count.py [PROFILES]   (default 6; about four minutes per profile).
"""
import itertools
import sys
import numpy as np
from smooth_methods import winners, VEC, profile, run, all_starts, best_replies
from irv_smooth import inversions

S_PREC = 85


def count_vectors(method, b):
    if method in ('approval', 'borda'):
        return np.array(VEC[method], float)[b]
    return np.eye(3 if method == 'plurality' else 6)[b]


def opposite(U, v, method, rng, K, delta=0.002):
    S = rng.dirichlet(S_PREC * v + 0.5, size=K)
    P = np.array([np.bincount(w, minlength=3) / K for w in winners(method, S, delta)])
    out = []
    for UU in (U, -U):
        EU = UU @ P.T
        best = []
        for j, u in enumerate(UU):
            cand = np.where(EU[j] >= EU[j].max() - 1e-12)[0]
            if method == 'approval':
                best.append(max(cand, key=lambda b: VEC['approval'][b] @ (u - u.mean())))
            else:
                best.append(min(cand, key=lambda b: inversions(u, b)))
        out.append(np.array(best))
    sums = count_vectors(method, out[0]) + count_vectors(method, out[1])
    sums = sums - sums.mean(1, keepdims=True)
    comp = float(np.mean(np.abs(sums).max(1) < 1e-9))
    return comp, int(np.linalg.matrix_rank(sums - sums.mean(0), tol=1e-9))


def main(profiles=6):
    rng = np.random.default_rng(11)
    read, opp = {}, {}
    for p in range(profiles):
        U = profile('ic', 101, rng)
        st = all_starts(U, p)
        for method in ('plurality', 'approval', 'borda', 'irv'):
            rest, w, v = run(U, method, st[method][0].copy(), S_PREC, np.random.default_rng(1000 * p))
            if not rest:
                continue
            b = best_replies(U, v, method, S_PREC, np.random.default_rng(7))
            M = np.column_stack([count_vectors(method, b), np.ones(len(U))])
            for i, j in itertools.combinations(range(3), 2):
                mu = np.sign(U[:, i] - U[:, j])
                r = mu - M @ np.linalg.lstsq(M, mu, rcond=None)[0]
                mis = sum(min((mu[b == g] > 0).sum(), (mu[b == g] < 0).sum()) for g in set(b))
                kind = 'with the winner' if w in (i, j) else 'other pair'
                read.setdefault((method, kind), []).append((mis / len(U), np.sqrt((r ** 2).mean())))
            if method in ('approval', 'borda'):
                for K in (6000, 60000):
                    opp.setdefault((method, K), []).append(opposite(U, v, method, np.random.default_rng(5), K))
    print('reading the comparisons from the ballots at resting polls (%d profiles, sincere start)' % profiles)
    for k in sorted(read):
        a = np.array(read[k])
        print('  %-10s %-16s pairs %2d   misread %.2f   residual %.2f' % (k[0], k[1], len(a), a[:, 0].mean(),
                                                                         a[:, 1].mean()))
    print('opposite voters')
    for k in sorted(opp):
        a = np.array(opp[k])
        print('  %-10s samples %6d   polls %d   complementary %.2f   e (mean) %.2f' % (k[0], k[1], len(a),
                                                                                      a[:, 0].mean(), a[:, 1].mean()))


if __name__ == '__main__':
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 6)
