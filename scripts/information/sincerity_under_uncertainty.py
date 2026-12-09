"""How many voters would cast their sincere ballot if everyone were expected to?

Checks for the question "sincerity near ties, and what the ballot leaves room for" (roadmap,
thread H) and for *Cooperation and Regard* (notes/alignment/cooperation-and-regard.md,
Section 3.3).

The smooth model of smooth_methods.py: 101 voters with utilities for three candidates
(impartial culture with random utilities, or a two-dimensional spatial model), a poll as a
vector of shares of ballots, beliefs drawn from a Dirichlet distribution around the poll with
precision s, and the ballot with the highest expected utility when added with weight 0.002;
ties go to the most sincere ballot. Here the poll is the sincere one, and nothing is iterated:
for each method, profile and precision the script records

  the share of voters whose best reply to the sincere poll is their sincere ballot (plurality:
  the first choice; approval: the candidates above the voter's mean utility; Borda, instant
  runoff, BTR-plurality: the ranking);
  the share of voters whose ballot matters, that is, changes the expected utility for some
  choice of ballot (where it does not, the sincere ballot is the best reply by the rule for
  ties and shows no incentive); and the share of sincere best replies among these;
  how much the outcome is in doubt: one minus the probability of the most likely winner.

Asserted, for the share of sincere best replies among voters whose ballot matters:
  1. Impartial culture: for every method it falls from s = 20 to 85 to 340, and is higher at
     s = 5 than at s = 340.
  2. Spatial model: at s = 340 the ballot matters for fewer than six voters in ten under every
     method; the share is lower at s = 340 than at s = 5 for plurality, approval, Borda and
     instant runoff, and higher for BTR-plurality.
  3. At s = 5, in both models, it is higher for plurality than for approval, and lowest for
     Borda.

Run: python3 sincerity_under_uncertainty.py   (under a minute)
"""
import numpy as np
from irv_smooth import RANK, profile
from irv_smooth import sincere as rank_sincere
from additive_smooth import VEC, sincere as add_sincere
from smooth_methods import METHODS, winners, best_replies


PRECISIONS = (5, 20, 85, 340)


def sincere_poll(U, method):
    if method in ('approval', 'borda'):
        return add_sincere(U, method)
    return rank_sincere(U, 'plurality' if method == 'plurality' else 'irv')


def sincere_ballots(U, method):
    if method == 'plurality':
        return np.argmax(U, 1)
    if method == 'approval':
        return np.array([int(''.join(str(int(x > u.mean())) for x in u), 2) for u in U])
    return np.array([RANK.index(tuple(np.argsort(-u))) for u in U])


def main(profiles=40):
    res = {}
    for model in ('ic', 'spatial'):
        rng = np.random.default_rng(11)
        Us = [profile(model, 101, rng) for _ in range(profiles)]
        for m in METHODS:
            for s in PRECISIONS:
                sinc = act = dbt = 0.0
                n_act = 0
                for p, U in enumerate(Us):
                    v = sincere_poll(U, m)
                    S = np.random.default_rng(7000 + p).dirichlet(s * v + 0.5, size=6000)
                    P = np.array([np.bincount(w, minlength=3) / 6000 for w in winners(m, S, 0.002)])
                    EU = U @ P.T
                    matters = EU.max(1) - EU.min(1) > 1e-12
                    b = best_replies(U, v, m, s, np.random.default_rng(7000 + p))
                    same = b == sincere_ballots(U, m)
                    sinc += same.mean() / profiles
                    act += same[matters].sum()
                    n_act += matters.sum()
                    w0 = winners(m, S, 0.0)[0]
                    dbt += (1 - np.bincount(w0, minlength=3).max() / 6000) / profiles
                share_matters = n_act / (profiles * 101)
                among = act / n_act if n_act else float('nan')
                res[model, m, s] = (sinc, share_matters, among)
                print(f"{model:8s} {m:9s} s = {s:3d}: outcome in doubt {dbt:.3f}; sincere best replies "
                      f"{sinc:.3f}; voters whose ballot matters {share_matters:.3f}, of these "
                      f"sincere {among:.3f}", flush=True)
    A = lambda model, m, s: res[model, m, s][2]
    for m in METHODS:
        assert A('ic', m, 20) > A('ic', m, 85) > A('ic', m, 340) < A('ic', m, 5)
        assert res['spatial', m, 340][1] < 0.6
        assert (A('spatial', m, 340) < A('spatial', m, 5)) == (m != 'btr')
    for model in ('ic', 'spatial'):
        assert A(model, 'plurality', 5) > A(model, 'approval', 5)
        assert all(A(model, 'borda', 5) <= A(model, m, 5) for m in METHODS)
    print("all checks passed")


if __name__ == "__main__":
    main()
