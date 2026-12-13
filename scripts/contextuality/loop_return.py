"""Probabilistic models of a loop of contexts: the run that returns.

A loop has variables x_0, ..., x_{n-1} with finite value sets and contexts
{x_i, x_{i+1}} (indices mod n).  A model gives a distribution e_i on each
context, with equal marginals on shared variables.

Checked here (see notes/loops/runs-models-grounds.md, Section 4):

1.  Models are channels with a lottery left in place: e_i = pi_i (x) K_i, the
    marginals agree exactly when pi_{i+1} = pi_i K_i around the loop, so pi_0
    is left in place by the product K_0 ... K_{n-1}.  Random channels and a
    stationary lottery of their product give a model.
2.  The noncontextual fraction (largest mass of a subdistribution on global
    assignments whose marginals lie below the model) equals the largest
    probability, over all laws of a path x_0, ..., x_n with the model's
    distributions on consecutive pairs, that x_n = x_0.  Both by linear
    programming, on random models.
3.  The path that draws each step from the one before (the Markov path)
    returns with probability sum_x pi(x) K(x, x), which is at most that
    maximum and can be smaller.
4.  For two values and uniform marginals, with a_i the probability that
    x_i = x_{i+1}: the fraction is min(1, min over sets S of odd size of
    sum_{i not in S} (1 - a_i) + sum_{i in S} a_i).
5.  Examples: the Liar, the loop of four contexts at the quantum bound,
    independent contexts.

Needs numpy and scipy.
"""
import itertools
import numpy as np
from scipy.optimize import linprog


def random_model(n, sizes, rng):
    """Channels K_i and a lottery left in place by their product."""
    Ks = [rng.dirichlet(np.ones(sizes[(i + 1) % n]), size=sizes[i]) for i in range(n)]
    K = np.eye(sizes[0])
    for M in Ks:
        K = K @ M
    w, v = np.linalg.eig(K.T)
    pi = np.real(v[:, np.argmin(np.abs(w - 1))])
    pi = pi / pi.sum()
    es, p = [], pi
    for M in Ks:
        es.append(p[:, None] * M)
        p = p @ M
    return es, Ks, pi, K, np.abs(p - pi).max()


def consistent(es):
    n = len(es)
    return max(np.abs(es[i].sum(axis=0) - es[(i + 1) % n].sum(axis=1)).max() for i in range(n))


def nc_fraction(es):
    n = len(es)
    sizes = [e.shape[0] for e in es]
    assigns = list(itertools.product(*[range(s) for s in sizes]))
    rows, rhs = [], []
    for i in range(n):
        j = (i + 1) % n
        for a in range(sizes[i]):
            for b in range(sizes[j]):
                rows.append([1.0 if (g[i] == a and g[j] == b) else 0.0 for g in assigns])
                rhs.append(es[i][a, b])
    res = linprog(-np.ones(len(assigns)), A_ub=np.array(rows), b_ub=np.array(rhs), bounds=(0, None))
    return abs(res.fun)


def best_return(es):
    """Largest probability that x_n = x_0 over laws of paths (x_0, ..., x_n)
    with e_i on (x_i, x_{i+1})."""
    n = len(es)
    sizes = [e.shape[0] for e in es] + [es[0].shape[0]]
    paths = list(itertools.product(*[range(s) for s in sizes]))
    rows, rhs = [], []
    for i in range(n):
        for a in range(sizes[i]):
            for b in range(sizes[i + 1]):
                rows.append([1.0 if (p[i] == a and p[i + 1] == b) else 0.0 for p in paths])
                rhs.append(es[i][a, b])
    c = -np.array([1.0 if p[0] == p[n] else 0.0 for p in paths])
    res = linprog(c, A_eq=np.array(rows), b_eq=np.array(rhs), bounds=(0, None))
    return abs(res.fun)


def binary_cycle(a):
    return [np.array([[x / 2, (1 - x) / 2], [(1 - x) / 2, x / 2]]) for x in a]


def binary_formula(a):
    n = len(a)
    best = 1.0
    for k in range(1, n + 1, 2):
        for S in itertools.combinations(range(n), k):
            best = min(best, sum(a[i] if i in S else 1 - a[i] for i in range(n)))
    return best


def main():
    rng = np.random.default_rng(7)
    ok = True

    worst_cons = worst_eq = 0.0
    gap = 0.0
    below_one = 0
    for t in range(60):
        n = int(rng.integers(3, 5))
        sizes = [int(rng.integers(2, 4)) for _ in range(n)]
        es, Ks, pi, K, err = random_model(n, sizes, rng)
        worst_cons = max(worst_cons, err, consistent(es))
        f, r = nc_fraction(es), best_return(es)
        worst_eq = max(worst_eq, abs(f - r))
        markov = float(np.sum(pi * np.diag(K)))
        ok &= markov <= r + 1e-9
        gap = max(gap, r - markov)
        below_one += f < 1 - 1e-7
    print("60 random models (3 or 4 variables, 2 or 3 values):")
    print("  channels with a lottery left in place give a model, largest error %.1e" % worst_cons)
    print("  noncontextual fraction = largest return probability, largest difference %.1e" % worst_eq)
    print("  the Markov path returns less often by up to %.3f; contextual models: %d" % (gap, below_one))
    ok &= worst_cons < 1e-9 and worst_eq < 1e-7

    # sharper random models: channels near permutations
    worst_eq2 = 0.0
    below2 = 0
    for t in range(60):
        n = int(rng.integers(3, 5))
        s = int(rng.integers(2, 4))
        Ks = []
        for i in range(n):
            P = np.eye(s)[rng.permutation(s)]
            Ks.append(0.85 * P + 0.15 * rng.dirichlet(np.ones(s), size=s))
        K = np.linalg.multi_dot(Ks) if n > 1 else Ks[0]
        w, v = np.linalg.eig(K.T)
        pi = np.real(v[:, np.argmin(np.abs(w - 1))]); pi /= pi.sum()
        es, p = [], pi
        for M in Ks:
            es.append(p[:, None] * M); p = p @ M
        f, r = nc_fraction(es), best_return(es)
        worst_eq2 = max(worst_eq2, abs(f - r)); below2 += f < 1 - 1e-7
    print("60 models with channels near permutations: largest difference %.1e, contextual: %d" % (worst_eq2, below2))
    ok &= worst_eq2 < 1e-7 and below2 > 0

    worst_bin = 0.0
    for t in range(200):
        n = int(rng.integers(2, 7))
        a = rng.random(n)
        worst_bin = max(worst_bin, abs(nc_fraction(binary_cycle(a)) - binary_formula(a)))
    print("two values, uniform marginals, 200 random cycles of 2 to 6 contexts: formula against LP, largest difference %.1e" % worst_bin)
    ok &= worst_bin < 1e-7

    print("examples (noncontextual fraction):")
    print("  the Liar, one certain flip and one certain copy:   %.4f" % nc_fraction(binary_cycle([1.0, 0.0])))
    t = (2 + np.sqrt(2)) / 4
    print("  four contexts, agreement cos^2(pi/8), one reversed: %.4f  (formula %.4f)" % (nc_fraction(binary_cycle([t, t, t, 1 - t])), binary_formula([t, t, t, 1 - t])))
    print("  three comparisons that always agree in pairs:        %.4f" % nc_fraction(binary_cycle([1.0, 1.0, 1.0])))
    print("  three comparisons of which each pair always differs: %.4f" % nc_fraction(binary_cycle([0.0, 0.0, 0.0])))
    indep = [np.full((3, 3), 1 / 9)] * 3
    print("  independent uniform contexts on three values: fraction %.4f, Markov path returns with 1/3" % nc_fraction(indep))
    print("all checks passed" if ok else "A CHECK FAILED")


if __name__ == "__main__":
    main()
