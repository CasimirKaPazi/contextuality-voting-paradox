"""Procedures without a fixed end: the floor at every stage, checked on random finite trees.

A staged procedure is a tree of histories. Every history carries a state, a lottery over the
alternatives, which is what would be enacted if the procedure stopped there. A history is
final, a chance history (a distribution over its successors) or a move history (every
participant chooses an action and the profile of actions gives the successor).

For a participant i with utility u, the floor holds at a history h if i has a strategy from h
such that, whatever the others do and whenever the procedure is stopped, the expected utility
of the state at the stop is at least the utility of the state at h. The script computes, by
backward induction with the stopping time chosen against i, whether the floor holds at every
history, and compares with the two local conditions:
  fair chance:  at a chance history the expected utility of the next state is at least that
                of the present one (for all utilities at once: the state is a martingale);
  safe action:  at a move history i has an action after which, whatever the others choose,
                the next state is at least as good for i as the present one.
Trees are drawn in four ways: with both conditions built in, with a chance history made
unfair, with the safe action taken away from one participant at one history, and without any
structure. Reported: that the floor holds at every history exactly when both local conditions
hold at every history, and, for the trees with both conditions, that when every participant
plays a safe action the state changes only to what all weakly prefer.
Used in notes/alignment/staged-procedures.md. Needs numpy. Seconds.
"""
import itertools
import sys
import numpy as np

M = 3  # alternatives


def lottery(rng): return rng.dirichlet(np.ones(M))


def build(rng, n, depth, kind, U, spoil):
    """Returns a nested dict. kind: 'good' builds both conditions in for the utilities U (n x M)."""
    def node(x, d):
        if d == 0: return dict(t="end", x=x)
        if rng.random() < 0.4:
            k = rng.integers(2, 4); p = rng.dirichlet(np.ones(k))
            if kind == "free": xs = [lottery(rng) for _ in range(k)]
            else:   # a mean-preserving spread of x
                xs = [lottery(rng) for _ in range(k - 1)]; last = (x - sum(q * y for q, y in zip(p, xs))) / p[-1]
                while (last < 0).any():
                    xs = [0.5 * (y + x) for y in xs]; last = (x - sum(q * y for q, y in zip(p, xs))) / p[-1]
                xs.append(last)
            return dict(t="chance", x=x, p=p, c=[node(y, d - 1) for y in xs])
        acts = [2] * n; c = {}
        for prof in itertools.product(*[range(a) for a in acts]):
            if kind == "free": y = lottery(rng)
            elif 0 in prof: y = x                      # action 0 keeps the state
            else:                                      # all agree: a state all weakly prefer, if one is drawn
                y = x
                for _ in range(20):
                    z = 0.5 * x + 0.5 * lottery(rng)
                    if (U @ z >= U @ x - 1e-12).all(): y = z; break
            c[prof] = node(y, d - 1)
        return dict(t="move", x=x, acts=acts, c=c)
    root = node(lottery(rng), depth)
    if spoil:
        # walk to a random history of the wanted type and spoil it
        want = "chance" if spoil == "chance" else "move"; pool = []
        def collect(h):
            if h["t"] == want: pool.append(h)
            for ch in (h["c"] if h["t"] == "chance" else h["c"].values() if h["t"] == "move" else []): collect(ch)
        collect(root)
        if pool:
            h = pool[rng.integers(len(pool))]
            if want == "chance": h["c"][0] = dict(t="end", x=lottery(rng))
            else:
                for prof in h["c"]:
                    if prof[0] == 0: h["c"][prof] = dict(t="end", x=lottery(rng))   # participant 0 loses the safe action
    return root


def floor_everywhere(h, i, u):
    """(guaranteed value from h with adversarial stopping, floor holds at h and below)."""
    here = u @ h["x"]
    if h["t"] == "end": return here, True
    if h["t"] == "chance":
        vals = [floor_everywhere(c, i, u) for c in h["c"]]
        nxt = sum(p * v for p, (v, _) in zip(h["p"], vals)); ok = all(o for _, o in vals)
    else:
        vals = {prof: floor_everywhere(c, i, u) for prof, c in h["c"].items()}; ok = all(o for _, o in vals.values())
        nxt = max(min(v for prof, (v, _) in vals.items() if prof[i] == a) for a in range(h["acts"][i]))
    return min(here, nxt), ok and nxt >= here - 1e-10


def local_everywhere(h, i, u):
    here = u @ h["x"]
    if h["t"] == "end": return True
    kids = h["c"] if h["t"] == "chance" else list(h["c"].values())
    if not all(local_everywhere(c, i, u) for c in kids): return False
    if h["t"] == "chance": return sum(p * (u @ c["x"]) for p, c in zip(h["p"], h["c"])) >= here - 1e-10
    return any(all(u @ c["x"] >= here - 1e-10 for prof, c in h["c"].items() if prof[i] == a) for a in range(h["acts"][i]))


def safe_play(h, U, rng):
    """Everyone plays a safe action for their own utility (the first one). Returns whether every change was a weak improvement for all, and the last state."""
    ok = True
    while h["t"] != "end":
        if h["t"] == "chance": h = h["c"][rng.choice(len(h["p"]), p=h["p"])]; continue
        prof = []
        for i in range(len(U)):
            safe = [a for a in range(h["acts"][i]) if all(U[i] @ c["x"] >= U[i] @ h["x"] - 1e-10 for pr, c in h["c"].items() if pr[i] == a)]
            prof.append(safe[-1])
        nxt = h["c"][tuple(prof)]; ok &= bool((U @ nxt["x"] >= U @ h["x"] - 1e-10).all()); h = nxt
    return ok, h["x"]


def main(N=300):
    rng = np.random.default_rng(4)
    for kind, spoil in (("good", None), ("good", "chance"), ("good", "move"), ("free", None)):
        agree = holds = total = 0; improve = True; gain = []
        for _ in range(N):
            n = int(rng.integers(2, 4)); U = rng.random((n, M)); root = build(rng, n, 4, kind, U, spoil)
            for i in range(n):
                f = floor_everywhere(root, i, U[i])[1]; l = local_everywhere(root, i, U[i])
                total += 1; agree += f == l; holds += f
            if kind == "good" and not spoil:
                for _ in range(20):
                    ok, last = safe_play(root, U, rng); improve &= ok; gain.append((U @ last - U @ root["x"]).sum())
        name = {None: "", "chance": ", one chance history made unfair", "move": ", one safe action removed"}[spoil]
        print(f"{'both conditions built in' if kind == 'good' else 'no structure'}{name}: floor at every history and local conditions at every history "
              f"agree for {agree} of {total} participants; the floor holds for {holds}")
        if gain: print(f"  under safe play every change was a weak improvement for all: {improve}; mean total gain {np.mean(gain):+.4f}")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 300)
