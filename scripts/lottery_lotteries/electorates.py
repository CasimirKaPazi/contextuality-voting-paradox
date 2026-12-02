"""Certificate search (certificates.py) on random electorates in general position: every voter ranks the three candidates strictly,
with utilities 1, m, 0 and m = k/97 for a random k; weights random integers.
Run: python3 electorates.py SEED COUNT DEPTH CAP   (for example 2 200 3 40; about two seconds per electorate)
With a fifth argument "narrow": three groups of weight 10 and one small group, as in the counterexample."""
import sys, time, random, itertools
import numpy as np
sys.path.insert(0, ".")
from certificates import search

def electorate(rng, nv):
    U, W = [], []
    for _ in range(nv):
        order = rng.sample(range(3), 3); u = [0.0] * 3
        u[order[0]] = 1.0; u[order[1]] = rng.randrange(8, 90) / 97
        U.append(tuple(u)); W.append(rng.randrange(1, 13))
    return U, W

if __name__ == "__main__":
    seed, count, depth, cap = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    narrow = len(sys.argv) > 5 and sys.argv[5] == "narrow"
    rng = random.Random(seed); t0 = time.time(); best = (1, None)
    for t in range(count):
        U, W = electorate(rng, 4 if narrow else rng.choice((3, 4, 4, 5)))
        if narrow: W = [10, 10, 10, rng.choice((1, 1, 2, 3, 5))]
        v, cert = search(U, W, depth=depth, cap=cap)
        best = min(best, (v, (U, W)), key=lambda z: z[0])
        flag = "CERTIFICATE" if v < -1e-7 else ""
        print(f"{t:3d} voters {len(U)} min max F = {v:+.6f} {flag} {U if flag else ''} {W if flag else ''}", flush=True)
    print("least:", best, "time", round(time.time() - t0))
