"""Forms without a rational diagonal as a satisfiability problem.
(Working note "A tight form without a rational diagonal", Sections 3 and 5a.)

Variables: the outcome of each cell, and for each line the set of outcomes it holds.
For each player and each pair of strict orders (P, Q), some line of the player must
be a strict Nash strategy: with y the opponent's favourite outcome in the line, no
cell of the line holding y lies in a crossing line that holds an outcome the player
prefers to y.  All k outcomes must occur.  A form without a rational diagonal is
tight (Walls and Strategy, Proposition 5), so tightness is not encoded.

    python3 sat_search.py SOLVER n m k veto      first row and first column constant c
    python3 sat_search.py SOLVER n m k noveto    no constant column, and player 1 does
                                                 not force every outcome

SOLVER is a SAT solver that reads DIMACS and prints a model in the usual format
(CaDiCaL, Kissat, MiniSat-like with `v` lines).  A form with fewer lines can be padded
by repeating lines, so "unsatisfiable" at n x m covers all smaller sizes.  A form
without a common veto has a player who forces nothing; up to exchanging the players
this is player 2, which is the case `noveto`.

Results (CaDiCaL):
  k = 3, veto:   6 x 6 satisfiable; 5 x 51 unsatisfiable (seconds).
  k = 4, veto:   12 x 12 unsatisfiable (minutes); 20 x 20 satisfiable.
  k = 4, noveto: 12 x 12 unsatisfiable (an hour); superseded by Theorem A' of the
                 note, see no_veto_witnesses.py.
"""
import sys, subprocess, tempfile, os
from itertools import permutations


def encode(n, m, k, mode):
    count = 0

    def new():
        nonlocal count
        count += 1
        return count

    x = [[[new() for o in range(k)] for s in range(m)] for r in range(n)]
    # holds[0][r][o]: row r holds o;  holds[1][s][o]: column s holds o
    holds = [[[new() for o in range(k)] for r in range(n)], [[new() for o in range(k)] for s in range(m)]]
    cl = []
    for r in range(n):
        for s in range(m):
            cl.append([x[r][s][o] for o in range(k)])
            for o in range(k):
                for o2 in range(o):
                    cl.append([-x[r][s][o], -x[r][s][o2]])
                cl.append([-x[r][s][o], holds[0][r][o]])
                cl.append([-x[r][s][o], holds[1][s][o]])
    for r in range(n):
        for o in range(k):
            cl.append([-holds[0][r][o]] + [x[r][s][o] for s in range(m)])
    for s in range(m):
        for o in range(k):
            cl.append([-holds[1][s][o]] + [x[r][s][o] for r in range(n)])
    for o in range(k):
        cl.append([x[r][s][o] for r in range(n) for s in range(m)])
    if mode == 'veto':
        cl += [[x[0][s][0]] for s in range(m)] + [[x[r][0][0]] for r in range(n)]
    else:
        for s in range(m):
            for o in range(k):
                cl.append([-x[r][s][o] for r in range(n)])
        unforced = [new() for o in range(k)]
        cl.append(unforced)
        for o in range(k):
            for r in range(n):
                cl.append([-unforced[o]] + [-x[r][s][o] for s in range(m)])
    orders = list(permutations(range(k)))
    for player in (0, 1):
        own, other = (n, m) if player == 0 else (m, n)
        cell = (lambda a, b: x[a][b]) if player == 0 else (lambda a, b: x[b][a])
        for P in orders:
            rp = {o: i for i, o in enumerate(P)}
            for Q in orders:
                rq = {o: i for i, o in enumerate(Q)}
                safe = []
                for a in range(own):
                    u = new()
                    safe.append(u)
                    for y in range(k):
                        liked_more = [holds[player][a][o] for o in range(k) if rq[o] < rq[y]]
                        for o in range(k):
                            if rp[o] < rp[y]:
                                for b in range(other):
                                    cl.append([-u, -cell(a, b)[y], -holds[1 - player][b][o]] + liked_more)
                cl.append(safe)
    return count, cl, x


def main():
    solver, n, m, k, mode = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
    assert mode in ('veto', 'noveto')
    count, cl, x = encode(n, m, k, mode)
    with tempfile.NamedTemporaryFile('w', suffix='.cnf', delete=False) as f:
        f.write(f"p cnf {count} {len(cl)}\n")
        for c in cl:
            f.write(' '.join(map(str, c)) + ' 0\n')
    out = subprocess.run([solver, f.name], capture_output=True, text=True).stdout
    os.unlink(f.name)
    true = {int(t) for line in out.splitlines() if line.startswith('v') for t in line.split()[1:] if int(t) > 0}
    if not true:
        print('unsatisfiable' if 'UNSATISFIABLE' in out else 'no answer')
        return
    names = 'cabdefgh'
    for r in range(n):
        print(' '.join(names[o] for s in range(m) for o in range(k) if x[r][s][o] in true))


if __name__ == '__main__':
    main()
