"""Without a common veto some player has a rational diagonal: a check that does not
depend on the size of the form.
(Working note "A tight form without a rational diagonal", Section 5b.)

Setting: a two-player form with k outcomes, all occurring; player o (columns) forces
no outcome, player i (rows) does not force the outcome t.  A configuration is a player
with its own order P and the opponent's order Q; it works when every line of the
player is refuted.  The claim is that some configuration of a given list works.

Suppose none does on a form G.  Choose for each configuration a line that is not
refuted (a witness), and keep
  rows:    the witness rows; for each witness column a row where it shows the opponent's
           favourite and a row where it shows something else; a row for each outcome;
  columns: the witness columns; for each witness row a column where it shows the
           opponent's favourite and a column where it does not show t; a column for
           each outcome, crossing the outcome's row in a cell with that outcome.
On this subform every witness is still not refuted: the opponent's favourite in it is
unchanged, it has fewer cells with it, and the crossing lines hold fewer outcomes.  No
witness column is constant, and no witness row is constant t.  So if the system below,
on a form of this bounded size, is unsatisfiable, then no such G exists, of any size.

    python3 no_veto_witnesses.py SOLVER [5]

SOLVER is a SAT solver that reads DIMACS (CaDiCaL, Kissat).  Checks:
  k = 3: the three configurations of Theorem A with the mirror image of the third
         are unsatisfiable together, and satisfiable without the two of player o
         (the system asks only the witness columns not to be constant, which is
         less than Theorem A uses, so its three configurations alone are satisfiable);
  k = 4: the seven configurations of Theorem A' are unsatisfiable together, and
         satisfiable when any one is left out;
  k = 4, and k = 5 with the argument `5`: the family "i with t on top against the
         reverse; o with any order against the reverse or the rotation" is unsatisfiable
         (54 and 264 configurations; seconds).
"""
import sys, subprocess, tempfile, os
from itertools import permutations


def reverse(P):
    return P[::-1]


def rotation(P):          # the order with its top moved to the bottom
    return P[1:] + P[:1]


def unsatisfiable(k, configs, solver):
    """configs: triples (player, P, Q), player 0 = i (rows), 1 = o (columns); t is outcome 0."""
    rows, cols = [], []
    for j, (pl, P, Q) in enumerate(configs):
        own, other = (rows, cols) if pl == 0 else (cols, rows)
        own.append(('witness', j))
        other.append(('favourite', j))
        other.append(('other', j))
    for o in range(k):
        rows.append(('occurs', o))
        cols.append(('occurs', o))
    n, m = len(rows), len(cols)
    count = 0

    def new():
        nonlocal count
        count += 1
        return count

    x = [[[new() for o in range(k)] for s in range(m)] for r in range(n)]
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
        cl.append([x[rows.index(('occurs', o))][cols.index(('occurs', o))][o]])
    for j, (pl, P, Q) in enumerate(configs):
        own, other = (rows, cols) if pl == 0 else (cols, rows)
        a = own.index(('witness', j))
        fav, oth = other.index(('favourite', j)), other.index(('other', j))
        cell = (lambda a, b: x[a][b]) if pl == 0 else (lambda a, b: x[b][a])
        rp = {o: i for i, o in enumerate(P)}
        rq = {o: i for i, o in enumerate(Q)}
        for y in range(k):
            # "y is the opponent's favourite in the line" is: holds y, and nothing liked more
            liked_more = [holds[pl][a][o] for o in range(k) if rq[o] < rq[y]]
            cl.append([-holds[pl][a][y]] + liked_more + [cell(a, fav)[y]])
            if pl == 1:
                cl.append([-holds[pl][a][y]] + liked_more + [-cell(a, oth)[y]])   # the column is not constant
            for o in range(k):
                if rp[o] < rp[y]:
                    for b in range(len(other)):
                        cl.append([-cell(a, b)[y], -holds[1 - pl][b][o]] + liked_more)
        if pl == 0:
            cl.append([-cell(a, oth)[0]])                                         # the row is not constant t
    with tempfile.NamedTemporaryFile('w', suffix='.cnf', delete=False) as f:
        f.write(f"p cnf {count} {len(cl)}\n")
        for c in cl:
            f.write(' '.join(map(str, c)) + ' 0\n')
    out = subprocess.run([solver, '-q', f.name], capture_output=True, text=True).stdout
    os.unlink(f.name)
    assert 'SATISFIABLE' in out, out
    return 'UNSATISFIABLE' in out


def family(k):
    orders = list(permutations(range(k)))
    return ([(0, P, reverse(P)) for P in orders if P[0] == 0]
            + [(1, P, reverse(P)) for P in orders] + [(1, P, rotation(P)) for P in orders])


def named(text):
    """'i tvuw rev' with outcomes named t, u, v, w."""
    player, order, kind = text.split()
    P = tuple('tuvw'.index(ch) for ch in order)
    return ('io'.index(player), P, reverse(P) if kind == 'rev' else rotation(P))


THEOREM_A = ['i tuv rev', 'i tvu rev', 'o utv rot', 'o vtu rot']
THEOREM_A4 = ['i tvuw rev', 'i twuv rev', 'o uwvt rev',
              'o uvtw rot', 'o uwtv rot', 'o vtwu rot', 'o wtvu rot']

if __name__ == '__main__':
    solver = sys.argv[1]
    a = [named(c) for c in THEOREM_A]
    assert unsatisfiable(3, a, solver) and not unsatisfiable(3, a[:2], solver)
    print('three outcomes: one of the configurations of Theorem A, with the mirror image of the third, works')
    a4 = [named(c) for c in THEOREM_A4]
    assert unsatisfiable(4, a4, solver)
    assert not any(unsatisfiable(4, a4[:j] + a4[j + 1:], solver) for j in range(len(a4)))
    print("four outcomes: one of the seven configurations of Theorem A' works, and none can be left out")
    for k in [4] + ([5] if '5' in sys.argv else []):
        assert unsatisfiable(k, family(k), solver)
        print(f'{k} outcomes: some configuration of the family works ({len(family(k))} configurations)')
