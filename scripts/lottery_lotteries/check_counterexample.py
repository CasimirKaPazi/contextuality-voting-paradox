"""Independent exact check of the certificate in harfe/ai-safety-math-lean4 (MaxLotLot/Counterexample).
Electorate: utilities on (x, y, z): (1,0,0), (1,0,1), (0,1,1/2), (0,0,1), weights 10, 10, 10, 1.
Tests (B towards P, weight): z->z 219, z->(1/3,2/3,0) 12, (1/2,0,1/2)->z 165, (1/2,1/2,0)->(0,1/4,3/4) 17, x->z 87.
Claim: F(A) = sum_j q_j * sum_i w_i * tw(u_i(A), u_i(B_j), u_i(P_j)) <= -2 at every lottery A.
Run: python3 check_counterexample.py   (about a minute)
F is constant on the faces of the arrangement of the lines u_i(A) = u_i(B_j); one point per face is checked."""
from fractions import Fraction as Fr
from itertools import combinations
voters = [((1,0,0),10), ((1,0,1),10), ((0,1,Fr(1,2)),10), ((0,0,1),1)]
x, y, z = (1,0,0), (0,1,0), (0,0,1)
tests = [(z, z, 219), (z, (Fr(1,3),Fr(2,3),0), 12), ((Fr(1,2),0,Fr(1,2)), z, 165),
         ((Fr(1,2),Fr(1,2),0), (0,Fr(1,4),Fr(3,4)), 17), (x, z, 87)]
dot = lambda u, A: sum(Fr(u[k]) * Fr(A[k]) for k in range(3))
def tw(a, b, p):
    return 1 if b < a else -1 if a < b else 1 if p < b else -1 if b < p else 0
def F(A):
    return sum(q * sum(w * tw(dot(u, A), dot(u, B), dot(u, P)) for u, w in voters) for B, P, q in tests)

# lines u.A = t in coordinates (a, c), b = 1 - a - c: (u_x - u_y) a + (u_z - u_y) c = t - u_y; plus the three edges
lines = {(Fr(1),Fr(0),Fr(0)), (Fr(0),Fr(1),Fr(0)), (Fr(1),Fr(1),Fr(1))}
for u, w in voters:
    for B, P, q in tests:
        lines.add((Fr(u[0]) - Fr(u[1]), Fr(u[2]) - Fr(u[1]), dot(u, B) - Fr(u[1])))
inside = lambda a, c: a >= 0 and c >= 0 and a + c <= 1
V = set()
for (p1, q1, r1), (p2, q2, r2) in combinations(lines, 2):
    det = p1*q2 - p2*q1
    if det != 0:
        a, c = (r1*q2 - r2*q1) / det, (p1*r2 - p2*r1) / det
        if inside(a, c): V.add((a, c))
V = sorted(V)
pts = set(V) | {((a1+a2)/2, (c1+c2)/2) for (a1,c1),(a2,c2) in combinations(V, 2)} \
             | {((a1+a2+a3)/3, (c1+c2+c3)/3) for (a1,c1),(a2,c2),(a3,c3) in combinations(V, 3)}
vals = {(a, c): F((a, 1-a-c, c)) for a, c in pts}
m = max(vals.values())
print(len(lines), "lines,", len(V), "vertices,", len(pts), "points checked; max F =", m,
      "at", sorted(k for k, v in vals.items() if v == m)[:4], "; min F =", min(vals.values()))
print("weights sum", sum(q for _, _, q in tests), "; F at the tests:", [F(B) for B, P, q in tests])
mid = {((a1+a2)/2, (c1+c2)/2) for (a1,c1),(a2,c2) in combinations(V, 2)}
cen = {((a1+a2+a3)/3, (c1+c2+c3)/3) for (a1,c1),(a2,c2),(a3,c3) in combinations(V, 3)}
print("vertices", len(V), "midpoints", len(mid), "centroids", len(cen), "union", len(set(V) | mid | cen))
n = 240
g = max(F((Fr(i, n), Fr(n-i-j, n), Fr(j, n))) for i in range(n+1) for j in range(n+1-i))
print("second check, all multiples of 1/240:", (n+1)*(n+2)//2, "points; max F =", g)
