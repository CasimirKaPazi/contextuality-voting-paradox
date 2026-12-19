"""Flat squares (notes/loops/flat-squares.md): the strip on rules for two voters and three
alternatives.

The rankings of a voter form the hexagon abc, bac, bca, cba, cab, acb.  The outcome of a
rule steps on the triangle a -> b -> c -> a, and f is the step, +1, 0 or -1.  For every
rule of a random sample, and for Borda's rule and plurality with ties broken by the
alphabet:

1.  the strip: the total of the first voter's hexagon in the context k less the total in
    the next context k + 1 is the sum of the six squares between them;
2.  for strategy-proof rules of the sample all squares are flat, and the windings of the
    two voters do not depend on the context.

3.  a square that is not flat has a step open to manipulation by a swap of neighbours,
    and the squares not flat are at most twice such steps; the counts for Borda's rule,
    plurality and the rule "the second choice of the first voter";
4.  games of two participants: changes that each gain half the largest square or more do
    not go around; the largest gain that does go around, on random games and on cyclic
    games.

Needs numpy.  Takes a few seconds.
"""
import itertools
import numpy as np

rng = np.random.default_rng(2)
HEX = ['abc', 'bac', 'bca', 'cba', 'cab', 'acb']
IDX = {'a': 0, 'b': 1, 'c': 2}


def step(x, y):
    return {0: 0, 1: 1, 2: -1}[(y - x) % 3]


def squares(G):
    """K[i, j]: the square of the first voter's step i -> i+1 and the second's j -> j+1."""
    K = np.zeros((6, 6), int)
    for i in range(6):
        for j in range(6):
            i2, j2 = (i + 1) % 6, (j + 1) % 6
            K[i, j] = (step(G[i, j], G[i2, j]) + step(G[i2, j], G[i2, j2])
                       + step(G[i2, j2], G[i, j2]) + step(G[i, j2], G[i, j]))
    return K


def totals(G):
    T1 = np.array([sum(step(G[i, j], G[(i + 1) % 6, j]) for i in range(6)) for j in range(6)])
    T2 = np.array([sum(step(G[i, j], G[i, (j + 1) % 6]) for j in range(6)) for i in range(6)])
    return T1, T2


def strategy_proof(G):
    for i in range(6):
        for j in range(6):
            for r in range(6):
                if HEX[i].index('abc'[G[r, j]]) < HEX[i].index('abc'[G[i, j]]):
                    return False
                if HEX[j].index('abc'[G[i, r]]) < HEX[j].index('abc'[G[i, j]]):
                    return False
    return True


def check(G):
    K = squares(G)
    T1, T2 = totals(G)
    ok = all(T1[j] - T1[(j + 1) % 6] == K[:, j].sum() for j in range(6))
    ok &= all(T2[i] - T2[(i + 1) % 6] == -K[i, :].sum() for i in range(6))
    return ok, K, T1, T2


def borda(i, j):
    sc = np.zeros(3)
    for r in (HEX[i], HEX[j]):
        for pos, x in enumerate(r):
            sc[IDX[x]] += 2 - pos
    return int(np.argmax(sc))


def plurality(i, j):
    sc = np.zeros(3)
    for r in (HEX[i], HEX[j]):
        sc[IDX[r[0]]] += 1
    return int(np.argmax(sc))


bad = 0
for _ in range(2000):
    G = rng.integers(0, 3, size=(6, 6))
    bad += not check(G)[0]
print("1. the strip on 2000 random rules: failures %d" % bad)
for name, rule in (("Borda, ties by the alphabet", borda), ("plurality, ties by the alphabet", plurality)):
    G = np.array([[rule(i, j) for j in range(6)] for i in range(6)])
    ok, K, T1, T2 = check(G)
    print("   %s: strip holds %s; squares not flat %d of 36; windings of the first voter by context %s, of the second %s"
          % (name, ok, int((K != 0).sum()), (T1 // 3).tolist(), (T2 // 3).tolist()))

# strategy-proof rules: dictatorships, constants, and those found among rules that depend on tops
found = 0
flat = 0
const = 0
for vals in itertools.product(range(3), repeat=9):
    # rules that depend on the two tops only
    G = np.array([[vals[3 * IDX[HEX[i][0]] + IDX[HEX[j][0]]] for j in range(6)] for i in range(6)])
    if strategy_proof(G):
        found += 1
        ok, K, T1, T2 = check(G)
        flat += int((K == 0).all() and len(set(T1)) == 1 and len(set(T2)) == 1)
print("2. strategy-proof rules among those that depend on the two tops: %d; with all squares flat and windings "
      "that do not depend on the context: %d" % (found, flat))


def raised(i):  # step i -> i+1 raises y over x
    r,r2=HEX[i],HEX[(i+1)%6]
    for p in range(2):
        if r[p]!=r2[p]: return 'abc'.index(r[p]), 'abc'.index(r2[p])  # x (was higher), y (now higher)
def viol(G):
    V1=np.zeros((6,6),int);V2=np.zeros((6,6),int)
    for i in range(6):
        x,y=raised(i)
        for j in range(6):
            o,o2=G[i,j],G[(i+1)%6,j]
            V1[i,j]= not (o==o2 or (o==x and o2==y))
            o,o2=G[j,i],G[j,(i+1)%6]
            V2[j,i]= not (o==o2 or (o==x and o2==y))
    return V1,V2
bad=0;ratio=[]
def stats(G):
    K=squares(G);V1,V2=viol(G)
    ok=True
    for i in range(6):
        for j in range(6):
            if K[i,j]!=0:
                if V1[i,j]+V1[i,(j+1)%6]+V2[i,j]+V2[(i+1)%6,j]==0: ok=False
    return ok,int((K!=0).sum()),int(V1.sum()+V2.sum())
for _ in range(3000):
    G=rng.integers(0,3,size=(6,6)); ok,nk,nv=stats(G); bad+=not ok
    assert nv>=nk/2
print("3. 3000 random rules: squares that are not flat without a step open to manipulation: %d" % bad)
for name,rule in (("Borda",borda),("plurality",plurality)):
    G=np.array([[rule(i,j) for j in range(6)] for i in range(6)]); print("   %s: squares not flat %d, steps open to manipulation %d of 72" % ((name,) + stats(G)[1:]))
# rule: voter 1's second choice (flat, not SP)
G=np.array([['abc'.index(HEX[i][1]) for j in range(6)] for i in range(6)]); print("   the second choice of the first voter: squares not flat %d, steps open to manipulation %d of 72" % stats(G)[1:])
# games: bottleneck cycle vs kappa
def kappa(A,B):
    h1,h2=A.shape; k=0
    for a,a2 in itertools.permutations(range(h1),2):
        for b,b2 in itertools.permutations(range(h2),2):
            K=(A[a2,b]-A[a,b])+(B[a2,b2]-B[a2,b])+(A[a,b2]-A[a2,b2])+(B[a,b]-B[a,b2]); k=max(k,abs(K))
    return k
def bottleneck(A,B):
    h1,h2=A.shape; n=h1*h2; W=np.full((n,n),-np.inf)
    for a in range(h1):
        for b in range(h2):
            for a2 in range(h1):
                if a2!=a: W[a*h2+b,a2*h2+b]=A[a2,b]-A[a,b]
            for b2 in range(h2):
                if b2!=b: W[a*h2+b,a*h2+b2]=B[a,b2]-B[a,b]
    # max-min closure
    D=W.copy()
    for k in range(n):
        D=np.maximum(D,np.minimum(D[:,[k]],D[[k],:]))
    return max(D[i,i] for i in range(n))
best=0
for _ in range(3000):
    h=int(rng.integers(2,6)); A=rng.normal(size=(h,h));B=rng.normal(size=(h,h))
    k=kappa(A,B); g=bottleneck(A,B); best=max(best,g/k)
print("4. 3000 random games of two participants: the largest gain g such that changes gaining g or more go around, over the largest square: at most %.3f" % best)
for h in (2,3,4,5,6,8):
    # cyclic game: player 1 wants to match shifted, player 2 wants to match
    A=np.zeros((h,h));B=np.zeros((h,h))
    for a in range(h):
        A[a,(a)%h]=1; B[a,(a+1)%h]=1
    print("   cyclic game of %d choices: largest square %.2f, gain around %.2f, ratio %.3f" % (h, kappa(A, B), bottleneck(A, B), bottleneck(A, B) / kappa(A, B)))
