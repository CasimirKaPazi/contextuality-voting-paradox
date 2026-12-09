"""Does a ballot that can say more leave more room for an agreement on sincere voting?

Checks for *Cooperation and Regard* (notes/alignment/cooperation-and-regard.md, Section 3.3)
and for the question on the roadmap, thread H (notes/roadmap.md).

The setting of sincere_voting_dilemma.py: three candidates, voters in blocs by ranking,
utility 1, u, 0 for the first, second and third choice, ties drawn evenly, strategic play as
one round of best replies to sincere ballots. Here every method adds up the ballots, which
are vectors of points, and the methods differ in the ballots allowed:

  plurality       one point for one candidate            sincere: the first choice
  antiplurality   one point for each of two              sincere: all but the last choice
  Borda           2, 1, 0 in some order                  sincere: the ranking
  approval        one point for one or two candidates    sincere: the first, and the second
                                                         if u > 1/2
  score 0..k      any points from 0 to k (k = 2, 3, 6)   sincere: k, k u rounded, 0

Asserted, for u = 1/3, 1/2, 2/3 and 9 and 10 voters:
  1. Under every method, every profile in which the agreement on sincere ballots is accepted
     by all has its two highest sincere totals equal.
  2. Sincere ballots are at rest (no bloc gains by another ballot) in fewer profiles under
     score 0..6 than under plurality.
  3. The mean utility under sincere ballots exceeds that under strategic play by more under
     score 0..6 than under plurality.

Usage: python3 sincere_voting_ballots.py   (about three minutes)
"""

import itertools
from fractions import Fraction as Fr

C=3
RANK=list(itertools.permutations(range(C)))
def profiles(n,k=6):
    if k==1: yield (n,); return
    for x in range(n+1):
        for r in profiles(n-x,k-1): yield (x,)+r
def perm_ballot(t,vec):   # vec by position -> by candidate
    b=[0]*C
    for pos,c in enumerate(RANK[t]): b[c]=vec[pos]
    return tuple(b)
def methods(u):
    M={}
    e=lambda c: tuple(1 if i==c else 0 for i in range(C))
    M['plurality']=([e(c) for c in range(C)], lambda t: perm_ballot(t,(1,0,0)))
    M['antiplurality']=([tuple(1-x for x in e(c)) for c in range(C)], lambda t: perm_ballot(t,(1,1,0)))
    M['Borda']=([perm_ballot(t,(2,1,0)) for t in range(6)], lambda t: perm_ballot(t,(2,1,0)))
    appr=[b for b in itertools.product((0,1),repeat=C) if 0<sum(b)<C]
    M['approval']=(appr, lambda t: perm_ballot(t,(1,1 if u>Fr(1,2) else 0,0)))
    for k in (2,3,6):
        sc=[b for b in itertools.product(range(k+1),repeat=C)]
        M[f'score 0..{k}']=(sc, (lambda k: lambda t: perm_ballot(t,(k,int(round(float(k*u))),0)))(k))
    return M
def win(prof,act):
    s=[0]*C
    for t,n in enumerate(prof):
        if n:
            for c in range(C): s[c]+=n*act[t][c]
    m=max(s); return tuple(c for c in range(C) if s[c]==m), s
def util(t,w,u):
    val=[Fr(0)]*C; val[RANK[t][0]]=Fr(1); val[RANK[t][1]]=u
    return sum(val[c] for c in w)/len(w)
def analyse(ballots,sinc,prof,u):
    blocs=[t for t in range(6) if prof[t]]
    a0=[sinc(t) for t in range(6)]
    S,s=win(prof,a0); ss=sorted(s,reverse=True); margin=ss[0]-ss[1]
    dev={}
    for t in blocs:
        best=None; bv=util(t,S,u)
        for b in ballots:
            if b==a0[t]: continue
            a=list(a0); a[t]=b; v=util(t,win(prof,a)[0],u)
            if v>bv: bv=v; best=b
        dev[t]=best
    movers=[t for t in blocs if dev[t] is not None]
    a=list(a0)
    for t in movers: a[t]=dev[t]
    D,_=win(prof,a)
    W=lambda w: sum(prof[t]*util(t,w,u) for t in blocs)/sum(prof)
    acc= D!=S and all(util(t,D,u)<=util(t,S,u) for t in blocs)
    back= len(movers)>=2 and all(util(t,D,u)<util(t,S,u) for t in movers)
    return dict(changed=D!=S,movers=len(movers),acc=acc,back=back,margin=margin,WS=W(S),WD=W(D))


def main():
    for u in (Fr(1, 3), Fr(1, 2), Fr(2, 3)):
        for n in (9, 10):
            P = list(profiles(n))
            row = {}
            for name, (B, sinc) in methods(u).items():
                c = dict(changed=0, accepted=0, rest=0)
                WS = WD = 0
                for p in P:
                    r = analyse(B, sinc, p, u)
                    c['changed'] += r['changed']
                    c['accepted'] += r['acc']
                    c['rest'] += r['movers'] == 0
                    WS += r['WS']
                    WD += r['WD']
                    if r['acc']:
                        assert r['margin'] == 0
                row[name] = (c['rest'], WS / len(P) - WD / len(P))
                print(f"u={str(u):3s} n={n:2d} {name:13s} {len(B):3d} ballots, of {len(P)}: "
                      f"sincere at rest {c['rest']:4d}, outcome changes {c['changed']:4d}, "
                      f"accepted by all {c['accepted']:3d}; mean utility sincere "
                      f"{float(WS / len(P)):.4f}, strategic {float(WD / len(P)):.4f}")
            assert row['score 0..6'][0] < row['plurality'][0]
            assert row['score 0..6'][1] > row['plurality'][1]
    print("all checks passed")


if __name__ == "__main__":
    main()
