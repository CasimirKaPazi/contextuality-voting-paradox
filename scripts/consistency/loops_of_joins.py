"""Does a loop of joins show the obstruction to consistency at eight voters?

Three alternatives, anonymous rules, electorates of at most N voters. A context is a join p, q, p + q
(with participation also a profile and the same with one more voter); its variables are the winners at
the profiles without a Condorcet winner. First every winner is removed that some context rules out,
until neighbouring contexts agree on what they share, one profile or two. A loop is a closed chain of
contexts, each sharing one or two profiles with the next. For every shared part and every value there,
the set of values that can be reached is followed along all chains of any length (the sets are finitely
many, so the search is complete), and it is asked whether every return contains the value started from.
If so, every loop has a section through every value. Values that some loop does not bring back are
removed and the test is repeated.

Part 1: N = 7, 8, 9, without and with participation. Part 2: the ten profiles of the certificate of
consistency-as-extension.md, Section 3d: no choice of winners satisfies the joins among them, and every
loop brings every value back. As a second method, for Part 2 and for N = 8 with joins sharing one
profile, the relations between start and end are composed instead of the sets being followed. A third,
stronger test holds the winner at the start fixed in every join in which its profile occurs, also in the
middle of the chain (singleton linear arc consistency, Kozik 2016), for joins sharing one profile.
Used in notes/consistency/covers-and-division.md, Section 4a.
Run: python3 loops_of_joins.py   (under a minute)
"""
import collections
import itertools
import time

R=list(itertools.permutations(range(3)))
add=lambda p,q:tuple(a+b for a,b in zip(p,q))
def cw(p):
    m=lambda x,y:sum(k*(1 if r.index(x)<r.index(y) else -1) for k,r in zip(p,R))
    return next((x for x in range(3) if all(m(x,y)>0 for y in range(3) if y!=x)),None)
ok=lambda a,b,c: not(a==b!=c)
def build(N,part,only=None):
    P={n:[p for p in itertools.product(range(n+1),repeat=6) if sum(p)==n] for n in range(1,N+1)}
    C={p:cw(p) for n in P for p in P[n]}
    ctx=[]
    def put(vs,test):
        f=tuple(sorted({v for v in vs if C[v] is None}))
        if not f or (only and not set(f)<=only): return
        L=[t for t in itertools.product(range(3),repeat=len(f)) if test(*[dict(zip(f,t)).get(v,C[v]) for v in vs])]
        ctx.append((f,L))
    for m in range(1,N):
        for k in range(m,N+1-m):
            for p in P[m]:
                for q in P[k]:
                    if m<k or p<=q: put((p,q,add(p,q)),ok)
        if part:
            for p in P[m]:
                for i,r in enumerate(R):
                    e=tuple(int(j==i) for j in range(6)); put((p,add(p,e)),lambda w,h,r=r:r.index(h)<=r.index(w))
    return C,ctx
def arc(ctx):
    # tuples pruned until overlaps (single and pair) agree
    ov=collections.defaultdict(list)
    for i,(f,L) in enumerate(ctx):
        for k in (1,2):
            for o in itertools.combinations(range(len(f)),k): ov[tuple(f[j] for j in o)].append((i,o))
    ov={o:l for o,l in ov.items() if len(l)>1 or len(o)==1}
    T=[list(L) for _,L in ctx]; dom={}
    ch=True
    while ch:
        ch=False
        for o,l in ov.items():
            s=set.intersection(*[{tuple(t[j] for j in pos) for t in T[i]} for i,pos in l])
            dom[o]=s
            for i,pos in l:
                G=[t for t in T[i] if tuple(t[j] for j in pos) in s]
                if len(G)<len(T[i]): T[i]=G; ch=True
    return ov,T,dom
def loops(ctx):
    """values of overlaps that some loop does not bring back; after pruning to agreement on overlaps"""
    ov,T,dom=arc(ctx)
    if any(not s for s in dom.values()): return None,T,dom,ov
    num={o:{t:1<<i for i,t in enumerate(sorted(dom[o]))} for o in dom}; full={o:(1<<len(dom[o]))-1 for o in dom}
    at=collections.defaultdict(list)
    for o,l in ov.items():
        for i,pos in l: at[i].append((o,pos))
    step=collections.defaultdict(set)
    for i,l in at.items():
        for (o,p1),(o2,p2) in itertools.permutations(l,2):
            m=[0]*len(dom[o])
            for t in T[i]:
                a=num[o][tuple(t[j] for j in p1)].bit_length()-1; m[a]|=num[o2][tuple(t[j] for j in p2)]
            if any(x!=full[o2] for x in m): step[o].add((o2,tuple(m)))
    table={}   # image of every subset, per step
    st2={}
    for o,s in step.items():
        st2[o]=[]
        for o2,m in s:
            if m not in table:
                im=[0]*(1<<len(m))
                for S in range(1,1<<len(m)): im[S]=im[S&(S-1)]|m[(S&-S).bit_length()-1]
                table[m]=im
            st2[o].append((o2,table[m],full[o2]))
    bad=[];n=0
    for o in dom:
        for t,b in num[o].items():
            n+=1
            if o not in st2 or b==full[o]: continue
            seen={(o,b)}; st=[(o,b)]
            while st:
                u,S=st.pop()
                for w,im,f in st2.get(u,()):
                    x=im[S]
                    if x!=f and (w,x) not in seen: seen.add((w,x)); st.append((w,x))
            if any(u==o and not S&b for u,S in seen): bad.append((o,t))
    return (n,bad),T,dom,ov
def rounds(ctx,label):
    t0=time.time(); r=0
    while True:
        r+=1; res,T,dom,ov=loops(ctx)
        if res is None: print(label,f'round {r}: some profile left without a value, by agreement on overlaps alone  %.0fs'%(time.time()-t0),flush=True); return
        n,bad=res; print(label,f'round {r}: {n} values, {len(bad)} not brought back  %.0fs'%(time.time()-t0),flush=True)
        if not bad: return
        B=collections.defaultdict(set)
        for o,t in bad: B[o].add(t)
        new=[]
        for f,L in zip([c[0] for c in ctx],T):
            new.append((f,[t for t in L if not any(tuple(t[j] for j in p) in B.get(tuple(f[j] for j in p),()) for k in (1,2) for p in itertools.combinations(range(len(f)),k))]))
        ctx=new

def relations(ctx):
    """second method: compose relations between single profiles; count returns that miss a value"""
    ctx=[(g,[t for t in L]) for g,L in ctx]
    dom={v:{0,1,2} for g,_ in ctx for v in g}; ch=True
    while ch:
        ch=False
        for g,L in ctx:
            G=[t for t in L if all(x in dom[v] for x,v in zip(t,g))]
            for i,v in enumerate(g):
                s={t[i] for t in G}
                if s!=dom[v]: dom[v]=s; ch=True
    E=collections.defaultdict(set)
    for g,L in ctx:
        G=[t for t in L if all(x in dom[v] for x,v in zip(t,g))]
        for i,j in itertools.permutations(range(len(g)),2):
            m=frozenset((t[i],t[j]) for t in G)
            if len(m)<len(dom[g[i]])*len(dom[g[j]]): E[g[i]].add((g[j],m))
    memo={}
    def comp(A,B):
        if (A,B) not in memo: memo[A,B]=frozenset((a,d) for a,b in A for c,d in B if b==c)
        return memo[A,B]
    miss=0
    for v in dom:
        I=frozenset((a,a) for a in dom[v]); seen={(v,I)}; st=[(v,I)]
        while st:
            u,M=st.pop()
            for w,m in E[u]:
                x=(w,comp(M,m))
                if x not in seen: seen.add(x); st.append(x)
        miss+=sum(u==v and not I<=M for u,M in seen)
    return miss

Q=[(1,0,0,1,1,0),(1,1,0,0,0,2),(1,0,2,0,1,0),(1,0,0,1,0,2),(0,2,1,1,0,0),(0,2,0,1,1,0),(0,0,0,2,1,1),(1,3,0,1,1,2),(1,2,3,1,1,0),(1,0,0,3,1,3)]
def slac(ctx,label):
    """third test: the winner at the start is held fixed in every join in which its profile occurs"""
    t0=time.time(); ctx=sorted({(f,tuple(L)) for f,L in ctx if len(L)<3**len(f)})
    dom={v:{0,1,2} for f,_ in ctx for v in f}; r=0
    while True:
        ch=True
        while ch:
            ch=False
            for f,L in ctx:
                G=[t for t in L if all(x in dom[v] for x,v in zip(t,f))]
                for i,v in enumerate(f):
                    s={t[i] for t in G}
                    if s!=dom[v]: dom[v]=s; ch=True
        if any(not s for s in dom.values()): print(label,'start held fixed, round',r,'empty: no solution seen','%.0fs'%(time.time()-t0)); return
        r+=1; step=collections.defaultdict(list); T=[]; full={v:sum(1<<a for a in dom[v]) for v in dom}
        def table(G,i,j): return tuple(sum({1<<t[j] for t in G if t[i]==a}) for a in range(3))
        img=lambda m,S: (m[0] if S&1 else 0)|(m[1] if S&2 else 0)|(m[2] if S&4 else 0)
        for c,(f,L) in enumerate(ctx):
            G=[t for t in L if all(x in dom[v] for x,v in zip(t,f))]; T.append(G)
            for i,j in itertools.permutations(range(len(f)),2):
                m=table(G,i,j)
                if any(m[a]!=full[f[j]] for a in dom[f[i]]): step[f[i]].append((c,f[j],m))
        has=collections.defaultdict(list)
        for c,(f,_) in enumerate(ctx):
            for v in f: has[v].append(c)
        bad=[]; 
        for x in dom:
            for a in dom[x]:
                extra=collections.defaultdict(list); inx=set(has[x])
                for c in has[x]:
                    f=ctx[c][0]; G=[t for t in T[c] if t[f.index(x)]==a]
                    for i,j in itertools.permutations(range(len(f)),2): extra[f[i]].append((f[j],table(G,i,j)))
                seen={(x,1<<a)}; st=list(seen); empty=False
                while st and not empty:
                    u,S=st.pop()
                    nx=[(w,img(m,S)) for c,w,m in step[u] if c not in inx]+[(w,img(m,S)) for w,m in extra[u]]
                    for w,X in nx:
                        if w==x: X&=1<<a
                        if not X: empty=True; break
                        if X!=full[w] and (w,X) not in seen: seen.add((w,X)); st.append((w,X))
                if empty: bad.append((x,a))
        print(label,'start held fixed, round',r,'values',sum(map(len,dom.values())),'excluded',len(bad),'%.0fs'%(time.time()-t0),flush=True)
        if not bad: return
        for x,a in bad: dom[x].discard(a)

if __name__=='__main__':
    for N in (7,8,9):
        for part in (0,1): rounds(build(N,part)[1],f'N={N} participation={part}')
    print('N=8, relations composed: returns that miss a value',relations(build(8,0)[1]))
    ctx=build(8,0,set(Q))[1]
    sols=sum(all(tuple(d[v] for v in g) in L for g,L in ctx) for vals in itertools.product(range(3),repeat=10) for d in [dict(zip(Q,vals))])
    print('ten profiles: solutions',sols,'; returns that miss a value',relations(ctx)); rounds(ctx,'ten profiles')
    slac(ctx,'ten profiles')
    for N,part in ((7,0),(8,0),(8,1)): slac(build(N,part)[1],f'N={N} participation={part}')
