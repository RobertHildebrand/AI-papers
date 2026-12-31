"""Search for violated translated rows on the nonzero part of a trial point."""
from shift import shifted
from collections import defaultdict
def identify(M,X):
    G,w,L,U,A,d,n,parents,whole,edges=M.data
    contrib=defaultdict(dict);nz={i:[] for i in A}
    root={}
    for i in A:
        for p,(j,) in whole[i]:
            if X[j]>1e-7 and p:root[j]=i;nz[i].append((p,j))
    cov={}
    H={i:set() for i in A}
    for c,row in M.covers.items():
        cov[c]=[j for j in row if X[j]>1e-7]
        B={root[j] for j in cov[c] if j in root}
        for i in B:H[i].update(B-{i})
        for j in cov[c]:
            if j in root:
                g=contrib[root[j]];g[c]=g.get(c,0)+X[j]
    live=[(i,j,X[y]) for (i,j),y in edges.items() if X[y]>1e-7]
    for i,j,_ in live:H[i].add(j);H[j].add(i)
    def grow(S,F,B):
        yield S
        if len(S)>=6:return
        while F:
            i=F.pop();B.add(i)
            yield from grow(S+[i],(F|H[i])-B,B.copy())
    picks=[]
    for i in A:
        for S in grow([i],{j for j in H[i] if j>i},{j for j in A if j<=i}):
            m=defaultdict(float)
            for a in S:
                for c,p in contrib[a].items():m[c]+=p
            pop=sum(w[j] for j in S)
            count=sum(X[n[j]] for j in S)
            out=sum(x for a,b,x in live if a in S and b not in S)
            inc=sum(x for a,b,x in live if a not in S and b in S)
            if min(out,inc)>2:continue
            for T in {tuple(sorted(c for c,p in m.items() if p>=cut)) for cut in [.001,.33,.66,.999]}:
                v=pop+sum(w[j] for j in T)
                z={j:p for a in S for p,j in nz[a]}
                for a in T:
                    for j in cov[a]:z[j]=z.get(j,0)-w[a]
                for h in [1,-1,2,-2]:
                    u=U if h>0 else L
                    r=(h*v)%u
                    if not r:continue
                    def f(p):return r*(p//u)+max(0,p%u+r-u)
                    gap=r*(h*v//u+1-h*count)+f(-abs(h)*(U//2))*(out if h>0 else inc)+sum(f(h*p)*X[j] for j,p in z.items() if p)
                    if gap>1e-5*r:picks.append((gap/(r*len(S)**.5),[S,T,h]))
    return [(g,s,*shifted(M,s)) for g,s in sorted(picks,reverse=True)[:50]]
