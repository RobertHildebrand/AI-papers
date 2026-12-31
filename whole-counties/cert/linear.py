"""Necessary integer inequalities. Variables have finite integer bounds, rows are <=."""
from rows import *
from collections import defaultdict
class Model:
    def __init__(self):
        self.bounds=[]
        self.eq=[]
    def var(self,lo,hi):
        self.bounds.append((lo,hi))
        return len(self.bounds)-1
    def add(self,rhs,*terms):
        row=defaultdict(int)
        for coef,ids in terms:
            for i in ids:row[i]+=coef
        self.eq.append((rhs,dict(row)))
    def equal(self,rhs,*terms):
        self.add(rhs,*terms)
        self.add(-rhs,*[(-a,x) for a,x in terms])

def tree(name,D,pct=0,pruned=False):
    G,w,k,L,U,b,E=instance(name)
    D=set(D)
    real=sorted(D)
    dummy={}
    w=w.copy()
    small={i for i,p in enumerate(w) if i not in D and p*100<=U*pct}
    removed=set()
    while small:
        group=[small.pop()]
        for i in group:
            extra=small&G[i];small-=extra;group.extend(extra)
        if len(group)==1:continue
        a=min(group);D.add(a)
        dummy[a]=min(k,len(group))
        border=set.union(*(G[j] for j in group))-set(group)
        for j in border:G[j]=G[j]-set(group)|{a}
        w[a]=sum(w[i] for i in group)
        for j in group:
            G[j]=set()
            if j!=a:removed.add(j);w[j]=0
        G[a]=border
    A=sorted(D)
    R=sorted(supports(G,w,D,L,U,1,320000))
    if pruned:
        from prune import filter_rows
        R=filter_rows(R,D)
    M=Model()
    # d, n, y, x are counts. z is assigned whole population. f is subtree flow.
    m={i:max(1 if i in dummy else 2,(w[i]+U-1)//U) for i in A}
    spare=E-1+b-sum(m[i] for i in real)
    assert spare>=0
    high={i:dummy.get(i,m[i]+spare) for i in A}
    d={i:M.var(m[i],high[i]) for i in A}
    M.add(E-1+b,(1,[d[i] for i in real]))
    n={i:M.var(0,min(k,high[i])) for i in A}
    cover=defaultdict(list);whole=defaultdict(list);big=defaultdict(list)
    pair=defaultdict(list)
    pure=[]
    for S,p,r in R:
        x=M.var(0,1 if p else k)
        for i in S:cover[i].append(x)
        if not r:pure.append(x);continue
        a,=D.intersection(S)
        whole[a].append((p,[x]))
        if 2*p>U:big[a].append(x)
        for j in set.union(*(G[i] for i in S))&D-{a}:
            pair[min(a,j),max(a,j)].append((x,p,a))
    for i in range(len(w)):
        if i in removed:continue
        if i in D:M.equal(0,(1,cover[i]),(-1,[d[i]]))
        else:M.equal(1,(1,cover[i]))
    M.equal(k,(1,pure),(1,n.values()))
    z={i:M.var(0,high[i]*U-w[i]) for i in A}
    parents=defaultdict(list);out=defaultdict(list);inc=defaultdict(list)
    edges={}
    for a,j in sorted(pair):
        witnesses=pair[a,j]
        ys=[];fs=[]
        for i,t in [(a,j),(j,a)]:
            y=M.var(0,min(high[i],high[t]));ys.append(y);edges[i,t]=y
            f=M.var(0,U*k);fs.append(f)
            M.add(0,(1,[f]),(-(U//2),[y]))
            parents[i].append(y);out[i].append(f);inc[t].append(f)
            if t not in G[i]:M.add(0,(1,[y]),(-1,[x for x,p,h in witnesses if h!=i or p<=U//2]))
        M.add(-w[a]-w[j],(1,[z[a],z[j]]),(U,ys),(-U,[d[a],d[j]]))
        if j not in G[a]:
            M.add(0,(1,ys),(-1,[x for x,p,h in witnesses]))
            M.add(0,(1,fs),*((-min(U//2,U-p),[x]) for x,p,h in witnesses))
    for i in A:
        M.equal(0,(-1,[z[i]]),*whole[i])
        M.equal(0,(1,[n[i]]),(1,parents[i]),(-1,[d[i]]))
        M.add(0,(1,big[i]),(-1,[n[i]]))
        M.add(-w[i],(1,[z[i]]),(-U,[n[i]]),(-(U//2),parents[i]))
        M.add(-w[i],(1,[z[i]]),(-U,[n[i]]),(1,inc[i]),(-1,out[i]))
        M.add(w[i],(-1,[z[i]]),(L,[n[i]]),(-1,inc[i]),(1,out[i]))
    M.data=G,w,L,U,A,d,n,parents,whole,edges
    M.covers={i:cover[i] for i in range(len(w)) if i not in removed and i not in D}
    M.order=[list(d.values()),list(n.values()),sorted(i for t in parents.values() for i in t),sorted(set(i for t in cover.values() for i in t))]
    return M

def validate(M,t):
    bounds=M.bounds.copy()
    def rec(T):
        if len(T)==4 and type(T[0])==int:
            i,q,left,right=T
            assert type(q)==int and 0<=i<len(bounds)
            lo,hi=bounds[i]
            assert lo<=q<hi
            bounds[i]=(lo,q);rec(left)
            bounds[i]=(q+1,hi);rec(right)
            bounds[i]=(lo,hi)
        else:
            # Nonnegative combination of rows, then minimize over this box.
            total=0
            coeff=defaultdict(int)
            for j,t in T:
                assert type(t)==type(j)==int and t>0 and 0<=j<len(M.eq)
                rhs,row=M.eq[j]
                total-=rhs*t
                for i,u in row.items():coeff[i]+=u*t
            assert total+sum(u*bounds[i][int(u<0)] for i,u in coeff.items())>0
    rec(t)
