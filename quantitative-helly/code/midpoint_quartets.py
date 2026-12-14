"""Exact upper bounds via indexed triples and quartets, Python 3.8+."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement
from math import comb

def capacity(t):
    m=2
    while comb(m+1,3)<=t:
        m+=1
    return m

def star(Y,r,m,good):
    # A lists midpoint indices on edges incident with one fixed point.
    for A in combinations(range(len(Y)),m-1):
        used=[{i} for i in A]
        edges=[]
        for i,j in combinations(range(m-1),2):
            opt=[a for a,v in enumerate(Y) if v==Y[A[i]]^Y[A[j]]^r and a not in (A[i],A[j]) and ((1<<a)|(1<<A[i])|(1<<A[j])) in good]
            if not opt:break
            edges.append((len(opt),i,j,opt))
        else:
            edges.sort()
            def rec(t):
                if t==len(edges):return True
                _,i,j,L=edges[t]
                for a in L:
                    if a not in used[i] and a not in used[j]:
                        used[i].add(a);used[j].add(a)
                        if rec(t+1):return True
                        used[i].remove(a);used[j].remove(a)
                return False
            if rec(0):return True
    return False

def capacities(Y,T):
    # Group opposite edges by the residue of their midpoint sum.
    pairs=defaultdict(list)
    for a,b in combinations_with_replacement(range(len(Y)),2):
        pairs[Y[a]^Y[b]].append(((1<<a)|(1<<b),a,b))
    graphs=defaultdict(list)
    for L in pairs.values():
        for (a,i,u),(b,j,v),(c,l,w) in combinations(L,3):
            if a&b or a&c or b&c or (i==u)+(j==v)+(l==w)>1:
                continue
            def triangle(i,j,l):
                return (1<<i)|(1<<j)|(1<<l)
            for h,g in ((l,w),(w,l)):
                r=Y[i]^Y[j]^Y[h]
                graphs[r].append((triangle(i,j,h),triangle(i,v,g),
                                  triangle(u,j,g),triangle(u,v,h)))
                if i==u or j==v or l==w:
                    break
    for r,t in T.items():
        m=capacity(t)
        E=graphs[r]
        while m>=4:
            # Delete unsupported triangle labels until stable or too few survive.
            good=set()
            H=E
            while len(H)>=comb(m,4):
                degree=Counter(x for e in H for x in e)
                good={x for x in degree if degree[x]>=m-3}
                if len(good)<comb(m,3):
                    break
                if len(good)==len(degree):
                    break
                H=[e for e in H if all(x in good for x in e)]
            if len(H)>=comb(m,4) and len(good)>=comb(m,3) and (m==4 or star(Y,r,m,good)):
                break
            m-=1
        yield m-2

def bounds(n,k):
    old=new=0
    for d in range(min(k-1,n),-1,-1):
        B=[0]+[1<<j for j in range(d)]
        for extra in combinations_with_replacement(range(1<<d),k-d-1):
            Y=B+list(extra)
            T=Counter(a^b^c for a,b,c in combinations(Y,3))
            M={r:capacity(t) for r,t in T.items()}
            v=sum(m-2 for m in M.values())
            old=max(old,v)
            if v<=new:
                continue
            v=sum(capacities(Y,T))
            new=max(new,v)
    return tuple(2**(n+1)-k+x for x in (old,new))

if __name__=='__main__':
    for n,k in [(3,7),(3,8),(3,9),(3,10),(4,7),(4,8),(4,9),(4,10),(4,11),(5,8),(5,9),(5,10),(6,9)]:
        print(n,k,*bounds(n,k),flush=True)
