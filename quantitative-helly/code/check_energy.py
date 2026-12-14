"""Exact small tests of the weighted counting proof. No geometry package needed."""
from collections import Counter,defaultdict
from fractions import Fraction
from itertools import combinations,permutations,product
from math import prod
from energy_bounds import bounds

def plus(a,b):
    return tuple(x+y for x,y in zip(a,b))

def minus(a,b):
    return tuple(x-y for x,y in zip(a,b))

def half(a):
    assert all(x%2==0 for x in a)
    return tuple(x//2 for x in a)

def check(P):
    n=len(P[0])
    classes=defaultdict(list)
    for p in P:
        classes[tuple(x%2 for x in p)].append(p)
    X={half(plus(a,b)) for A in classes.values() for a,b in combinations(A,2)}
    k=len(X)
    R=Counter(minus(x,y) for x in X for y in X)
    S=Counter(plus(x,y) for x in X for y in X)
    D=W=0
    for A in classes.values():
        m=len(A)
        d=sum(R[half(minus(p,q))] for p,q in permutations(A,2))
        D+=d
        if m<4:
            continue
        w=0
        for p,q in permutations(A,2):
            cost=0
            for r,t in permutations([a for a in A if a not in (p,q)],2):
                s=S[half(plus(plus(p,q),plus(r,t)))]
                cost+=s
                w+=Fraction(1,R[half(minus(p,q))]*s)
            assert cost <= d+(m-2)*k
        assert prod(range(m-3,m+1))**2<=w*d*(d+(m-2)*k)
        W+=w
    assert D<=k*k*(k-1) and W<=k*(k-1)
    assert len(P)<=min(bounds(n,k))+k
    return 1

if __name__=='__main__':
    count=0
    for grid in [list(product(range(12),repeat=1)),list(product(range(4),range(3)))]:
        for size in range(1,len(grid)+1):
            count+=sum(check(P) for P in combinations(grid,size))
    for shape in [(5,5),(6,4),(4,4,3),(3,3,3,3)]:
        count+=check(list(product(*(range(a) for a in shape))))
    print(count,'point sets passed')
