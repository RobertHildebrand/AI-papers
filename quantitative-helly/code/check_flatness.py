"""Small exact checks for the higher midpoint bounds and the flatness cutoff."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product, permutations
from math import prod, log2

def check(points):
    groups=defaultdict(list)
    for p in points:
        groups[tuple(x%2 for x in p)].append(p)
    def half(p,q,sign=1):
        return tuple((x+sign*y)//2 for x,y in zip(p,q))
    X={half(p,q) for A in groups.values() for p,q in permutations(A,2)}
    j=len(X)
    R=Counter(tuple(a-b for a,b in zip(x,y)) for x in X for y in X)
    S=Counter(tuple(a+b for a,b in zip(x,y)) for x in X for y in X)
    for t in (4,5,6):
        W=U=0
        for A in groups.values():
            m=len(A)
            if m<t:
                continue
            D=sum(R[half(p,q,-1)] for p,q in permutations(A,2))
            w=0
            for p,q,r,h,*other in permutations(A,t):
                d=half(p,q,-1)
                s=tuple(a+b for a,b in zip(half(p,q),half(r,h)))
                w+=Fraction(1,R[d]**(t-3)*S[s])
            W+=w
            U+=m-t+1
            assert prod(range(m-t+1,m+1))*(m*(m-1))**(t-3)*(m-2)*(m-3)<=w*D**(t-3)*(D+(m-2)*j)
        assert W<=j*(j-1)
        assert U**(3*t-4)<=len(groups)**(2*t-3)*j**(2*t-4)*(j-1)**(t-2)*(j*(j-1)+U)

if __name__=='__main__':
    for shape in [(13,), (5,4), (4,4,3), (3,3,3)]:
        check(list(product(*(range(a) for a in shape))))
    print('Exact weighted counts passed for four grids at t=4,5,6.')
    for n in (150,160,200,256,512,1000):
        # (4 n^(7/2))^16 <= 2^(3(n+1))
        assert 4**16*n**56 <= 2**(3*(n+1))
        cutoff=n*(n+1)/(n-1)*(n+log2(3)-2-3.5*log2(n))
        e=int(cutoff)
        def ok(v):
            return 2**(2*v*(n-1))*(16*n**7)**(n*(n+1)) <= (9*2**(2*n))**(n*(n+1))
        if n<=200:
            assert ok(e) and not ok(e+1)
        print(n, 'previous and current log2 cutoff', 3*n*(n+1)/16, round(cutoff,2))
