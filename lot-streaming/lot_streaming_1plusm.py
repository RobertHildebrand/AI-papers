"""Exact single-product solver. Return stage-one sizes and zero-based machine IDs."""
from collections import deque
from fractions import Fraction
from math import lcm

def integer_optimum(U, m, p, t, nbar=None, *, separate=False):
    p,t = Fraction(p), Fraction(t)
    N = U if nbar is None else min(U,nbar)
    if min(U,m,p,t,N)<=0 or any(type(i)!=int for i in (U,m,N)):
        raise ValueError("positive integers U,m,N and positive rational p,t required")
    D = lcm(p.denominator,t.denominator)
    a,b = int(p*D),int(t*D)
    def test(B, save=False, fixed=None):
        k = min(N,B//b) if fixed is None else fixed
        y = B-k*b
        Q = deque()
        S = 0
        out = []
        for i in range(k):
            c = (y+i*b+D*S)//a
            old = Q.popleft() if i>=m else 0
            Q.append(c)
            s = min(c-old,U-S)
            if save and s:
                out.append((s,i%m))
            S += s
            if S==U:
                return out[::-1] if save else True
        return False
    best = b+a*U
    winner = 1 if separate else None
    for fixed in (range(2,N+1) if separate else [None]):
        lo = fixed*b if separate else b+a
        if lo >= best:
            break
        if separate and not test(best-1, fixed=fixed):
            continue
        hi = best-1 if separate else best
        while lo<hi:
            mid=(lo+hi)//2
            if test(mid, fixed=fixed):
                hi=mid
            else:
                lo=mid+1
        best,winner=lo,fixed
    sizes,machines=zip(*test(best,True,winner))
    return U+Fraction(best,D),list(sizes),list(machines)
