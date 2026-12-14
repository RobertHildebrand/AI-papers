"""Compute certified (base 2) exponents for the intermediate dimension bound."""
from math import log2, floor, ceil
from fractions import Fraction
from decimal import Decimal, getcontext
getcontext().prec=45

def upper_log(x):
    # ln is correctly rounded, then use outward bounds on numerator and denominator.
    if x==1: return Fraction(0)
    a=Decimal(x).ln().next_plus()
    b=Decimal(2).ln().next_minus()
    return Fraction((a/b).next_plus())

def cutoffs(n):
    assert n>=200
    lf=[Fraction(0)]*(n+1)
    tail=lf.copy()
    logs=[Fraction(0)]+[upper_log(i) for i in range(1,n+1)]
    for i in range(1,n+1):
        lf[i]=lf[i-1]+logs[i]
    for i in range(n,1,-1):
        tail[i-1]=tail[i]+Fraction(ceil(10**12*upper_log(2*i*i+ceil_sqrt(i**5)+1)/(i-1)),10**12)
    for r in range(1,n):
        a=Fraction(2*r,r+1)
        p=a-1
        b=1 if r==1 else 16+4*logs[r]+p*lf[r]
        logC=b+a*tail[r]
        gap=Fraction(2,n+1)-a/n
        # use 2*C <= 3*2^n k^-gap, with log2(3/2)>0.58496
        yield floor((n+Fraction(58496,100000)-logC)/gap),r

def ceil_sqrt(x):
    from math import isqrt
    return 1+isqrt(x-1)
if __name__=='__main__':
    for n in (200,256,512,1000,2000,4096,10000):
        e,r=max(cutoffs(n))
        old=n*(n+1)/(n-1)*(n+log2(3)-2-3.5*log2(n))
        print(n,r,floor(old),e,flush=True)
