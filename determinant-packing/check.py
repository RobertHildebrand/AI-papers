from fractions import Fraction as Q
from pathlib import Path
from math import ceil
def shape(a,b,k):
    return max(0,min(k,a,b,a+b-k))
def cost(a,b,k):
    return (a*b-a%k*(b%k))//k+min(a%k,b%k)
def verify(rows,n,N=None):
    bound=sum(w for a,b,w in rows)
    bound+=Q(2,n+1) if N is None else Q(1,N)
    worst=Q(2)
    for k in range(1,n+1):
        d=Q(k)
        if (N,k)==(8,3): d=Q(341,100)
        if (N,k)==(9,2): d=Q(258,125)
        if (N,k)==(9,4): d=Q(87,20)
        c=sum(w*shape(a,b,k)/cost(a,b,k) for a,b,w in rows if a+b>k)
        if N:c+=d/N**2
        worst=min(worst,c*d)
        if c*d<1: print('failed',N,k,float(c*d));break
    print(N,float(bound),float(worst))
    assert worst>=1
    return bound
small=[[],[ ],[750000],[888889],[750000,375000],[750000,420000],[729167,319445,250000],[727325,323130,272109],[782495,293766,194966,90018],[804416,255255,277608,37379]]
for N in range(2,10):
    rows=[(i,2 if i==3 and N>=8 else 1,Q(w,10**6)) for i,w in enumerate(small[N],1)]
    assert verify(rows,N//2,N)<Q(148625,100000)
rows=[(a,b,Q(w,10**12)) for a,b,w in (map(int,s.split()) for s in Path(__file__).with_name('giant.txt').read_text().splitlines())]
assert len(rows) == 68 and all(a >= b >= 1 and w >= 0 for a,b,w in rows)
assert verify(rows,2584)<Q(1679731,1000000)

# Lower endpoints of cosine intervals for the three roots of 8x^3-6x+1.
def poly(x):
    return 8*x**3-6*x+1
for a in (-9397,1736,7660):
    assert poly(Q(a,10000))*poly(Q(a+1,10000))<0
c=[Q(1),Q(7660,10000),Q(1736,10000),Q(-1,2),Q(-9397,10000)]
c+=c[1:][::-1]
for a in [[532],[877,572,226]]:
    for r in range(9):
        assert 1000+2*sum(v*c[(r*j)%9] for j,v in enumerate(a,1))>0
assert 2*705**2<1000**2
assert 1486250**37*1679731**3 <1500000**40
print("Fourier and 7.5 percent checks passed.")
