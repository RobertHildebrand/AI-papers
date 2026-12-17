"""Run with the Pure directory as working directory. Python 3, standard library only."""
from fractions import Fraction as F
from math import comb,prod,pi,sqrt,e,log,lgamma,exp
from pathlib import Path
if not __debug__:
    raise SystemExit("Run without -O to enable assertions")
tests=[tuple(map(int,line.split())) for line in Path('giant.txt').read_text().splitlines()]
coverage=[F(0)]*2585
num=0
for a,b,w in tests:
    v=[min(i,b,a+b-i) for i in range(a+b)]
    for k in range(1,2585):
        d=[0]*len(v)
        for i in range(1,len(v)):
            take=v[i]+(d[i-k] if i>=k else 0)
            d[i]=max(d[i-1],take)
        num+=1
        assert d[-1]==(a*b-(a%k)*(b%k))//k+min(a%k,b%k)
        if k<len(v):coverage[k]+=F(w*v[k]*k,10**12*d[-1])
worst=min(range(1,2585),key=lambda k:coverage[k])
mass=sum(F(w,10**12) for a,b,w in tests)+F(2,2585)
assert coverage[worst]>=1 and mass<F(1679731,10**6)
print(num,'DP checks. Lowest coverage',worst,coverage[worst],float(coverage[worst]),'mass',mass,float(mass))
# Select two-bit coordinates first and then extend through single-bit coordinates.
T=F(0)
for b in range(3):
    p=prod(F(4-2**j,4) for j in range(b))
    for c in range(8-b):
        ext=prod(F(128-2**j,128) for j in range(b,b+c))
        T+=comb(26,b)*2**b*comb(26-b,c)*p*ext
T/=512**2
assert T==F(959192618806361,17592186044416)
print('26D multiplier',T,'conservative ratio',float(2*T*7*4**13/(26*22*comb(26,13))*F(99995,100000)**25)*sqrt((25/26)**25/26))
# Radial moments via successive term ratios; numerical diagnostic only.
arr=[[],[]]
for n in range(2,257):
    v=g=F(1)
    for j in range(n):
        v*=F(2*(j+2)*(n-j),(j+1)*(n+j+1))
        g+=v
    k=n*log(pi)/2-lgamma(1+n/2)
    arr[0].append((exp((2*lgamma(n+1)+3*k+log(g))/n)/sqrt(n),n))
    arr[1].append((exp((n*log(4)+2*log(comb(2*n,n))+log(g)-k)/n)/sqrt(n),n))
print('Maxima 2..256',*[max(a) for a in arr])
print('Limiting constants',1.5*sqrt(2*pi/e),9*(2*pi)**1.5/(8*sqrt(e)),72/sqrt(2*pi*e))
