"""Exact checks for the three-dimensional flag estimate. Python 3, no dependencies."""
from fractions import Fraction as Q
from math import ceil
def logbounds(x):
    # 2 atanh(t) with the tail bounded by a geometric series.
    assert x>=1
    t=(x-1)/(x+1)
    n=32
    lo=2*sum(t**(2*j+1)/(2*j+1) for j in range(n))
    return lo,lo+2*t**(2*n+1)/((2*n+1)*(1-t*t))
def lower(x): return logbounds(x)[0]
def upper(x): return logbounds(x)[1]
if not __debug__: raise RuntimeError("Do not use -O")
a=Q(647,1000)
b=Q(699,1000)
L2=lower(Q(2))
assert lower(Q(15,7))>=a*Q(8,7)
assert lower(Q(3))+Q(2,7)*L2>=2*a
assert 3*lower(Q(3))-2*a>=2
for k,D in zip(range(4,11),[0,0,1,2,5,8,12]):
    x=3-Q(6,k)
    assert lower(x)+Q(D,k*(k-2))*L2>=b*(x-1)
# Machin's formula and alternating upper and lower bounds for arctan
def atan(x,n): return sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(n))
pi_hi=16*atan(Q(1,5),11)-4*atan(Q(1,239),4)
assert pi_hi<Q(355,113)
C=Q(256,189)
target=upper(pi_hi**2/4)-Q(4,3)*lower(C)
assert target<Q(499,1000)
assert min(a*Q(21,27),a*Q(14,20)+Q(1,20),b*Q(15,21))>Q(499,1000)
assert (1+a)*Q(9,15)>upper(pi_hi**2/4)
for E in range(6,20):
    n=(E+2)//3+2
    U=ceil(Q(2*E*(n-3),3*n))
    assert Q(E**2,36*U)**3<C**2
    if E<=14: assert E**2<=36*U
for r in range(4,10):
    # area U >= r^3/(4 pi^2), and U is integral
    l=max(r-2,ceil(r**3/(4*pi_hi**2)))
    assert 6*l>=r*(r-1)
    assert 9*l>=r*r
print("Passed all rational checks for the 3D argument.")
for d,W,c in [(4,12*pi_hi**2,891),(5,64*pi_hi**2,777),(6,120*pi_hi**3,683)]:
    assert W**2*Q(2,d)**(d-1)<(Q(c,1000)*(d+1))**(d+1)
assert (2*pi_hi/Q(27,10))**4<Q(7,2)**3
print('Passed coefficient checks in the simple case.')
