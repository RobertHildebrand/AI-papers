from fractions import Fraction as F
from math import factorial as fact, comb
# Archimedean bounds from Machin, alternating series
def atan(q,k):
    return sum(F((-1)**i,(2*i+1)*q**(2*i+1)) for i in range(k))
lo=16*atan(5,12)-4*atan(239,13)
hi=16*atan(5,13)-4*atan(239,12)
def ball(n,p):
    if n<2:return F(1+n)
    return 2*p/n*ball(n-2,p)
from math import prod
def radial(n):
    return sum(F((j+1)*comb(n,j)*2**j,comb(n+j,j)) for j in range(n+1))
for n in range(2,100):
    a=radial(n)*fact(n)**2*ball(n,hi)**3
    b=radial(n)*4**n*comb(2*n,n)**2/ball(n,lo)
    assert a**2 < F(75,4)**(2*n)*n**n
    assert b**2 < F(114,5)**(2*n)*n**n
def p(r,k):
    return F(1)*prod(1-F(2**i,2**r) for i in range(k))
def mult(n,r,h):
    return sum(comb(n,a)*comb(a,b)*2**b*p(h,b)*p(r,a)/p(r,b) for a in range(r+1) for b in range(min(a,h)+1))/4**(r+h)
m=mult(26,7,2)
print(m)
ratio2=(2*F(7,22)*4**13/comb(26,13)*m/26*F(99995,100000)**25)**2*F(25,26)**25/26
print(float(ratio2),float(ratio2)**0.5)
assert ratio2>F(103,100)**2
