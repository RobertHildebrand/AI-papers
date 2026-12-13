"""Conservative rational inequalities for the symmetric four-stage workspace."""
from fractions import Fraction as F
from math import isqrt

def f(x): return F(str(x))
def root(x):
    k=isqrt(x.numerator*10**30//x.denominator)
    return F(k+1,10**15)
def hyp(a,b): return root(a*a+b*b)
r=f(.1553292)
g=f(9.81)
c=root(F(3))/2
D=f(.08041)
L=f(.580434)
assert r*r*(2-2*(c-F(1,10**15)))<D*D
assert f(.13397)<1-c and 1-c+F(1,10**15)<f(.134)
assert f(61.945)**2*g*g > (6*f(102.26))**2*(1-r*r*(2-2*c)/L**2)
assert hyp(r,f(.016637))<f(.157)
assert f(.0618)/(f(.38044)*f(16.57))<f(.00981)
R=f(.07)
dz=f(.00314)
M=f(16.57)
z=f(.46)
A=f(.1168)
assert hyp(f(.53)+dz,A+D+dz)<L
assert z-dz>f(.38044)
assert (A+D+dz)/(z-dz)<f(.44)
assert D/f(.4736611)<f(.17)
assert f(.44)+f(.17)+f(.02)<f(.95) # radians <55 degrees
bias=abs(f(13.135)-f(.8)*M)*R+f(.01498)*f(.02)
drift=f(.0618)*(f(.0112)/f(.5)+f(.0356)/f(.5)+(A+dz)/(z-dz))
assert bias+drift<M*f(.002)
print('First moment residual before compensation <=',float(bias+drift))
assert (f(.9)*f(.0112)+f(.0618)*f(.0112)/f(.5))/f(45.375)<f(.00026)
assert abs(f(.16)+(M*f(.16)+f(.9)*f(.64))/f(28.805)-f(.272))*R+(f(.9)*f(.002)+f(.0618)*(f(.0112)+f(.0356))/f(.5))/f(28.805)<f(.0003)
for mass,C,B,a,b in [(45.375,-.16,0,0,.00026),(28.805,-.48,.272,.002,.0003)]:
    mass,C,B,a,b=map(f,(mass,C,B,a,b))
    yaw=2*(R*(abs(C)*b+abs(B)*a)+a*b)/(r*r)
    amplitude=R*hyp(B,2*(abs(C)+f(.134)*B))+b+2*(a+f(.134)*b)
    peak=(1+yaw+2*amplitude/r)*hyp(1,(D+R*abs(C)+a)/f(.5))*mass*g/6
    print('Parallel stage bound',float(peak))
    assert peak<98
err=dz*(1+(A+D)/z)/(1-dz/z)
assert err<f(.00454)
k=root(F(12))*err/r
assert k<f(.102)
rms=root(1+8*(A/r)**2)/(1-k)
peak=(1+4*A/r+6*err*rms/r)*hyp(1,(A+D+err)/z)*f(12.235)*g/6
print('Tilted stage bound',float(peak))
assert peak<98
