from fractions import Fraction as Q
from itertools import permutations
from math import prod
n=100
c=Q(1,10);d=1-c;L=d+n*c
a=2*L-L**2/n
b=2*d-d*d*(n-1)/n
delta=Q(9,10)
assert a>delta and (a-delta)*(b-delta)>L**2*d**2*(n-1)/n**2
ratio=1-L/n*sum(d**(2*k) for k in range(n))
assert ratio>Q(42,100)>(1-delta/n)**n
print('original energy',float(ratio),'replacement upper bound',float((1-delta/n)**n))
def energy(x,t):
    return (1+t)*sum(v*v for v in x)+2*Q(707,1000)*(x[0]+x[1])*x[2]
for t in [Q(99,100),Q(1)]:
    x=[-2,-2,3]
    diff=0
    for p in permutations(range(3)):
        y=x.copy()
        for i in p:
            y[i]=-Q(707,1000)*(y[2] if i<2 else y[0]+y[1])
        diff+=energy(y,t)-energy(x,t)
    print('shift',t,'increase',diff/6)
    assert diff>0
# Independent exact check of the cross integral and the final-state formula.
from math import factorial
def integral(cs,power=0):
    poly=[1]
    for z in cs:
        poly=[a-z*b for a,b in zip(poly+[0],[0]+poly)]
    return sum(Q(v,i+power+1) for i,v in enumerate(poly))
for n in range(2,8):
    c=[Q((3*i+1)%11+1,13) for i in range(n)]
    d=[1-v for v in c];g=[Q((-1)**i*(i+1),7) for i in range(n)]
    G=sum(g);D=prod(d)
    total=0
    for p in permutations(range(n)):
        b=-G
        for i in p:
            total+=b*g[i]
            b=d[i]*(b+g[i])
        assert b==sum((prod(d[i] for i in p[j:])-D)*g[k] for j,k in enumerate(p))
    cross=0
    for i in range(n):
        cross-=G*g[i]*integral(c[:i]+c[i+1:])
        for j in range(n):
            if i!=j:
                cross+=d[i]*g[i]*g[j]*integral([1]+[c[k] for k in range(n) if k not in (i,j)])
    assert cross==total/factorial(n)
    print('integral and endpoint identities passed',n)
