"""Exact rational bounds for the edge reduction. Run with Python 3."""
from fractions import Fraction as Q
from math import ceil, factorial
from functools import lru_cache
if not __debug__: raise RuntimeError("Use Python without -O")
@lru_cache(None)
def loglo(x):
    assert x>=1
    t=(x-1)/(x+1)
    return 2*sum(t**(2*i+1)/(2*i+1) for i in range(24))
a=Q(159,100)
assert Q(1643,1000)**5<12
def loghi(x):
    t=(x-1)/(x+1)
    return loglo(x)+2*t**49/(49*(1-t*t))
assert loghi(Q(5000,3643))<a/5
assert loghi(Q(2))<a/2 and loghi(Q(3))<a
assert Q(3)**2>a*a*3
assert 12*loglo(Q(3,2))-2*a>Q(168,100)
for r in range(5,10):
    assert 3*r*loglo(3*Q(ceil(Q(r**3,40)),r))>=Q(486,100)*(r-3)
assert 3*loglo(Q(6))>Q(486,100)
pi=Q(355,113) # classical upper bound
assert 4*pi*pi<40 and 2*loglo(12/pi**2)>Q(39,100)
assert 49*39>12*159
def partitions(s,m):
    if not s: yield []
    for i in range(1,min(s,m)+1):
        for tail in partitions(s-i,i):yield [i+3]+tail
def possible(e,n,r,A):
    W=sum(b*(n-t+int(n-t>max(r[:i]+r[i+1:]))) for i,(t,b) in enumerate(zip(r,A)))
    cost=sum(3*t*loglo(3*Q(b,t))-2*a*(t-3) for t,b in zip(r,A))
    return 36*ceil(Q(W,n))<e*e and cost<12*a-Q(39,100)*e
small=set()
for e in range(6,25):
 for n in range((e+2)//3+2,2*e//3+1):
  f=e+2-n
  for q in partitions(3*n-e-6,n-4):
   if len(q)>f:continue
   r=q+[3]*(f-len(q))
   A=[max(t-2,ceil(Q(t**3,40))) for t in r]
   if not possible(e,n,r,A):continue
   assert n>8 and 36*sum(A)>=e*e
   for i,t in enumerate(r):
    if t>=4:
     b=A.copy();b[i]=max(t,A[i])
     if possible(e,n,r,b):small.add((e,n,tuple(q),t))
    for j in range(i):
     b=A.copy()
     for h in (i,j):b[h]=max(r[h]-1,A[h])
     assert not possible(e,n,r,b)
print("Small exceptions before parity refinement",sorted(small))
assert small<={(23,10,(4,),4),(24,11,(6,),6)}
for e,n,q,t in small:
    triangles=e+1-n
    assert 36*ceil(Q(t*(n-t+1)+triangles*(n-2)+t,n))>=e*e
# For E>=25 a boundary midpoint would cost too much.
assert 2*9*loglo(Q(2))>12*a-Q(39,100)*25
assert 12*loglo(Q(3))-2*a>12*a-Q(39,100)*25
assert 3*loglo(Q(3))>2*a
rows=[]
for e in range(25,49):
 for n in range((e+2)//3+2,2*e//3+1):
  D=3*n-e-6
  for u in range(2*n-4,(e*e-1)//36+1):
   # require exp((1.68D-12a)/(2e)) <= (pi^2/12)*(36u/e^2)^2
   x=(Q(168,100)*D-12*a)/(2*e)
   if x>=0:continue
   lo=sum(x**j/factorial(j) for j in range(10))
   if lo<=pi**2/12*Q(36*u,e*e)**2:
    # Boundary is clean, so D quadrilaterals and f-D triangles.
    t=e+2-n-D
    q=u-2*n+4
    W=t*(2*n-9)-q*(n-7)-4*D-6*q+2*D*(n-3)
    if W>n*u: continue
    rows.append((e,n,u))
    assert n*n<16*u
expected = [(27,11,20),(29,12,23),(30,12,24),(31,13,26),(32,13,28),
            (33,13,29),(33,13,30),(33,14,30),(34,14,32),(35,14,34),
            (36,14,35),(37,15,38),(38,15,40),(39,15,42),(45,17,56)]
assert rows == expected
print(len(rows), rows)
print('Worst edge and facet coefficients squared',max(Q(e*e,u) for e,n,u in rows),max(Q((e+2-n)**2,u) for e,n,u in rows))
