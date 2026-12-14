"""Exact small quotient checks. Standard Python, no packages."""
from fractions import Fraction as F
from itertools import combinations
def kernels(m):
 # Enumerate each binary subspace once by its unique RREF basis.
 for d in range(m):
  for piv in combinations(range(m),d):
   entries=[(i,j) for i,p in enumerate(piv) for j in range(p+1,m) if j not in piv]
   for z in range(1<<len(entries)):
    basis=[1<<p for p in piv]
    for l,(i,j) in enumerate(entries):
     if z>>l&1:basis[i]|=1<<j
    K=[0]
    for h in basis:K.extend([u^h for u in K])
    if 1 not in K:yield m-d,K
def value(m,k):
 M=2**(m-1);q=2**(k-1)
 return min(F(M,2)-1,F(M+2*M//q,3)-1)
def test(m):
 counts=[0]*(m+1);best=[2**m]*(m+1)
 for k,K in kernels(m):
  counts[k]+=1
  def rep(x):return min(x^h for h in K)
  b=rep(1)
  Q={rep(i) for i in range(1<<m)}
  # Integer thirds or halves.
  if any(i&1 for i in K):
   den=2
   def L(x):return 0 if not x else (2 if x==b else 1)
   proof=F(2**m,4)-1
  else:
   den=3
   def L(x):return 0 if not x else (3 if x==b else (1 if x&1 else 2))
   proof=F(2**(m-1)+2*len(K),3)-1
  assert all(L(rep(x^y))<=L(x)+L(y) for x in Q for y in Q)
  v=F(sum(L(rep(x)) for x in range(3,1<<m,2)),den)
  assert v==proof
  best[k]=min(best[k],v)
 print(m,counts[1:],list(map(str,best[1:])))
 assert best[1:]==[value(m,k) for k in range(1,m+1)]
for m in range(3,7):test(m)
"""Verify the binary entropy comparisons without logs or roundoff."""
from fractions import Fraction as F
def less(x,y):
    # h_2(a/b) < c/d iff (b^b)^d < (a^a (b-a)^(b-a))^d 2^(bc)
    a,b=x.as_integer_ratio()
    c,d=y.as_integer_ratio()
    assert 0<a<b//2+1 and b**(b*d)<(a**a*(b-a)**(b-a))**d << (b*c)
    print(x,'entropy below',y)
for x,y in [('0.11','1/2'),('0.00732','1/16'),('0.3538','15/16'),('0.06','1/3')]:
    less(F(x),F(y))
assert 16*F('0.00732')*F('0.3538')==F('0.041437056')
