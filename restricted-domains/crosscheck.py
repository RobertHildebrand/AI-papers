"""Compare the general rule against separate closed forms in low dimensions."""
from itertools import product
from math import lcm,prod
from fractions import Fraction as Q
from sector_score import score
def direct(q,cube,L):
    H,*a=q
    if cube:H=min(H,max(a))
    b=[H]+a
    s=sorted([u*max(H,u) if cube else u*u for u in b],reverse=True)
    return Q(prod(b)**L,max(prod(s[:i])**(L//(i+1)) for i in range(1,len(s)+1)))
n=0
for m,values in [(1,[1,2,4,7,16]),(2,[1,2,4,8,27]),(3,[1,3,9])]:
    pos=[[0]+[int(i==k) for k in range(m)] for i in range(m)]
    box=pos+[[1]+[-i for i in r[1:]] for r in pos]
    for q in product(values,repeat=m+1):
        for rows in [box,pos,[]]:
            z=score(q,rows)
            x=direct(q,rows==box,z['power'])
            assert x==Q(z['value']),(q,rows,x,z)
            n+=1
print(n,'full, orthant and cube comparisons passed')
