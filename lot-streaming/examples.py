from fractions import Fraction as F
from itertools import product
import numpy as np
from scipy.optimize import linprog
def solve(U,p,labels,a):
    k=len(a)
    eq=[[int(j==t) for j in labels]+[0] for t in [0,1]]
    ineq=[[int(j<=i)+(p[labels[j]] if j>=i and a[j]==a[i] else 0) for j in range(k)]+[-1] for i in range(k)]
    b=[-2*(i+1) for i in range(k)]
    r=linprog([0]*k+[1],ineq,b,eq,U)
    if not r.success: raise ArithmeticError
    x=[F(float(v)).limit_denominator(100000) for v in r.x]
    assert all(sum(i*j for i,j in zip(row,x))==u for row,u in zip(eq,U))
    assert all(sum(F(i)*j for i,j in zip(row,x))<=u for row,u in zip(ineq,b))
    v=[F(float(y)).limit_denominator(100000) for y in r.ineqlin.marginals]
    w=[F(float(y)).limit_denominator(100000) for y in r.eqlin.marginals]
    assert all(y<=0 for y in v)
    assert all(sum(F(i)*j for i,j in zip(row,v+w))<=c for row,c in zip(zip(*(ineq+eq)),[0]*k+[1]))
    assert sum(i*j for i,j in zip(v+w,b+U))==x[-1]
    return x[-1],labels,a,x[:-1],v,w
def cases(U,p):
    for k in range(2,5):
        for l in product(range(2),repeat=k):
            if len(set(l))!=2:continue
            for a in product(range(2),repeat=k-1):
                yield solve(U,p,l,(0,)+a)
if __name__=='__main__':
    for U,p in [([10,3],[1,5]),([5,5],[1.5,2])]:
        A=list(cases(U,p))
        print(len(A),min(A)[:4])
        print('rotation',min(x for x in A if all(v==i%2 for i,v in enumerate(x[2])))[:4])
        print('together',min(x for x in A if sum(i!=j for i,j in zip(x[1],x[1][1:]))==1)[:4])
