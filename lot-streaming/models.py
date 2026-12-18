"""Three exact integer models from Section 7. Run this file for small tests.
Inputs p,t are Fractions. All times are expressed in integer ticks.
The original, separately timed implementation of B is in mipbench.py.
"""
from fractions import Fraction as F
from itertools import product
from math import lcm
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix
from check import brute

def solve(U, m, p, t, K, model):
    assert model in ('A','B','C') and 1<=K<=U and min(p,t,m)>0
    D=lcm(p.denominator,t.denominator)
    a,b=int(p*D),int(t*D)
    ub,integer=[],[]
    def variables(shape, upper=np.inf, integral=False):
        n=int(np.prod(shape))
        start=len(ub)
        ub.extend([upper]*n)
        integer.extend([int(integral)]*n)
        return np.arange(start,start+n).reshape(shape)
    M=variables((1,),D*U+b+a*U,True)[0]
    A=variables((K,))
    load=variables((K,m))  # completion times in A, suffix quantities in B and C
    if model=='C':
        w=variables((K,m,U),1,True)
        def v(i): return [(h,1) for h in w[i].flat]
        def z(i,j): return [(h,q) for q,h in enumerate(w[i,j],1)]
        def s(i): return [term for j in range(m) for term in z(i,j)]
    else:
        active=variables((K,),1,True)
        size=variables((K,),U,True)
        x=variables((K,m),1,True)
        qty=variables((K,m))
        def v(i): return [(active[i],1)]
        def s(i): return [(size[i],1)]
        def z(i,j): return [(qty[i,j],1)]
    row,col,val,lo,hi=[],[],[],[],[]
    def mul(c,terms): return [(h,c*u) for h,u in terms]
    def add(terms,l=0,h=0):
        for j,c in terms:
            row.append(len(lo)); col.append(j); val.append(c)
        lo.append(l); hi.append(h)
    add([term for i in range(K) for term in s(i)],U,U)
    for i in range(K):
        if i: add(v(i-1)+mul(-1,v(i)),0,np.inf)
        if model=='C':
            add(v(i),0,1)
        else:
            add(s(i)+mul(-1,v(i)),0,np.inf)
            add(s(i)+mul(-U,v(i)),-np.inf,0)
            add([(h,1) for h in x[i]]+mul(-1,v(i)))
            add([(h,1) for h in qty[i]]+mul(-1,s(i)))
        add([(A[i],1)]+mul(-D,s(i))+mul(-b,v(i))+([(A[i-1],-1)] if i else []))
        for j in range(m):
            if model!='C': add(z(i,j)+[(x[i,j],-U)],-np.inf,0)
            if model=='A':
                H=D*U+(i+1)*b
                lhs=[(load[i,j],1)]+mul(-a,z(i,j))
                add(lhs+([(load[i-1,j],-1)] if i else []),0,np.inf)
                add(lhs+[(A[i],-1),(x[i,j],-H)],-H,np.inf)
                if i==K-1: add([(M,1),(load[i,j],-1)],0,np.inf)
            else:
                add([(load[i,j],1)]+mul(-1,z(i,j))+([(load[i+1,j],-1)] if i+1<K else []))
                add([(M,1),(A[i],-1),(load[i,j],-a)],0,np.inf)
    mat=coo_matrix((val,(row,col)),shape=(len(lo),len(ub))).tocsc()
    obj=np.zeros(len(ub)); obj[M]=1
    res=milp(obj,integrality=integer,bounds=Bounds(0,ub),
             constraints=LinearConstraint(mat,lo,hi),options=dict(mip_rel_gap=0))
    if not res.success or abs(res.fun-round(res.fun))>1e-5:
        raise RuntimeError(res.message)
    return F(round(res.fun),D)

if __name__=='__main__':
    count=0
    for U,m,p,t in product(range(1,7),range(1,4),map(F,['1/3','2','7/2']),map(F,['1/5','1','4'])):
        for K in range(1,U+1):
            opt=brute(U,m,p,t,K)
            for model in 'ABC':
                got=solve(U,m,p,t,K,model)
                if got!=opt: raise AssertionError((model,U,m,p,t,K,opt,got))
            count+=1
    print(count,'instances matched exhaustive enumeration in each of A, B and C')
