"""Exact score for a fixed rational polyhedral parameter domain.
Usage: python3 sector_score.py examples.json
Input list. Each item has counts q (height first) and integer homogeneous rows
rows. A row [b,a1,...,am] means b + sum(a_i lambda_i) >= 0.
The answer is an order estimate. Constants depend on the domain.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod,lcm,gcd
from functools import lru_cache
import json,sys

def rref(rows):
    A=[list(map(Q,r)) for r in rows]
    cols=[]
    for j in range(len(A[0]) if A else 0):
        i=len(cols)
        k=next((k for k in range(i,len(A)) if A[k][j]),None)
        if k is None:continue
        cols.append(j)
        A[i],A[k]=A[k],A[i]
        a=A[i][j]
        A[i]=[x/a for x in A[i]]
        for k in range(len(A)):
            if i!=k and A[k][j]:
                t=A[k][j]
                A[k]=[x-t*y for x,y in zip(A[k],A[i])]
    return A,cols

def rank(B):return len(rref(B)[1])
def dot(x,y):return sum(a*b for a,b in zip(x,y))

def rays(ineq,d):
    out=set()
    for B in combinations(ineq,d-1):
        A,p=rref(B)
        if len(p)!=d-1:continue
        j=next(i for i in range(d) if i not in p)
        v=[Q(0)]*d
        v[j]=Q(1)
        for k,i in enumerate(p):v[i]=-A[k][j]
        den=lcm(*(x.denominator for x in v))
        z=[int(den*x) for x in v]
        g=gcd(*z)
        for s in (-1,1):
            w=tuple(s*x//g for x in z)
            if all(dot(w,a)>=0 for a in ineq):out.add(w)
    return tuple(sorted(out))

@lru_cache(None)
def cones(rows,d):
    C=[]
    for t in product((-1,1),repeat=d-1):
        orth=[tuple(s*int(i==k) for k in range(d)) for i,s in enumerate((1,)+t)]
        R=rays(tuple(dict.fromkeys(rows+tuple(orth))),d)
        if any(v[0]>0 for v in R):C.append(R)
    if not C:raise ValueError('empty parameter domain')
    return C

def simplex(q,G,L):
    q=list(q)
    if all(g[0] for g in G):q[0]=q[1]
    weight=lambda g:max(q[i] for i,x in enumerate(g) if x)
    piv=[]
    E=[]
    pw=[]
    for g in sorted(G,key=lambda g:(weight(g),g)):
        a=list(map(Q,g))
        for i,b in zip(piv,E):
            c=a[i]/b[i]
            a=[x-c*y for x,y in zip(a,b)]
        j=next(i for i,x in enumerate(a) if x)
        piv.append(j)
        E.append(a)
        pw.append((q[j],weight(g)))
    assert sorted(piv)==list(range(len(q)))
    den=1
    prefix=1
    for k,u in enumerate(sorted((p*w for p,w in pw),reverse=True),1):
        prefix*=u
        den=max(den,prefix**(L//(k+1)))
    return Q(prod(q)**L,den),pw

def score(q,rows,*,raw=False):
    if not q or not all(type(i)==int and i>0 for i in q):raise ValueError('positive counts required')
    if not all(len(a)==len(q) and all(type(x)==int for x in a) for a in rows):raise ValueError('integer rows of length d required')
    C=cones(tuple(map(tuple,rows)),len(q))
    V=[v for c in C for v in c]
    keep=[]
    for i in sorted(range(len(q)),key=lambda i:-q[i]):
        if rank([[v[j] for j in keep+[i]] for v in V])>len(keep):keep.append(i)
    r=len(keep)
    if r==1:return dict(rank=r,columns=keep,power=1,value='1')
    L=lcm(*range(2,r+2))
    hits=[]
    for R in C:
        G=[tuple(abs(v[j]) for j in keep) for v in R]
        for B in combinations(G,r):
            if rank(B)<r:continue
            hits.append(simplex([q[j] for j in keep],B,L))
    best,pw=max(hits)
    return dict(rank=r,columns=keep,power=L,value=best if raw else str(best),pivot_weights=pw,simplices=len(hits))
if __name__=='__main__':
    for z in json.load(open(sys.argv[1])):
        print(z['name'],json.dumps(score(z['q'],z['rows'])))
