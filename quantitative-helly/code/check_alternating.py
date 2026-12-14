"""Optional independent finite checks. Python 3 with NumPy and SciPy.
The LP only searches for separators. Acceptance uses exact integer arithmetic.
"""
from itertools import combinations, product
from collections import Counter
from math import comb
import numpy as np
from scipy.optimize import linprog

def build(k,n):
    m=n+1
    unit=np.eye(m,dtype=int)
    vertices=[2*unit[i]-unit[(i+1)%k] for i in range(k)]
    for s in range(1,m+1,2):
        for S in combinations(range(m),s):
            if s==1 and S[0]<k: continue
            if s==3 and S[-1]<k:
                vertices.extend(sum(unit[list(S)])-2*unit[i] for i in S)
            else:
                c=min(S) if min(S)<k else 0
                tail=sorted(set(S)^{c})
                a=sum((-1)**j*unit[i] for j,i in enumerate(tail))
                vertices.extend([unit[c]+a,unit[c]-a])
    return np.array(vertices), unit[:k]

def sep(x,V):
    res=linprog(np.zeros(len(x)),V-x,-np.ones(len(V)),bounds=(None,None))
    if not res.success: raise ValueError(('LP',x))
    a=[int(round(t*1000000)) for t in res.x]
    def dot(y):return sum(i*int(j) for i,j in zip(a,y))
    if not all(dot(x)>dot(y) for y in V):raise ValueError(('rounding',x))

def check(k,n):
    V,X=build(k,n)
    def require(b):
        if not b:raise ValueError((k,n))
    require(len(V)==2**(n+1)+comb(k,3)-k)
    pts=set(map(tuple,V))
    require(len(pts)==len(V))
    for x in X:
        require(tuple(x) not in pts and any(tuple(2*x-v) in pts for v in V))
    sizes=Counter(Counter(map(tuple,np.vstack([V,X])%2)).values())
    require(sizes==Counter({3:comb(k,3),2:2**n-comb(k,3)}))
    # Enumerate the entire coordinate box intersected with the sum-one hyperplane.
    lo=V.min(axis=0);hi=V.max(axis=0)
    counts=[0,0]
    for prefix in product(*(range(a,b+1) for a,b in zip(lo[:-1],hi[:-1]))):
        last=1-sum(prefix)
        if not lo[-1]<=last<=hi[-1]:continue
        p=prefix+(last,)
        if p in pts:
            sep(p,V[np.any(V!=p,axis=1)])
            counts[0]+=1
        elif p not in set(map(tuple,X)):
            # Equalities at coordinate bounds restrict every representation.
            W=V
            for i,t in enumerate(p):
                if t in (lo[i],hi[i]):W=W[W[:,i]==t]
            if len(W):sep(p,W)
            counts[1]+=1
    require(counts[0]==len(V))
    print(f'n={n}, k={k}: {len(V)} vertices, {len(X)} nonvertices, {counts[1]} excluded',flush=True)
if __name__=='__main__':
    for n,k in [(2,3),(3,4),(5,3),(6,5),(7,8),(8,9),(8,6),(8,3)]:
        check(k,n)
