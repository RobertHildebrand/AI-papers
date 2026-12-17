"""Independent integer benchmark. Set HIGHS threads to one via SciPy passthrough."""
import csv, math, warnings, time, scipy, platform
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import coo_matrix
from fractions import Fraction as F
warnings.filterwarnings('ignore',message="Unrecognized options detected.*threads.*")
def solve(U,m,p,t,limit=1):
    K=U//2
    D=math.lcm(p.denominator,t.denominator)
    a,b=int(p*D),int(t*D)
    n=1+3*K+3*m*K
    upper=np.full(n,np.inf)
    integer=np.zeros(n,dtype=int)
    M=0
    integer[M]=1
    upper[M]=D*U+b+a*U
    v,s,A=np.arange(1,1+3*K).reshape(3,K)
    x,z,H=np.arange(1+3*K,n).reshape(3,K,m)
    upper[v]=upper[x]=1
    integer[v]=integer[x]=integer[s]=1
    row,col,val,lo,hi=[],[],[],[],[]
    def add(terms,l=0,h=0):
        for j,c in terms:
            row.append(len(lo)); col.append(j); val.append(c)
        lo.append(l); hi.append(h)
    add([(i,1) for i in s],U,U)
    for i in range(K):
        if i: add([(v[i-1],1),(v[i],-1)],0,np.inf)
        add([(s[i],1),(v[i],-1)],0,np.inf)
        add([(s[i],1),(v[i],-U)],-np.inf,0)
        add([(j,1) for j in x[i]]+[(v[i],-1)])
        add([(j,1) for j in z[i]]+[(s[i],-1)])
        add([(A[i],1),(s[i],-D),(v[i],-b)]+([(A[i-1],-1)] if i else []))
        for j in range(m):
            add([(z[i,j],1),(x[i,j],-U)],-np.inf,0)
            add([(H[i,j],1),(z[i,j],-1)]+([(H[i+1,j],-1)] if i+1<K else []))
            add([(M,1),(A[i],-1),(H[i,j],-a)],0,np.inf)
    mat=coo_matrix((val,(row,col)),shape=(len(lo),n)).tocsc()
    obj=np.zeros(n); obj[M]=1
    start=time.perf_counter()
    res=milp(obj,integrality=integer,bounds=Bounds(0,upper),constraints=LinearConstraint(mat,lo,hi),
             options=dict(time_limit=limit,threads=1,mip_rel_gap=0))
    return res,time.perf_counter()-start,D
if __name__=='__main__':
    from scipy.optimize._highspy._core import _Highs
    print(platform.python_version(),scipy.__version__,_Highs().version())
    solve(6,2,F(1),F(1))
    with open('grid.csv') as f, open('mip.csv','w') as g:
        w=csv.writer(g,lineterminator='\n')
        w.writerow('U t m p status seconds incumbent bound'.split())
        for r in csv.DictReader(f):
            res,secs,D=solve(int(r['U']),int(r['m']),F(r['p']),F(r['t']))
            opt=float(F(r['optimum']))*D
            assert res.status in (0,1),res
            assert res.fun is None or res.fun>=opt-1e-4
            assert res.mip_dual_bound is None or res.mip_dual_bound<=opt+1e-4
            if res.status==0: assert abs(res.fun-opt)<1e-4
            w.writerow([r[k] for k in ['U','t','m','p']]+[res.status,secs]+[None if y is None else y/D for y in (res.fun,res.mip_dual_bound)])
            g.flush()
