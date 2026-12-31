"""Pure-integer modular cuts. All proof reconstruction uses Python integers."""
from collections import defaultdict
def modular(M,spec):
    q,weights,upper,scale=spec
    assert type(q)==int and type(scale)==int and q>=2 and scale>=1
    a=defaultdict(int);b=0
    for j,t in weights:
        assert type(j)==type(t)==int and 0<=j<len(M.eq)
        rhs,row=M.eq[j];b+=t*rhs
        for i,v in row.items():a[i]+=t*v
    upper=set(upper)
    for i,v in a.items():b-=v*M.bounds[i][i in upper]
    r=b%q
    def g(v):
        h=v%q
        return min((q-r)*h,r*(q-h))
    lhs=defaultdict(int);target=r*(q-r)
    for j,t in weights:
        rhs,row=M.eq[j];u=g(t)
        target-=rhs*u
        for i,v in row.items():lhs[i]-=u*v
    for i,v in a.items():
        u=-g(-v) if i in upper else g(v)
        lhs[i]+=u;target+=u*M.bounds[i][i in upper]
    out={}
    for i,v in lhs.items():
        t=(v+scale//2)//scale
        target-=(v-t*scale)*M.bounds[i][v>t*scale]
        if t:out[i]=-t
    return (-target)//scale,out
