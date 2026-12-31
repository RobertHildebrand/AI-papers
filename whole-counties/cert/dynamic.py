"""Optional proof search. Gurobi suggests rows and branches. Replay uses portable.py."""
from derive import *
from cuts import strengthen
from replay import build
import math
def run(M,limit):
    m=gp.Model(env=env)
    m.Params.Threads=1;m.Params.InfUnbdInfo=1;m.Params.Method=1
    m.Params.Presolve=0;m.Params.FeasibilityTol=1e-8
    X=[m.addVar(lb=a,ub=b) for a,b in M.bounds]
    for t,r in M.eq:m.addLConstr(gp.LinExpr(list(r.values()),[X[i] for i in r]),'<',t)
    m.setObjective(gp.quicksum(X[j] for j in M.order[0]))
    end=time.monotonic()+limit
    cnt=0
    from gmi import separate
    M.specs=[]
    for _ in range(15):
        m.optimize()
        if m.Status!=2:break
        from fast import identify
        cuts=identify(M,m.getAttr("X")) if hasattr(M,"data") and _<18 else []
        if not cuts and _<6 and len(X)<8000:cuts+=separate(m,M)
        if not cuts:break
        for _,spec,b,a in cuts:
            M.specs.append(spec);M.eq.append((b,a))
            m.addLConstr(gp.LinExpr(list(a.values()),[X[i] for i in a]),'<',b)
    group={i:g for g,row in enumerate(M.order) for i in row}
    def visit(depth,retry=False):
        nonlocal cnt
        if depth and time.monotonic()>end:raise TimeoutError
        m.optimize()
        if depth and m.Status==2 and depth<32 and len(M.specs)<1200 and not retry:
            for cycle in range(2):
                added=identify(M,m.getAttr("X"))
                if not added:break
                for _,spec,b,a in added[:12]:
                    M.specs.append(spec);M.eq.append((b,a))
                    m.addLConstr(gp.LinExpr(list(a.values()),[X[i] for i in a]),'<',b)
                m.optimize()
                if m.Status!=2:break
        if m.Status not in (2,3):
            m.reset();m.optimize()
        if m.Status==3:
            vals=m.getAttr('FarkasDual');cnt+=1
            for power in [12,18,24]:
                leaf=[[i,round(x*10**power)] for i,x in enumerate(vals) if x>0 and round(x*10**power)]
                try:validate(M,leaf);return leaf
                except AssertionError:pass
            if not retry:
                m.reset();return visit(depth,True)
            raise ArithmeticError
        if m.Status!=2:raise ValueError(m.Status)
        v=m.getAttr('X')
        choices=[(abs(a-round(a))*[2,1.3,1,1,.001][group.get(i,4)],i) for i,a in enumerate(v) if abs(a-round(a))>1.e-7]
        if not choices:raise ValueError("no frac")
        best=-1;obj=m.ObjVal
        for _,j in sorted(choices,reverse=True)[:6 if depth<3 else 3]:
            z=X[j];lo,hi=M.bounds[j];t=math.floor(v[j])
            if not lo<=t<hi:continue
            z.UB=t;m.optimize();l=max(0,m.ObjVal-obj) if m.Status==2 else (500 if m.Status==3 else 0);z.UB=hi
            z.LB=t+1;m.optimize();r=max(0,m.ObjVal-obj) if m.Status==2 else (500 if m.Status==3 else 0);z.LB=lo
            score=(l+.0001)*(r+.0001)
            if score>best or max(l,r)==500:best=score;i=j;q=t
            if max(l,r)==500:break
        a,b=M.bounds[i];x=X[i];assert a<=q<b
        try:
            x.UB=q;M.bounds[i]=(a,q);l=visit(depth+1)
            x.UB=b;x.LB=q+1;M.bounds[i]=(q+1,b);r=visit(depth+1)
        finally:x.LB=a;x.UB=b;M.bounds[i]=(a,b)
        return [i,q,l,r]
    try:return visit(0)
    finally:m.dispose();print(cnt,end=' ')

if __name__=='__main__':
    from tighten import tighten
    name,j,limit,size,out=sys.argv[1:]
    r=next(row for row in csv.DictReader(open('repeats.csv'))
           if row['case']==name and row['choice']==j)
    assert r['model']!='cluster' and 1<=int(size)<=3
    M=strengthen(build(r),int(size))
    assert tighten(M)
    t=run(M,int(limit))
    validate(M,t)
    proof=dict(group_size=int(size),propagate=True,cuts=M.specs,tree=t)
    with lzma.open(out,'xt',preset=3) as f:json.dump(proof,f,separators=(',',':'))
    print('leaves,',len(M.specs),'cuts')
