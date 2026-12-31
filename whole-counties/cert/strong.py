from derive import *
import math
from local import evaluate
def run(name,D,limit,pct):
    M=tree(name,D,pct)
    m=gp.Model(env=env)
    m.Params.Threads=1;m.Params.InfUnbdInfo=1;m.Params.Method=1
    m.Params.Presolve=0
    m.Params.FeasibilityTol=1e-8
    X=[m.addVar(lb=a,ub=b) for a,b in M.bounds]
    for t,r in M.eq:m.addLConstr(gp.LinExpr(list(r.values()),[X[i] for i in r]),'<',t)
    m.setObjective(gp.quicksum(X[j] for j in M.order[0]))
    end=time.monotonic()+limit
    # Branch on fractional variables with large estimated impact.
    done=0
    def visit(depth):
        nonlocal done
        if time.monotonic()>end:raise TimeoutError
        m.optimize()
        if m.Status==3:
            vals=m.getAttr('FarkasDual')
            done+=1
            return [[i,round(x*1e19)] for i,x in enumerate(vals) if x>0 and round(x*1e19)]
        if m.Status!=2:raise ValueError
        target=m.ObjVal
        vals=m.getAttr('X')
        choices=[]
        for g,group in enumerate(M.order):
            for j in group:
                gap=abs(vals[j]-round(vals[j]))
                if gap>1e-7:choices.append((gap*[2,1,1,1][g],j))
        if not choices:raise ValueError
        best=-1
        for _,i in sorted(choices,reverse=True)[:(8 if depth<8 else 3)]:
            x=X[i];a,b=M.bounds[i];q=int(vals[i])
            if not a<=q<b:raise ValueError
            x.UB=q;m.optimize();s=(200 if m.Status==3 else m.ObjVal-target);x.UB=b
            x.LB=q+1;m.optimize();t=(200 if m.Status==3 else m.ObjVal-target);x.LB=a
            v=(.001+s)*(.001+t)
            if v>best or s==200 or t==200:
                best=v;pick=i
            if s==200 or t==200:break
        i=pick;x=X[i];a,b=M.bounds[i];q=int(vals[i])
        x.UB=q;M.bounds[i]=(a,q)
        l=visit(depth+1)
        x.UB=b;x.LB=q+1;M.bounds[i]=(q+1,b)
        r=visit(depth+1)
        x.LB=a;M.bounds[i]=(a,b)
        return [i,q,l,r]
    try:
        t=visit(0);validate(M,t)
        return t
    finally:
        print(name,done,flush=True);m.dispose()
for spec in sys.argv[1:]:
    name,pct=spec.split('/')
    pct=int(pct)
    for j,D in enumerate(C[name]):
        path=Path(f'trees/{name}-{j}-{pct}.xz')
        if path.exists() or evaluate(name,D):continue
        try:
            t=run(name,D,25,pct)
            path.write_bytes(lzma.compress(json.dumps(t,separators=(',',':')).encode(),preset=1))
            print(name,j,path.stat().st_size,flush=True)
        except (OverflowError,TimeoutError,ValueError,AssertionError,RecursionError) as ex:
            print(name,j,type(ex).__name__,flush=True)
            break
