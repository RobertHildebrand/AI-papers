"""Use a numerical LP solver only to propose branches and row multipliers."""
from linear import *
import gurobipy as gp
import time,lzma
env=gp.Env(empty=True);env.setParam('OutputFlag',0);env.start()
def derive(M,limit):
    m=gp.Model(env=env)
    m.Params.Threads=1;m.Params.InfUnbdInfo=1;m.Params.Method=1
    m.Params.Presolve=0
    m.Params.FeasibilityTol=1e-8
    X=[m.addVar(lb=a,ub=b) for a,b in M.bounds]
    for t,r in M.eq:m.addLConstr(gp.LinExpr(list(r.values()),[X[i] for i in r]),'<',t)
    end=time.monotonic()+limit
    def visit():
        if time.monotonic()>end:raise TimeoutError
        m.optimize()
        if m.Status==3:
            vals=m.getAttr('FarkasDual')
            return [[i,round(x*1e13)] for i,x in enumerate(vals) if x>0 and round(x*1e13)]
        if m.Status!=2:raise ValueError
        vals=m.getAttr('X')
        for group in M.order:
            diff,i=max(((abs(vals[j]-round(vals[j])),j) for j in group),default=(0,0))
            if diff>1e-7:break
        if diff<1e-7:raise ValueError
        x=X[i];a,b=x.LB,x.UB
        q=int(vals[i])
        if not a<=q<b:raise ValueError
        x.UB=q
        l=visit()
        x.UB=b;x.LB=q+1
        r=visit()
        x.LB=a
        return [i,q,l,r]
    try:
        t=visit()
        validate(M,t)
        return t
    finally:m.dispose()

if __name__=='__main__':
    Path('trees').mkdir(exist_ok=True)
    for name in sys.argv[1:] or sorted(C,key=lambda n:len(C[n])):
        G,w,k,L,U,b,E=instance(name)
        if max(k-len(w),base(C[name][0],w,U))>=E:continue
        for j,D in enumerate(C[name]):
            path=Path(f'trees/{name}-{j}.xz')
            if path.exists():continue
            from local import evaluate
            if evaluate(name,D):continue
            try:
                M=tree(name,D)
                t=derive(M,10)
                path.write_bytes(lzma.compress(json.dumps(t,separators=(',',':')).encode(),preset=1))
                print(name,j,path.stat().st_size,flush=True)
            except (OverflowError,TimeoutError,ValueError,AssertionError,RecursionError) as ex:
                print(name,j,type(ex).__name__,flush=True)
                break
