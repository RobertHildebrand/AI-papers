"""Exhaustive strict region search. All rows are integer, last entry is constant."""
from itertools import product
from math import gcd
from functools import lru_cache
import json
@lru_cache(None)
def fm(rows):
    # each row a means dot(a,(lambda,1)) > 0
    if not rows:return True
    if len(rows[0])==1:return all(r[0]>0 for r in rows)
    low,high,rest=[],[],set()
    for r in rows:
        if r[0]>0:low.append(r)
        elif r[0]<0:high.append(r)
        else:rest.add(r[1:])
    for a in low:
        for b in high:
            r=tuple(a[0]*y-b[0]*x for x,y in zip(a[1:],b[1:]))
            g=gcd(*r)
            if not g:return False
            rest.add(tuple(v//g for v in r))
    return fm(tuple(sorted(rest)))
def constraints(m,domain):
    out=[]
    for i in range(m):
        unit=tuple(int(k==i) for k in range(m))
        if domain!='full':out.append(unit+(0,))
        if domain in ('cube','cone','pinch'):out.append(tuple(-x for x in unit)+(1,))
    if domain=='cone':out.append((1,-1,0))
    if domain=='pinch':out.extend([(1,1,-1),(-1,-1,2)])
    return out
def check(B,rows):
    return all(fm(tuple(sorted(rows+[tuple(x-y for x,y in zip(u,v)) for v in B if u!=v]))) for u in B)
def solve(q,H,domain):
    slopes=list(product(*(range(i) for i in q)))
    rows=constraints(len(q),domain)
    count=0
    best=[]
    def search(i,B):
        nonlocal count,best
        if len(B)+len(slopes)-i<=len(best):return
        if i==len(slopes):
            best=B;return
        for h in range(H):
            Y=B+[slopes[i]+(h,)]
            count+=1
            if check(Y,rows):search(i+1,Y)
        search(i+1,B)
    search(0,[])
    assert check(best,rows)
    return dict(sides=q,height=H,domain=domain,capacity=len(best),tests=count,witness=best)
if __name__=='__main__':
    results=[]
    for q,H in [((2,2),1),((2,2),2),((3,2),3),((3,2),4),((3,3),2),((4,2),3),((2,2,2),2),((2,2,2),3)]:
        r={}
        for dom in ['cube','orthant','full']+(['cone','pinch'] if len(q)==2 else []):
            fm.cache_clear()
            z=solve(q,H,dom)
            r[dom]=z['capacity']
            results.append(z)
        print(q,H,r,flush=True)
        assert r['cube']<=r['orthant']<=r['full']
        if len(q)==2:assert max(r['cone'],r['pinch'])<=r['cube']
    print(sum(z['tests'] for z in results),'candidate families')
    with open('oracle.json','w') as out:json.dump(results,out,indent=1)
