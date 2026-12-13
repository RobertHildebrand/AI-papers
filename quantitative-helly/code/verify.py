"""Run python3 verify.py to check. Regenerate with --build (requires scipy)."""
import itertools as it, json, sys
from pathlib import Path
def examples():
    base=[(a,b,0) for a,b in it.product(range(-1,3),repeat=2)
          if (a in (0,1)) != (b in (0,1))]
    top=[(s*a,s*b,1) for s in (-1,1) for a,b in [(1,0),(0,1),(1,1)]]
    bottom=[(a,b,-1) for a,b in it.product(range(2),repeat=2)]
    yield '3-5',base+top+bottom,[],[(a,b,0) for a,b in it.product(range(2),repeat=2)]+[(0,0,1)]
    square=[(a,b) for a,b in it.product(range(2),repeat=2)]
    X=[(a,b,0) for a,b in square]+[(0,0,1)]
    yield '3-6',base+top+[(1+a,1+b,-1) for a,b,_ in top],[],X+[(1,1,-1)]
    V=[(a,b,0,0) for a,b,_ in base]
    for z,w in [(1,0),(0,1)]:
        V.extend((a,b,z,w) for a,b,_ in top)
        V.extend((a,b,-z,-w) for a,b in square)
    for a,b in square:
        V.extend([(-a,-b,1,1),(a,b,1,-1),(a,b,-1,1)])
    yield '4-6',V,[],[(a,b,0,0) for a,b in square]+[(0,0,1,0),(0,0,0,1)]
    for k,F in extra.items():
        E=[tuple(int(i==j) for i in range(k-1)) for j in range(k)]
        def point(i,j,h):
            return tuple(x+y-z for x,y,z in zip(E[i],E[j],E[h]))
        A=[point(i,j,h) for i,j in it.combinations(range(k),2) for h in range(k) if h not in (i,j)]
        D=[point(i,i,(i+1)%k) for i in range(k)]
        V=A+D+[tuple(row[:-1]) for row in F]
        yield str(k-1)+'-'+str(k),V,list(it.product((-1,1),repeat=k-1)),E
extra={7:[[1, -1, 1, -1, 1, 0, 0], [1, 1, -1, 1, -1, 0, 0], [-1, 1, 1, 1, 0, -1, 0], [1, 1, -1, -1, 0, 1, 0], [1, -1, 1, -1, 0, 0, 1], [1, 1, -1, 1, 0, 0, -1], [-1, 1, 1, 0, 1, -1, 0], [1, -1, 1, 0, -1, 1, 0], [-1, 1, -1, 0, 1, 0, 1], [1, -1, 1, 0, -1, 0, 1], [-1, 1, -1, 0, 0, 1, 1], [1, -1, 1, 0, 0, 1, -1], [-1, 1, 0, -1, 1, 1, 0], [1, -1, 0, 1, 1, -1, 0], [-1, 1, 0, -1, 1, 0, 1], [1, 1, 0, 1, -1, 0, -1], [-1, 1, 0, 1, 0, 1, -1], [1, -1, 0, -1, 0, 1, 1], [-1, -1, 0, 0, 1, 1, 1], [1, 1, 0, 0, -1, -1, 1], [1, 0, -1, 1, -1, 1, 0], [1, 0, 1, -1, 1, -1, 0], [-1, 0, 1, 1, -1, 0, 1], [1, 0, 1, -1, 1, 0, -1], [-1, 0, 1, -1, 0, 1, 1], [1, 0, -1, 1, 0, 1, -1], [-1, 0, -1, 0, 1, 1, 1], [1, 0, 1, 0, -1, 1, -1], [1, 0, 0, -1, 1, -1, 1], [1, 0, 0, 1, -1, 1, -1], [0, -1, 1, -1, 1, 1, 0], [0, 1, -1, 1, 1, -1, 0], [0, -1, -1, 1, 1, 0, 1], [0, 1, 1, -1, 1, 0, -1], [0, -1, -1, 1, 0, 1, 1], [0, 1, 1, -1, 0, 1, -1], [0, -1, -1, 0, 1, 1, 1], [0, 1, 1, 0, -1, -1, 1], [0, -1, 0, 1, 1, -1, 1], [0, 1, 0, 1, -1, 1, -1], [0, 0, 1, -1, 1, 1, -1], [0, 0, 1, 1, -1, -1, 1], [-1, -1, -1, 1, 1, 1, 1], [1, 1, 1, -1, -1, -1, 1]],6:[[-1, 1, 1, -1, 1, 0], [1, -1, -1, 1, 1, 0], [-1, 1, 1, 1, 0, -1], [1, -1, 1, -1, 0, 1], [-1, 1, -1, 0, 1, 1], [1, 1, 1, 0, -1, -1], [1, -1, 0, -1, 1, 1], [1, 1, 0, 1, -1, -1], [1, 0, -1, 1, -1, 1], [1, 0, 1, -1, 1, -1], [0, -1, -1, 1, 1, 1], [0, 1, 1, 1, -1, -1]]}
def twice(p): return tuple(2*x for x in p)
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def check(ok):
    if not ok: raise ValueError('invalid certificate')
build='--build' in sys.argv
path=Path(__file__).with_name('normals.json')
if build:
    import numpy as np
    from scipy.optimize import linprog
cert={} if build else json.loads(path.read_text())
for name,V,B,X in examples():
    d=len(V[0])
    check(len(set(V+X))==len(V)+len(X))
    check(all(any(twice(p)==tuple(i+j for i,j in zip(a,b)) for a,b in it.combinations(V,2)) for p in X))
    G=list(map(twice,V))+B
    check(all(len(g)==d and all(type(x)==int for x in g) for g in G))
    box=[range((min(col)+1)//2,max(col)//2+1) for col in zip(*G)]
    normals=[] if build else cert[name]
    count=0
    for p in it.product(*box):
        if p in X: continue
        y=twice(p)
        R=[g for g in G if g!=y]
        if build:
            res=linprog(np.zeros(d),np.array(R)-y,-np.ones(len(R)),bounds=(None,None))
            if not res.success: raise ValueError((name,p))
            normals.append([round(float(v)*10000) for v in res.x])
        a=normals[count]
        check(len(a)==d and all(type(x)==int for x in a))
        check(dot(a,y)>max(dot(a,g) for g in R))
        count+=1
    check(count==len(normals))
    cert[name]=normals
    print(name,len(V),'vertices,',len(X),'nonvertices,',count,'strict separations')
if build: path.write_text(json.dumps(cert))
