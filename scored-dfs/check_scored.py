"""Test the score-based DFS proof using exact arithmetic. Python 3 standard library."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from random import Random

rng=Random(61573)
stats=Counter()

SMALL = {
    (4, 1): (26, 8, [-9, -18, -18, -15], [[2, -3, 0], [4, -2, -3, 0]]),
    (5, 0): (169, 27, [-71, -142, -142, -133], [[-9, -15, -20, 0]]),
    (5, 1): (3684, 1005, [-1134, -2268, -2679, -2679, -1887], [[213, -264, -215, 137], [411, -198, -264, -215, 137]]),
    (6, 0): (518, 80, [-227, -454, -454, -438, -406], [[-16, -32, -44, -55, 0]]),
    (6, 1): (11217, 2803, [-3820, -7640, -8732, -9096, -8414, -7650], [[749, -684, -764, -682, 364], [1092, -343, -684, -764, -682, 364]]),
    (7, 0): (12078, 1825, [-5264, -10528, -10528, -10528, -10253, -9528], [[-275, -525, -725, -870, -1044, 0]]),
    (7, 1): (23966, 5596, [-7863, -15726, -18024, -20050, -19420, -18370, -14590], [[1396, -1050, -1386, -1258, -1050, 1081], [2026, -630, -1050, -1386, -1258, -1050, 1081]]),
    (8, 0): (23080, 3400, [-6949, -13898, -18947, -20630, -20155, -19680, -18655], [[-475, -775, -1025, -1275, -1207, -475, 1683]]),
    (8, 1): (411450, 89970, [-99615, -199230, -286620, -315750, -344880, -335520, -321480, -255960], [[19770, -14040, -17940, -16075, -13871, 3381, 29130], [29130, -9360, -14040, -17940, -16075, -13871, 3381, 29130]]),
}


def analytic(k,mix):
    T=k+mix-2
    r=Q(T,T+1)
    if mix:
        x=(T+r)*r**(k-3)
        q=(2+x)/(2*k+4+x)
    else:
        q=r**T/(2+r**T)
    c=(1-q)/2
    A=[-c]+[-2*c]*T
    W=[[q-c*r**(g-3)]+[-c*r**(g-3-i)/(T+1) for i in range(1,g-2)]+[0]
       for g in range(k,k+mix+1)]
    from math import lcm
    D=lcm(q.denominator,c.denominator,*(x.denominator for w in W for x in w))
    return D,int(D*q),[int(D*a) for a in A],[[int(D*b) for b in w] for w in W]

def certificate(k,mix,cert):
    D,q,A,W=cert
    T=k+mix-2
    assert D>0 and 0<=q<D and 3*q<D and len(A)==T+1 and len(W)==1+mix
    assert all(2*A[t]<=A[t-1]+A[t+1] for t in range(1,T))
    for g,w in enumerate(W,k):
        assert len(w)==g-1 and sum(w)<=q+A[0]
        for i in range(g-1):
            bound=min(A[t]+t*w[i] for t in range(T+1))
            for j in range(1,g-i):
                assert sum(w[:i])-q+(j-1)*A[0]+A[g-1-i-j]<=bound
        assert D+A[g-3]<=q
        for h,u in enumerate(W,k):
            assert D+A[g-3]+A[h-3]+u[0]<=2*q+A[1]+w[0]
            assert A[g-2]<=(h-1)*w[0]
            if mix:assert D+A[g-2]<=q+T*w[0]+(h-1)*W[1][0]
        if mix:
            for t in range(T+1):
                assert D+A[g-2]<=2*q+T*w[0]+A[t]+t*W[1][0]
    return 1+Q((k-2)*D+2*q,(3*k-4)*D)

def fit(k, mix):
    """Minimize q by the LP in Section 4. Optional NumPy/SciPy dependency.

    Tied optima can give different arrays. Only return a candidate after
    validating every inequality by independent integer arithmetic.
    """
    from math import lcm
    import numpy as np
    from scipy.optimize import linprog
    if k<4 or mix not in (0,1): raise ValueError('Require k >= 4 and mix = 0 or 1')
    gs=range(k,k+1+mix)
    T=k+mix-2
    size=2+T+sum(g-1 for g in gs)
    unit=np.eye(size)
    q=unit[0]
    A=unit[1:T+2]
    W={}
    off=T+2
    for g in gs:
        W[g]=unit[off:off+g-1]
        off+=g-1
    rows=[]
    rhs=[]
    def le(row,right=0):
        rows.append(row)
        rhs.append(right)
    for t in range(1,T):
        le(2*A[t]-A[t-1]-A[t+1])
    for g,w in W.items():
        le(sum(w)-q-A[0])
        for i in range(g-1):
            for j in range(1,g-i):
                left=sum(w[:i])+(j-1)*A[0]+A[g-1-i-j]-q
                for t in range(T+1):
                    le(left-A[t]-t*w[i])
        le(A[g-3]-q,-1)
        for h,u in W.items():
            le(A[g-3]+A[h-3]+u[0]-2*q-A[1]-w[0],-1)
            le(A[g-2]-(h-1)*w[0])
            if mix:
                le(A[g-2]-q-T*w[0]-(h-1)*W[k+1][0],-1)
        if mix:
            for t in range(T+1):
                le(A[g-2]-2*q-T*w[0]-A[t]-t*W[k+1][0],-1)
    sol=linprog(q,A_ub=rows,b_ub=rhs,bounds=(None,None),method='highs')
    if not sol.success: raise ValueError(sol.message)
    def unpack(D,y):
        return D,y[0],y[1:T+2],[y[T+2+(g-k)*(k-1):T+2+(g-k)*(k-1)+g-1] for g in gs]
    # First attempt a small rational reconstruction.
    for limit in (10**4,10**6,10**7,10**8):
        z=[Q(float(v)).limit_denominator(limit) for v in sol.x]
        D=lcm(*(v.denominator for v in z))
        candidate=unpack(D,[int(v*D) for v in z])
        try:
            certificate(k,mix,candidate)
            return candidate
        except AssertionError:
            pass
    # Exact feasible rounding. Add a convex quadratic to repair tiny
    # second differences, shift A down for the root, then increase q
    # enough to cover every remaining residual.
    D=10**9
    y=[round(v*D) for v in sol.x]
    y[0]=max(0,y[0])
    def residual(row,r):
        return sum(int(a)*b for a,b in zip(row,y))-D*r
    delta=max([0]+[residual(row,r) for row,r in zip(rows[:T-1],rhs[:T-1])])
    for t in range(T+1):y[1+t]+=delta*t*t
    shift=max([0]+[residual(row,r) for row,r in zip(rows,rhs) if row[0]==0])
    for t in range(T+1):y[1+t]-=shift
    y[0]+=max([0]+[residual(row,r) for row,r in zip(rows,rhs)])
    candidate=unpack(D,y)
    certificate(k,mix,candidate)
    return candidate

def sample(k,n,extra):
    assert n*k%2==0
    edges={tuple(sorted((i,(i+j)%n))) for i in range(n) for j in range(1,k//2+1)}
    if k%2: edges.update((i,i+n//2) for i in range(n//2))
    for _ in range(2*n):
        (u,v),(w,z)=rng.sample(sorted(edges),2)
        if len({u,v,w,z})<4:continue
        new={tuple(sorted(e)) for e in [(u,w),(v,z)]}
        if not new & edges:
            edges.difference_update([(u,v),(w,z)])
            edges.update(new)
    left=set(range(n))
    for _ in range(extra):
        opts=[e for e in combinations(sorted(left),2) if e not in edges]
        if not opts:break
        e=rng.choice(opts);edges.add(e);left.difference_update(e)
    g=[[] for _ in range(n)]
    for u,v in sorted(edges):g[u].append(v);g[v].append(u)
    for adj in g:rng.shuffle(adj)
    return g

def connected(g,k):
    for cut in combinations(range(len(g)),k-1):
        left=set(range(len(g)))-set(cut)
        todo=[left.pop()]
        for i in todo:
            for j in g[i]:
                if j in left: todo.append(j);left.remove(j)
        if left:return False
    return True

def verify(g,k,allcuts=False):
    n=len(g);M=n-2;d=k-2;V=range(n);high={i for i in V if len(g[i])==k+1}
    assert all(len(g[v]) in (k,k+1) and len(set(g[v]))==len(g[v]) and v not in g[v]
               and all(v in g[w] for w in g[v]) for v in V)
    mix=int(bool(high) or k==4)
    D,q,prices,W=SMALL.get((k,mix),analytic(k,mix))
    def score(v,i):
        return (W[len(g[v])-k]+[0])[i]
    adj=list(map(set,g)); seen=set();par={0:None};ch=[[] for _ in V]
    def dfs(u):
        seen.add(u)
        while True:
            opts=[v for v in g[u] if v not in seen]
            if not opts: return
            v=min(opts,key=lambda v:score(v,len(adj[v]&seen)-1))
            ch[u].append(v);par[v]=u;dfs(v)
    dfs(0)
    assert len(par)==n and len(ch[0])==1
    root=ch[0][0];I=set(V)-{0,root}
    back=[[] for _ in V];up=[[] for _ in V]
    for v in par:
        if not v:continue
        x=par[v]
        while x:
            if par[x] in adj[v]:back[x].append(v);up[v].append(par[x])
            x=par[x]
    t=list(map(len,back));L=ch.count([])
    thin={u for u in V if u and len(ch[u])==1 and not up[u]}
    risk={i for i in I if t[i]==d+1 and i in thin}
    cover=set()
    for i in par:
        if i in risk and i not in cover:cover.add(ch[i][0])
    P=len(cover)
    forced={i for v in thin if not t[v] for i in (v,ch[v][0])}
    rows=[];kinds=[]
    for u in V:
        if not u or len(ch[u])!=2 or up[u]:continue
        if t[u]==0:
            row={u,*ch[u]}-forced;kinds.append(('U',u))
            if len(ch[par[u]])==1: stats['single stem']+=1
        elif t[u]==1 and (w:=back[u][0]) in ch[u] and len(ch[w])==len(up[w])==1:
            row={u,*ch[u],ch[w][0]}-{w};kinds.append(('D',u))
        else:continue
        assert row<=I and not row&(forced|cover)
        rows.append(frozenset(row))
    opt={next(i for i in ch[u] if t[i]) for s,u in kinds}
    assert len(opt)==len(rows) and opt.isdisjoint(cover|forced)
    bill=sum(t[v]*score(v,len(up[v])) for v in V if v)
    credit=sum(sum(score(v,i) for i in range(len(up[v]))) for v in V if v)
    assert bill<=credit
    assert D*(len(rows)+P)+credit-bill<=q*M
    stats['pairs']+=1;stats['path payments']+=P
    for s,u in kinds:stats[s]+=1
    if not allcuts:return
    # Weights scaled by 3k-4. Contract root connector.
    unit=3*k-4
    y={i:d+2*(i in cover or i in opt) for i in I}
    edges=[];h=n
    for v in range(1,n):
        if t[v]:
            z=0
            if v!=root:
                z=h;h+=1;edges.append((par[v],z,y[v]))
            r=y[ch[v][0]] if v in thin else d+2
            edges.append((z,v,r))
            edges.extend((z,w,unit-2) for w in back[v])
            assert 2*t[v]-r<=(unit if v==root else y[v])
        else:edges.append((par[v],v,y[v]))
    if allcuts=='small':
        # Generate cuts by subsets of the expanded tree. Back edges have
        # scaled value unit-2, strictly greater than every tree value.
        tree=[(i,j,a) for i,j,a in edges if a!=unit-2]
        assert len(tree)==h-1
        below={0:0};tr=[]
        children=[[] for _ in range(h)]
        for i,j,a in tree:children[i].append((j,a))
        def visit(i):
            mask=1<<i
            for j,a in children[i]:
                sub=visit(j);tr.append((sub,a));mask|=sub
            return mask
        assert visit(0)==(1<<h)-1
        def masks():
            for l in (1,2,3):
                for subset in combinations(tr,l):
                    mask=0
                    for sub,a in subset:mask^=sub
                    yield mask
        test=masks()
    else:test=range(2,1<<h,2)
    for mask in test:
        even,odd=0,100*unit
        for i,j,a in edges:
            if (mask>>i ^ mask>>j)&1:
                even,odd=min(even+unit-a,odd+a),min(odd+unit-a,even+a)
        assert odd>=unit,(k,g,edges,mask,odd)
        stats['cut checks']+=1
    stats['tested instances']+=1

def weaker_example():
    """Two K6 blocks with an alternating 8-cycle, as in Section 8."""
    g=[[] for _ in range(12)]
    def edge(u,v):
        g[u].append(v)
        g[v].append(u)
    for s in (0,6):
        for u,v in combinations(range(6),2):
            if (u,v) not in [(0,1),(2,3)]:
                edge(s+u,s+v)
    for i in range(4):
        edge(i,6+i)
        edge(6+i,(i+1)%4)
    assert connected(g,4) and not connected(g,5)
    assert sorted(map(len,g))==[5]*4+[6]*8
    smallest=[]
    for v in range(12):
        remaining=[i for i in range(12) if i!=v]
        e=[(i,j) for i in remaining for j in g[i] if i<j and j!=v]
        def cuts():
            for mask in range(1,1<<10):
                shore={u for j,u in enumerate(remaining[1:]) if mask>>j&1}
                yield sum((x in shore)!=(y in shore) for x,y in e)
        smallest.append(min(cuts()))
    assert min(smallest)==4
    print('Section 8: vertex connectivity 4, edge connectivities after deletion',smallest)
    verify(g,5,True)


if __name__=='__main__':
    import sys
    if not __debug__: raise RuntimeError("Run with Python assertions enabled")
    if len(sys.argv)>1:
        if len(sys.argv)!=4 or sys.argv[1]!='--fit':
            raise SystemExit('Use --fit K 1 for the full class or --fit K 0 for regular graphs')
        k,mix=map(int,sys.argv[2:])
        cert=fit(k,mix)
        print('D, Dq, DA, DW:',cert)
        print('Verified coefficient:',certificate(k,mix,cert))
        raise SystemExit
    for key,values in SMALL.items():
        print('k, mixed',key,'coefficient',certificate(*key,values))
    for k in range(4,101):
        for mix in (0,1):certificate(k,mix,analytic(k,mix))
    print('General formulas checked through k=100',flush=True)
    for k in range(4,9):
        for n in range(k+1,11):
            if n*k%2:continue
            for i in range(8):
                g=sample(k,n,0 if i%2==0 else rng.randint(1,n//2))
                if connected(g,k):verify(g,k,True)
    print('Certified connectivity and exhaustive cuts:',dict(stats),flush=True)
    stats.clear()
    for k in range(4,11):
        for _ in range(500):
            n=rng.choice([20,32,50,74])
            g=sample(k,n,rng.choice([0,1,n//4,n//2]))
            verify(g,k)
    print('Counting only, without connectivity assumption beyond a single root child:',dict(stats))

    stats.clear()
    targeted = [(4,
      [[8, 11, 10, 2], [5, 2, 9, 13, 11], [1, 0, 4, 5, 10], [8, 12, 10, 11, 9],
       [5, 2, 11, 6, 7], [2, 9, 7, 1, 4], [13, 4, 12, 8, 7], [6, 4, 8, 12, 5],
       [9, 6, 0, 7, 3], [5, 3, 1, 10, 8], [3, 12, 9, 0, 2], [1, 4, 3, 13, 0],
       [6, 3, 13, 7, 10], [1, 12, 11, 6]]),
     (4,
      [[2, 10, 11, 14, 9], [15, 2, 11, 12], [9, 0, 16, 1], [5, 15, 14, 4], [21, 6, 3, 5],
       [12, 3, 18, 4], [4, 7, 20, 8], [17, 8, 20, 6], [19, 6, 7, 9], [2, 8, 16, 0],
       [17, 0, 20, 14], [1, 14, 21, 17, 0], [13, 5, 1, 22], [23, 20, 12, 15], [11, 10, 0, 3],
       [3, 16, 13, 1], [9, 15, 2, 21], [11, 7, 10, 19], [22, 23, 19, 5], [8, 22, 18, 17],
       [6, 7, 13, 10], [16, 11, 4, 23], [19, 23, 18, 12], [18, 22, 13, 21]]),
     (4,
      [[1, 11, 4, 2, 22], [7, 0, 3, 14, 2], [4, 6, 1, 0], [22, 4, 5, 1, 8], [2, 5, 3, 14, 0],
       [3, 6, 4, 12, 13], [5, 2, 11, 13], [1, 15, 10, 19], [22, 3, 9, 18],
       [14, 15, 20, 8, 16], [18, 14, 19, 7], [0, 6, 13, 12], [21, 5, 11, 20, 14],
       [11, 6, 21, 5], [12, 1, 9, 10, 4], [18, 9, 23, 7, 16], [17, 19, 9, 15],
       [16, 23, 21, 18], [17, 10, 15, 8], [23, 10, 16, 7], [21, 9, 12, 22], [12, 17, 20, 13],
       [3, 8, 0, 23, 20], [19, 22, 17, 15]]),
     (5,
      [[7, 8, 20, 18, 21, 13], [8, 6, 4, 12, 17], [14, 3, 4, 6, 13, 10],
       [2, 15, 6, 14, 13, 5], [7, 15, 20, 5, 1, 2], [7, 12, 14, 3, 10, 4],
       [2, 3, 21, 17, 1, 7], [4, 10, 11, 0, 5, 6], [21, 0, 9, 1, 19, 10],
       [19, 14, 8, 12, 11], [18, 5, 8, 20, 7, 2], [13, 9, 19, 15, 7, 20],
       [1, 5, 16, 13, 9, 19], [12, 18, 11, 0, 3, 2], [5, 2, 3, 15, 21, 9],
       [3, 17, 14, 21, 11, 4], [17, 20, 21, 19, 12, 18], [18, 16, 15, 1, 19, 6],
       [0, 20, 13, 16, 10, 17], [17, 9, 12, 8, 16, 11], [0, 16, 18, 10, 4, 11],
       [6, 14, 15, 0, 16, 8]]),
     (5,
      [[6, 23, 13, 19, 12, 2], [9, 12, 15, 2, 4, 3], [0, 22, 23, 4, 7, 1],
       [1, 18, 16, 8, 14], [1, 8, 2, 5, 16], [19, 18, 4, 6, 12], [8, 18, 22, 5, 20, 0],
       [22, 8, 16, 2, 9], [6, 9, 4, 3, 7], [8, 21, 1, 15, 7], [15, 11, 19, 13, 21, 12],
       [23, 15, 10, 20, 14], [0, 1, 13, 21, 10, 5], [0, 12, 23, 10, 22], [17, 16, 3, 11, 22],
       [1, 11, 17, 10, 9], [17, 7, 4, 14, 3], [18, 19, 14, 16, 20, 15],
       [21, 6, 23, 3, 17, 5], [23, 10, 5, 17, 20, 0], [21, 11, 22, 19, 17, 6],
       [9, 10, 20, 18, 12], [13, 6, 7, 20, 14, 2], [0, 18, 13, 11, 19, 2]]),
     (5,
      [[9, 7, 21, 11, 20], [9, 2, 6, 5, 7], [18, 3, 1, 4, 13], [9, 5, 2, 6, 7],
       [5, 6, 8, 17, 2], [1, 6, 4, 16, 3], [17, 4, 5, 1, 3], [3, 12, 0, 1, 8],
       [21, 11, 7, 4, 10, 15], [10, 1, 0, 3, 12], [9, 12, 19, 17, 8], [12, 13, 21, 8, 0],
       [10, 7, 9, 19, 11], [20, 11, 19, 14, 2], [20, 13, 19, 15, 18],
       [18, 14, 17, 16, 8, 21], [18, 17, 5, 21, 15], [10, 15, 16, 6, 4], [2, 16, 20, 14, 15],
       [12, 13, 20, 10, 14], [18, 13, 19, 14, 0], [16, 0, 11, 8, 15]])]
    for k,g in targeted:
        assert connected(g,k)
        verify(g,k,'small')
    assert min(stats['D'],stats['U'],stats['path payments'])>=2
    print('Targeted cuts with up to three expanded tree edges:',dict(stats))
    stats.clear()
    weaker_example()
    print('Section 8 checks:',dict(stats))
