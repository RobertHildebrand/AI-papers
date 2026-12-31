"""Integer assignment of counties to possible incidence components."""
from linear import *
def cluster(name,B,control=False):
    G,w,k,L,U,b,E=instance(name)
    D=set(B)
    order=sorted(range(len(w)),key=lambda i:(i not in D,-w[i],i))
    M=Model()
    M.indices={}
    groups=defaultdict(list)
    roots=[];counts=[];slack=[]
    for h,i in enumerate(order):
        # Any actual component has a unique first county. For a pure
        # component, shortest whole paths from it must fit in one district.
        A=set(order[h:])
        dist={i:w[i]};todo=[i]
        for v in todo:
            for j in G[v]&A:
                p=dist[v]+w[j]
                if j not in dist or p<dist[j]:
                    if i in D or p<=U:dist[j]=p;todo.append(j)
        V=sorted(dist)
        top=min(k,sum(w[j] for j in V)//L)
        if not top:continue
        x={j:M.var(0,1) for j in V}
        root=x[i];roots.append(root)
        for j in V:
            groups[j].append(x[j])
            if j!=i:
                M.add(0,(1,[x[j]]),(-1,[root]))
                M.add(0,(1,[x[j]]),(-1,[x[t] for t in sorted(G[j]&x.keys()) if j in D or t in D or w[j]+w[t]<=U]))
        # Each chosen nonroot sends one unit toward the root.
        balance=defaultdict(list)
        flow={}
        for j in V:
            if j==i:continue
            for t in sorted(G[j]&x.keys()):
                if j not in D and t not in D and w[j]+w[t]>U:continue
                f=M.var(0,len(V)-1)
                flow[j,t]=f
                for v in (t,j):M.add(0,(1,[f]),(1-len(V),[x[v]]))
                balance[j].append((1,[f]))
                balance[t].append((-1,[f]))
        for j in V:
            if j!=i:M.equal(0,(-1,[x[j]]),*balance[j])
        if i in D:
            q=M.var(0,top)
            M.add(0,(1,[q]),(-top,[root]))
            lower={j:max(2,(w[j]+U-1)//U) for j in V if j in D}
            for j,r in lower.items():M.add(0,(r,[x[j]]),(-1,[q]))
            # Excess contacts needed beyond individual minima.
            z=M.var(0,k);slack.append(z)
            M.add(0,(1,[q]),(-1,[root]),(-1,[z]),*((1-r,[x[j]]) for j,r in lower.items()))
        else:q=root
        M.indices[i]=(x,flow,q,z if i in D else None)
        counts.append(q)
        M.add(0,(-U,[q]),*((w[j],[x[j]]) for j in V))
        M.add(0,(L,[q]),*((-w[j],[x[j]]) for j in V))
    for i in order:M.equal(1,(1,groups[i]))
    M.equal(k,(1,counts))
    T=E if control else E-1
    M.add(T-base(B,w,U),(1,slack))
    M.add(T-k,(-1,roots))
    return M
if __name__=='__main__':
    from repeat import check
    for j in map(int,sys.argv[1:]):
        n='CA_SS'
        m=cluster(n,C[n][j])
        print(j,len(m.bounds),check(m,250),flush=True)
