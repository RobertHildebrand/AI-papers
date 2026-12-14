"""Finite checks for the split exclusion lemma. Python 3.10+, no dependencies."""
from itertools import combinations, product
from functools import lru_cache
from collections import Counter

def norm(es):
    return sorted(tuple(sorted(e)) for e in es)

P = norm([(i,(i+1)%5) for i in range(5)] +
         [(i,i+5) for i in range(5)] +
         [(i+5,5+(i+2)%5) for i in range(5)])

def dot(second):
    cut = [(0,1), second]
    return norm([e for e in P if e not in cut] +
                [(i+8,j+8) for i,j in P if i>1] +
                list(zip((0,1,*second),(10,14,12,13))))

def adj(edges):
    d = {v:set() for e in edges for v in e}
    for i,j in edges:
        d[i].add(j)
        d[j].add(i)
    return d

def components(edges,V):
    d = adj(edges)
    while V:
        S = {min(V)}
        while True:
            T = S | (set().union(*(d.get(i,set()) for i in S)) & V)
            if S==T:break
            S=T
        yield S
        V=V-S

# Every positive answer below uses only edge deletions, vertex deletions
# and degree-two suppressions. Parallel edges can be discarded.
def reduce_graph(edges):
    edges=set(norm(edges))
    while True:
        d=adj(edges)
        v=next((x for x in d if len(d[x])<3),None)
        if v is None:return tuple(sorted(edges))
        edges={e for e in edges if v not in e}
        if len(d[v])==2:edges.add(tuple(sorted(d[v])))

@lru_cache(None)
def contains_petersen(G):
    if len(G)<15:return False
    if len(G)==15:
        d=adj(G)
        if len(d)!=10 or any(len(s)!=3 for s in d.values()):return False
        # Explicit isomorphism to P by matching all ten labels.
        p=adj(P)
        def extend(seq):
            i=len(seq)
            if i==10:return True
            return any(extend(seq+[v]) for v in d if v not in seq and
                       all((seq[j] in d[v])==(j in p[i]) for j in range(i)))
        # Fast rejection of triangles and four-cycles.
        return all(len(d[i]&d[j])==(0 if j in d[i] else 1)
                   for i,j in combinations(d,2)) and extend([])
    return any(contains_petersen(reduce_graph(set(G)-{e})) for e in G)

def pminor(edges):
    return contains_petersen(reduce_graph(edges))

def colorable(F,ports=(),colors=()):
    # Colors are bit masks. At each cubic vertex all three must differ.
    used=[0]*24
    for v,c in zip(ports,colors):
        if used[v]&c:return False
        used[v]|=c
    def rec(T):
        if not T:return True
        i,j=max(T,key=lambda e:(used[e[0]]|used[e[1]]).bit_count())
        for k in (1,2,4):
            if (used[i]|used[j])&k:continue
            used[i]|=k;used[j]|=k
            if rec(T-{(i,j)}):return True
            used[i]^=k;used[j]^=k
        return False
    return rec(set(F))

def route(F,p,I):
    # Find a simple path for the pair leaving the other three terminals connected.
    V=set(adj(F))
    B={p[i] for i in range(5) if i not in I}
    s,t=(p[i] for i in I)
    if {s,t}&B:return False
    def visit(T,v):
        if v==t:return any(B<=S for S in components(F,V-T))
        return any(visit(T|{u},u) for u in adj(F)[v]-T-B)
    return visit({s},s)

def good(F,p,I):
    # Two equal colors and a rainbow triple, up to a color permutation.
    rest=[i for i in range(5) if i not in I]
    for k in rest:
        z=[1]*5
        a,b=[i for i in rest if i!=k]
        z[a],z[b]=2,4
        if not colorable(F,p,z):return False
    return route(F,p,I)

def check_graph(G):
    d=adj(G); V=set(d); n=len(V)
    assert V==set(range(n)) and len(G)==len(set(G))==3*n//2
    assert all(len(s)==3 for s in d.values())
    assert not colorable(G) and pminor(G)
    for i,j in combinations(V,2):
        assert len(d[i]&d[j])<=(0 if j in d[i] else 1)
    # Test edge cuts of order <=3 by enumerating the smaller shore.
    for k in range(2,n//2+1):
        for S in combinations(range(n),k):
            U=set(S)
            assert sum(len(d[v]-U) for v in S)>=4
    pentagons=sum(sum(len(d[v]&set(S)) for v in S)==10
                  for S in combinations(V,5))
    count=Counter()
    for v in range(n):
        for e in G:
            if v in e:continue
            F=[t for t in G if v not in t and t!=e]
            p=sorted(d[v])+list(e)
            pairs=[I for I in combinations(range(3),2) if good(F,p,I)]
            count[len(pairs)]+=1
            if len(pairs)>=2:continue
            if len(pairs)==1:
                # w is the isolated cubic vertex. Contract the rest to v.
                R=F+[(v,20)]+[(20 if i in pairs[0] else v,j) for i,j in enumerate(p)]
            else:
                R=F+[(v,j) for j in p]
            # First lower the degree of v to three by deleting incidences.
            incident=[i for i,t in enumerate(R) if v in t]
            assert any(pminor([t for i,t in enumerate(R) if i not in X])
                       for X in combinations(incident,len(incident)-3)),(v,e,pairs)
    print(n,'vertices,',pentagons,'pentagons, counts for 0..3 pairs:',[count[i] for i in range(4)])

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    for graph in (P,dot((2,3)),dot((3,8))):
        check_graph(graph)
        contains_petersen.cache_clear()
