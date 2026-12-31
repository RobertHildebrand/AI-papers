"""Exact cover by incidence components. Run in regions with Python and NetworkX."""
import csv, json, sys, subprocess
from collections import defaultdict
from itertools import combinations
from pathlib import Path
import networkx as nx
from cover import cover

if not __debug__: raise RuntimeError('Enable assertions')
root = Path('../four')
F,W,edges = json.load(open(root/'reference.json'))['KS']
K,L,U = 125,22328,24678
H = nx.Graph()
H.add_nodes_from(range(len(W)))
H.add_edges_from(edges)
choices = json.load(open(root/'sets/2.json'))
assert len(choices)==4

def mask(C):
    return sum(1 << i for i in C)

def connected(G,initial,eligible,weights,limit):
    """All connected extensions. With a disconnected seed, filter outputs at the caller."""
    def rec(C,front,excluded,total):
        if total>limit:return
        yield C,total
        excluded=excluded.copy()
        for i in sorted(front,reverse=True):
            new=C|{i}
            neighbors=(front|set(G[i]))&eligible
            yield from rec(new,neighbors-new-excluded,excluded,total+weights[i])
            excluded.add(i)
    front=set().union(*(G[i] for i in initial))&eligible
    yield from rec(initial,front-initial,set(),sum(weights[i] for i in initial))

def generate(B,d,e):
    # A member of a support pays at least this much population in the district.
    cost=[max(0,p-(d.get(i,1)-1)*U) for i,p in enumerate(W)]
    whole=set(H)-B
    pure=set()
    adj=nx.Graph()
    adj.add_nodes_from(B)
    options=defaultdict(list)
    forced={i:set(H) for i in whole}
    for i in H:
        for C,p in connected(H,{i},set(range(i,len(W))),cost,U):
            if not C&B and p<L:continue
            for j in C-B:forced[j].intersection_update(C)
            if C&B:
                adj.add_edges_from(combinations(C&B,2))
                code=mask(C)
                for j in C-B:options[j].append(code)
            else:pure.add((mask(C),p-L))
    assert all(i in forced[i] and forced[i]!=set(H) for i in whole)
    forced[49].add(e)
    # Inclusion-minimal witnesses suffice for a containment test.
    for i,values in options.items():
        small=[]
        for v in sorted(values,key=int.bit_count):
            if not any(t&v==t for t in small):small.append(v)
        options[i]=small
    # A whole county forced to several anchors is charged only once.
    owner={i:min(J&B) for i,J in forced.items() if J&B}
    weight={i:W[i]-(d[i]-1)*U for i in B}
    for i,j in owner.items():weight[j]+=W[i]
    # Enumerate connected anchor subsets. Negative weights can be deferred.
    positive={i:max(0,w) for i,w in weight.items()}
    cap=U-sum(min(0,w) for w in weight.values())
    rows=pure
    for i in B:
        for A,_ in connected(adj,{i},{j for j in B if j>=i},positive,cap):
            if sum(weight[j] for j in A)>U:continue
            high=1+sum(d[j]-1 for j in A)
            low=max(d[j] for j in A)
            required=A|{j for j,a in owner.items() if a in A}
            for C,p in connected(H,required,whole-owner.keys(),W,high*U):
                q0=max(low,(p+U-1)//U)
                q1=min(high,p//L)
                if q0>q1 or any(not forced[j]<=C for j in C-B):continue
                v=mask(C)
                if any(not any(t&v==t for t in options[j]) for j in C-B):continue
                if not nx.is_connected(H.subgraph(C)):continue
                for q in range(q0,q1+1):rows.add((v,p-q*L))
    return sorted(rows)

def counts(B,e,f):
    m={i:max(2,(W[i]+U-1)//U) for i in B}
    assert sum(m.values())-len(B)==88 and {i for i in H if W[i]>U}<=B
    assert not B&{2,6,10,21,42,43,49,65,66}
    assert set(H[10])=={18,49} and set(H[49])=={10,18,62,66}
    assert W[10]+W[49]>U and W[49]+W[66]>U
    assert W[18]+W[10]>m[18]*U and W[18]+W[10]+W[49]>(m[18]+1)*U
    assert W[49]+W[62]>m[62]*U
    assert set(H[51])=={2,22,43,45,104} and set(H[21])=={2,6}
    assert W[21]+W[6]<L and all(W[21]+W[6]+W[i]>U for i in set(H[6])-{21})
    assert W[51]<m[51]*L and W[51]+min(W[43],W[2]+W[21])>m[51]*U
    assert all(W[51]+W[i]>(m[51]+m[i]-1)*U for i in (22,45,104))
    for j in [18,e,f]:m[j]+=1
    return m

def check(rows):
    answer,states=cover(rows,W,L,K)
    if '--both' in sys.argv:
        assert len(W)==105 and 0<=sum(W)-K*L<2**23
        data=f"{K} {sum(W)-K*L}\n"+''.join(f"{v} {w}\n" for v,w in rows)
        run=subprocess.run(['./cover'],input=data,text=True,capture_output=True,check=True)
        assert 'states' in run.stderr and bool(run.stdout.strip())==answer
    return answer,states

def control():
    hits=defaultdict(set)
    for x in csv.DictReader(open('../atlas/intersections.csv')):
        if x['case']=='KS_SH':hits[F.index(x['county_fips'])].add(x['district'])
    d={i:len(t) for i,t in hits.items() if len(t)>1}
    assert sum(d.values())-len(d)==92 and hits[49]<=hits[18]
    rows=generate(set(d),d,18)
    G=nx.Graph()
    for i,J in hits.items():G.add_edges_from((i,j) for j in J)
    for V in nx.connected_components(G):
        C=V&set(H)
        assert (mask(C),sum(W[i] for i in C)-L*len(V-C)) in rows
    assert check(rows)[0]
    print('Control passed at 92',flush=True)

if __name__=='__main__':
    only=[int(x) for x in sys.argv[1:] if x!="--both"]
    for index,b in enumerate(choices):
        if only and index not in only:continue
        for e in (18,62):
            for f in (22,45,51,104):
                B=set(b)
                rows=generate(B,counts(B,e,f),e)
                feasible,states=check(rows)
                print(index,e,f,len(rows),states,feasible,flush=True)
                assert not feasible
    if not only:control()
