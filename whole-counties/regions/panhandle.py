from supports import *
if "--mip" in sys.argv:sys.argv.remove("--mip")
else:from integer_test import check
import subprocess
if not __debug__:raise RuntimeError("Enable assertions")
choices=json.load(open(root/'sets/1.json'))
if '--cert' in sys.argv:
    sys.argv.remove('--cert')
    kept=json.load(open(root.parent/'cert/candidates.json'))['FL_CD']
    indices=[j for j,b in enumerate(choices) if b in kept]
    assert len(indices)==len(kept)==28 and sorted(choices[j] for j in indices)==kept
else:
    bounds=json.load(open(root/'bounds.json'))
    indices=[j for j,b in enumerate(bounds) if b<=22]
    assert len(indices)==10
west=min(nx.connected_components(hh.subgraph(set(hh)-{31})),key=len)
assert len(west)==15 and len(list(nx.connected_components(hh.subgraph(set(hh)-{31}))))==2
def population(C):return sum(W[i] for i in C)
assert population(west)==1482437 and U<population(west)<2*L
assert all(population(C)<L for C in nx.connected_components(hh.subgraph(west-{65})))
assert all(set(choices[j])&(west|{31})=={65} for j in indices)
anchors=set().union(*(choices[j] for j in indices))-{65}
def extend(C):
    if population(C)>2*U:return
    if population(C)>=2*L:yield frozenset(C)
    for i in set.union(*(set(hh[t]) for t in C))-C:
        assert i not in anchors
        yield from extend(C|{i})
groups=sorted(set(extend(west|{31})),key=lambda v:sorted(v))
assert len(groups)==8
def mask(C):return sum(1<<i for i in C)
def task(j,G,r):
    A=sorted(set(hh)-G)
    B=set(choices[j])
    data=f'{L} {U} {len(A)} 26 {r}\n'
    for i in A:
        e=mask(a for a,k in enumerate(A) if k in hh[i] and (k in B or i in B or W[i]+W[k]<=U))
        data+=f'{W[i]} {max(1,(W[i]-1)//U) if i in B else 0} {e}\n'
    out=subprocess.run(['./wide',str(r-5)],input=data,text=True,capture_output=True,check=True)
    lines=out.stdout.splitlines()
    assert int(out.stderr.split()[-1])==len(lines)
    for line in lines:
        a=list(map(int,line.split()))
        for t in range(0,len(a),2):
            a[t]=mask(i for u,i in enumerate(A) if a[t]>>u&1)
        full=' '.join(map(str,[mask(G),2,*a]))
        assert not check(j,full,22),(j,full)
    print(j,sorted(G-west-{31}),r,len(lines),0,flush=True)
if __name__=='__main__':
    for j in indices:
        if len(sys.argv)>1 and j not in map(int,sys.argv[1:]):continue
        for G in groups:
            upper=9+population(set(hh)-G-set(choices[j]))//L
            for r in range(5,upper+1):task(j,G,r)
