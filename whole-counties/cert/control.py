"""At the attained budget, exhibit integer values for every component constraint."""
from clusters import *
from replay import focus
def control(name,rows):
    G,w,k,L,U,b,E=instance(name)
    ids=ref[name[:2]][0]
    touch=[set() for i in w]
    districts=defaultdict(set)
    pops=[0]*len(w)
    for r in rows:
        i=ids.index(r['county_fips'])
        j=int(r['district'])
        assert int(r['blocks'])>0 and j not in touch[i]
        touch[i].add(j);districts[j].add(i);pops[i]+=int(r['population'])
    assert pops==w and len(districts)==k
    D={i for i,a in enumerate(touch) if len(a)>1}
    assert len(D)==b and sum(len(a)-1 for a in touch)==E and sorted(D) in C[name]
    M=cluster(name,D,control=True)
    values=[0]*len(M.bounds)
    remaining=set(range(len(w)))
    components=0
    while remaining:
        S=[remaining.pop()]
        for j in S:
            for t in touch[j]:
                nxt=remaining&districts[t]
                S.extend(nxt);remaining-=nxt
        i=min(S,key=lambda a:(a not in D,-w[a],a))
        x,flow,q,z=M.indices[i]
        components+=1
        for j in S:values[x[j]]=1
        values[q]=len(set.union(*(touch[j] for j in S)))
        if z is not None:values[z]=max(0,values[q]-1-base(D.intersection(S),w,U))
        # Every nonroot sends its subtree size to its parent.
        queue=[i];parent={i:None};size={j:1 for j in S}
        for a in queue:
            for j in G[a]&size.keys():
                if j not in parent and (j,a) in flow:
                    parent[j]=a;queue.append(j)
        assert set(queue)==set(S)
        for j in reversed(queue[1:]):
            a=parent[j];size[a]+=size[j];values[flow[j,a]]=size[j]
    assert all(a<=v<=b for v,(a,b) in zip(values,M.bounds,strict=True))
    for rhs,row in M.eq:assert sum(values[j]*a for j,a in row.items())<=rhs
    return components
if __name__=='__main__':
    allrows=defaultdict(list)
    for r in csv.DictReader(open('../atlas/intersections.csv')):allrows[r['case']].append(r)
    assert set(allrows)==set(C)
    writer=csv.writer(sys.stdout,lineterminator='\n')
    writer.writerow(['case','districts','splits','components','cycle_rank'])
    for name in sorted(C if '--all' in sys.argv else focus):
        h=control(name,allrows[name])
        _,_,k,_,_,_,E=instance(name)
        writer.writerow([name,k,E,h,E-k+h])
