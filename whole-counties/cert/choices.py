"""Exhaust the divided sets by finding a necessary additional contact or a pure district."""
import csv,json,itertools,sys
from pathlib import Path
from heapq import heappop,heappush
if not __debug__:raise RuntimeError("Enable assertions")
ref=json.loads(Path('../lex/reference.json').read_text())
cases={r['case']:r for r in csv.DictReader(open('../data/Results.csv'))}
def instance(name):
    r=cases[name]
    f,w,edges=ref[name[:2]]
    G=[set() for _ in w]
    for i,j in edges:G[i].add(j);G[j].add(i)
    assert min(w)>0 and len(w)==int(r['counties'])
    return G,w,*(int(r[k]) for k in ('k','L','U','divided','upper'))
def choices(name):
    G,w,k,L,U,b,E=instance(name)
    V=set(range(len(w)))
    mandatory={i for i in V if w[i]>U}
    assert len(mandatory)<=b
    def test(D):
        # Return None for undecided or a set of currently whole vertices.
        # Every feasible superset of D must divide at least one of those vertices.
        ticks=0
        def rec(R,q):
            nonlocal ticks
            unseen=set(R)
            lo=hi=0
            while unseen:
                comp=[unseen.pop()]
                for i in comp:
                    t=unseen&G[i];comp.extend(t);unseen-=t
                s=sum(w[i] for i in comp)
                a,h=(s+U-1)//U,s//L
                if a>h:return set()
                lo+=a;hi+=h
            if not lo<=q<=hi:return set()
            # Cost to reach a split vertex, charging its whole predecessors.
            heap=[(0,i) for i in sorted(D)]
            done=set()
            while heap:
                s,i=heappop(heap)
                if i in done:continue
                done.add(i)
                for j in G[i]&R-done:
                    if s+w[j]<=U:heappush(heap,(s+w[j],j))
            if R==done:return None
            a=min(R-done,key=lambda i:(sum(w[j]+w[i]<=U for j in G[i]&R),-w[i],i))
            # Reachable whole vertices plus the first possible split exits.
            conflict={a}
            heap=[(w[a],a)];seen=set()
            while heap:
                s,i=heappop(heap)
                if i in seen:continue
                seen.add(i)
                for j in G[i]&R-seen:
                    conflict.add(j)
                    if s+w[j]<=U:heappush(heap,(s+w[j],j))
            assert conflict.isdisjoint(D)
            def visit(A,s,front,ban):
                nonlocal ticks
                ticks+=1
                if ticks>(2000000 if name=="SC_CD" else 20000):return False
                if s>=L:
                    c=rec(R-A,q-1)
                    if c is None:return False
                    conflict.update(c)
                while front:
                    j=front.pop();ban.add(j)
                    if s+w[j]<=U and not visit(A|{j},s+w[j],(front|G[j])&R-ban,ban.copy()):return False
                return True
            return conflict if visit({a},w[a],G[a]&R,{a}) else None
        return rec(V,k)
    def branch(D,ban):
        cut=test(D)
        if cut is None:
            yield sorted(D)
            cut=V-D
        if len(D)<b:
            for i in sorted(cut-ban):
                yield from branch(D|{i},ban.copy())
                ban.add(i)
    return sorted(branch(mandatory,set()))
