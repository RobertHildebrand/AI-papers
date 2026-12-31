"""Local capacity conflicts and exact integer partitions for small residual regions."""
from rows import *
from functools import lru_cache
from itertools import combinations
def evaluate(name,B):
    G,w,k,L,U,b,E=instance(name);D=set(B);V=set(range(len(G)))
    m={i:max(2,(w[i]+U-1)//U) for i in D}
    if sum(m.values())>=E+b or k-len(w)>=E:return True
    # When testing E-1 splits, allocate each additional contact in turn.
    if E-1+b-sum(m.values())>2:return False
    @lru_cache(None)
    def test(extra):
        d=m.copy()
        for i in extra:d[i]+=1
        # Charge each divided vertex the least mass it must contribute.
        r=[max(0,x-(d.get(i,1)-1)*U) for i,x in enumerate(w)]
        P=dict(enumerate(w));H={i:{j for j in G[i] if r[i]+r[j]<=U} for i in V}
        # A whole vertex below L with just one possible whole exit must
        # accompany that neighbor, even if a different path later reconnects.
        while True:
            i=next((i for i in H if i not in D and P[i]<L and len(H[i])<=1 and not H[i]&D),None)
            if i is None:break
            if not H[i]:return True
            j,=H.pop(i);P[j]+=P.pop(i);H[j].remove(i)
            for a in list(H[j]):
                if (r[a] if a in D else P[a])+P[j]>U:H[j].remove(a);H[a].remove(j)
        # Each connected component is isolated at these contact limits.
        unseen=set(H);lo=hi=0
        while unseen:
            R=[unseen.pop()]
            for i in R:
                t=unseen&H[i];R.extend(t);unseen-=t
            p=sum(P[i] for i in R);a=(p+U-1)//U;c=p//L
            a=max([a]+[d[i] for i in R if i in D])
            if a>c:return True
            lo+=a;hi+=c
        if not lo<=k<=hi:return True
        # A whole vertex which can only reach one anchor, and cannot meet
        # L without an anchor, must contribute to that anchor's districts.
        load={i:w[i] for i in D}
        for i in set(H)-D:
            if P[i]>=L:continue
            dist={i:P[i]};todo=[i];reach=set()
            for j in todo:
                for t in H[j]:
                    v=dist[j]+(r[t] if t in D else P[t])
                    if v<=U and v<dist.get(t,U+1):
                        if t in D:reach.add(t)
                        else:dist[t]=v;todo.append(t)
            if sum(P[t] for t in dist)<L:
                if not reach:return True
                if len(reach)==1:load[next(iter(reach))]+=P[i]
        if any(load[i]>d[i]*U for i in D):return True
        return False
    # Include every total through the cutoff.
    return all(test(t) for q in range(E+b-sum(m.values())) for t in itertools.combinations_with_replacement(sorted(D),q))
