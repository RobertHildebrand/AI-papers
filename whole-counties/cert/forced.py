"""Fixed counts. Enumerate forced pure districts with capacity pruning."""
from rows import *
def test(G,w,k,L,U,D,d,limit=150000,free=frozenset()):
    V=set(range(len(w)))
    cost=[0 if i in free else max(0,x-(d.get(i,1)-1)*U) for i,x in enumerate(w)]
    H=[{j for j in adj if cost[j]+cost[i]<=U} for i,adj in enumerate(G)]
    calls=0
    @lru_cache(None)
    def rec(R,q):
        nonlocal calls
        active=D&R
        if q<max((d[i] for i in active),default=0):return True
        # Every component needs a feasible count, including all contacts of a member.
        left=set(R);lo=hi=0
        while left:
            C=[left.pop()]
            for i in C:
                v=left&H[i];C.extend(v);left-=v
            p=sum(w[i] for i in C)
            l=max((p+U-1)//U,max(d.get(i,1) for i in C))
            u=p//L if free else min(p//L,len(C)+sum(d.get(i,1)-1 for i in C))
            if l>u:return True
            lo+=l;hi+=u
        if lo>q or hi<q:return True
        def reach(i):
            t=[i];dist={i:cost[i]};anchors=set()
            for a in t:
                for b in H[a]&R:
                    s=dist[a]+cost[b]
                    if s<=U and s<dist.get(b,U+1):
                        if b in D:anchors.add(b)
                        else:dist[b]=s;t.append(b)
            return anchors,set(dist)
        lone=[]
        for i in active:
            a,C=reach(i)
            if not a and i not in free:lone.append((len(C),i))
            if not a and sum(w[j] for j in C)<L*d[i]:return True
        fixed={a:w[a] for a in D}
        forced=[]
        for i in R-D:
            a,C=reach(i)
            if sum(w[j] for j in C)<L:
                if not a:return True
                if len(a)==1:fixed[next(iter(a))]+=w[i]
            if not a:forced.append(i)
        if any(fixed[i]>d[i]*U for i in D-free):return True
        if not forced:
            if not lone:return False
            _,i=min(lone)
            # No other anchor is reachable in a common district. The union
            # of all d[i] districts meeting i is one connected county set.
            def cluster(A,F,ban,p):
                nonlocal calls
                calls+=1
                if calls>limit:raise OverflowError
                if p>=L*d[i] and not rec(R-A,q-d[i]):return False
                while F:
                    j=F.pop();ban.add(j)
                    if p+w[j]<=U*d[i] and not cluster(A|{j},(F|H[j])&(R-D-ban),ban.copy(),p+w[j]):return False
                return True
            return cluster({i},H[i]&(R-D),{i},w[i])
        i=min(forced,key=lambda j:(len(H[j]&R),-w[j],j))
        def grow(A,F,ban,p):
            nonlocal calls
            calls+=1
            if calls>limit:raise OverflowError
            if p>=L and not rec(R-A,q-1):return False
            while F:
                j=F.pop();ban.add(j)
                if p+w[j]<=U and not grow(A|{j},(F|H[j])&(R-D-ban),ban.copy(),p+w[j]):return False
            return True
        return grow({i},H[i]&(R-D),{i},w[i])
    return rec(frozenset(V),k)
from functools import lru_cache
def prove(name,B):
    G,w,k,L,U,b,E=instance(name)
    D=set(B)
    m={i:max(2,(w[i]+U-1)//U) for i in D}
    if E-1+b-sum(m.values())>2:return False
    for q in range(E+b-sum(m.values())):
        for extra in itertools.combinations_with_replacement(sorted(D),q):
            d=m.copy()
            for i in extra:d[i]+=1
            if not test(G,w,k,L,U,D,d):return False
    return True
