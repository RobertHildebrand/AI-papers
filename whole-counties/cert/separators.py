from itertools import combinations
def conflict(G,w,k,L,U,S):
    # Relax districts off S to the connected components. Distinct groups
    # represent distinct districts. Check connectivity through outside components.
    left=set(range(len(G)))-S
    parts=[]
    while left:
        A=[left.pop()]
        for i in A:
            v=G[i]&left;left-=v;A.extend(v)
        parts.append(set(A))
    mass=[sum(w[i] for i in A) for A in parts]
    near={i:{j for j,a in enumerate(parts) if G[i]&a} for i in S}
    ids=sorted(S,key=lambda i:-w[i])
    def ok(t,groups):
        if t<len(ids):
            i=ids[t]
            if len(groups)<k and ok(t+1,groups+[(w[i],near[i],{i})]):return True
            for a,(p,N,B) in enumerate(groups):
                if p+w[i]<=U and ok(t+1,groups[:a]+[(p+w[i],N|near[i],B|{i})]+groups[a+1:]):return True
            return False
        if any(p<L and not N for p,N,B in groups):return False
        for p,N,B in groups:
            seen=[min(B)]
            for i in seen:
                seen.extend(j for j in B-set(seen) if j in G[i] or near[j]&near[i])
            if len(seen)!=len(B):return False
        lo=hi=len(groups)
        for j,s in enumerate(mass):
            mn=max(0,(s-sum(U-p for p,N,B in groups if j in N)+U-1)//U)
            mx=(s-sum(max(0,L-p) for p,N,B in groups if N=={j}))//L
            if mn>mx:return False
            lo+=mn;hi+=mx
        return lo<=k<=hi
    return not ok(0,[])

def unique_exit(G,w,L,U,D):
    charges={}
    for i,p in enumerate(w):
        if i in D or p>=L or G[i].intersection(D):continue
        options=[j for j in G[i] if p+w[j]<=U]
        if not options:return False
        if len(options)==1:
            j=options[0]
            charges[j]=charges.get(j,w[j])+p
            if charges[j]>U:return False
    return True
