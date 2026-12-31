"""Small component cover. A row may include more contacts than connectivity requires."""
from rows import *
from functools import lru_cache

def impossible(name,D,budget=1000000):
    G,w,k,L,U,b,E=instance(name);D=set(D)
    V=set(range(len(w)))
    B=[max(1,(x-1)//U) if i in D else 0 for i,x in enumerate(w)]
    extra=E-1-sum(B)
    if extra<0:return True
    calls=0
    # In any district each member supplies at least r. Overloaded pairs cannot share a district.
    r=[max(0,x-(B[i]+(extra if i in D else 0))*U) for i,x in enumerate(w)]
    H=[{j for j in ns if r[i]+r[j]<=U} for i,ns in enumerate(G)]
    weights=[w[i]-B[i]*U for i in V]
    cap=(extra+1)*U-sum(min(0,x) for x in weights)
    options=[[] for i in V]
    def generate(A,F,ban,p,charge,cost,low):
        nonlocal calls
        calls+=1
        if calls>budget:raise OverflowError
        if cost>cap:return
        qmin=max(low,(p+U-1)//U)
        qmax=min(p//L,1+charge+extra if charge else 1)
        if qmin<=qmax:
            code=sum(1<<i for i in A)
            for q in range(qmin,qmax+1):
                for i in A:options[i].append((code,q,max(0,q-1-charge)))
        while F:
            j=F.pop();ban.add(j)
            generate(A|{j},(F|H[j])-ban,ban.copy(),p+w[j],charge+B[j],cost+max(0,weights[j]),max(low,B[j]+1))
    for i in V:
        generate({i},{j for j in H[i] if j>i},set(range(i+1)),w[i],B[i],max(0,weights[i]),B[i]+1)
    order=sorted(V,key=lambda i:len(options[i]))
    @lru_cache(None)
    def find(rem,q,e):
        nonlocal calls
        if not rem:return q==0
        if q<=0:return False
        v=next(i for i in order if rem>>i&1)
        calls+=len(options[v])
        if calls>budget*4:raise OverflowError
        for a,h,c in options[v]:
            if c<=e and a&rem==a and find(rem^a,q-h,e-c):return True
        return False
    return not find((1<<len(w))-1,k,extra)
