from choices import *
C=json.load(open('candidates.json'))
def supports(G,w,D,L,U,t,limit=50000):
    # Unique least vertex. Each frontier vertex is included or forbidden.
    seen=0
    def extend(S,p,r,F,ban):
        nonlocal seen
        seen+=1
        if seen>limit:raise OverflowError
        if r or p>=L:yield (tuple(sorted(S)),p,r)
        while F:
            j=F.pop()
            z=p+(0 if j in D else w[j])
            ban.add(j)
            if z<=U and r+(j in D)<=t:
                yield from extend(S|{j},z,r+(j in D),(F|G[j])-ban,ban.copy())
    for i in range(len(w)):
        yield from extend({i},0 if i in D else w[i],int(i in D),{j for j in G[i] if j>i},set(range(i+1)))

def base(D,w,U):return sum(max(1,(w[i]-1)//U) for i in D)
