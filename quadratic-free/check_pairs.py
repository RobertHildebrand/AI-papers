from itertools import product
def pairs(ids):
    if not ids:
        yield ()
        return
    a,*rest=ids
    for b in rest:
        for t in pairs([i for i in rest if i!=b]):
            yield ((a,b),)+t
def det(v,w,u):
    x,y,z=v
    a,b,c=w
    p,q,r=u
    return x*(b*r-c*q)-y*(a*r-p*c)+z*(a*q-b*p)
def test(t):
    cols=[(1,0,0),(0,1,0),(0,0,1),(-1,t,0),(0,-1,t),(-t,0,-1)]
    winners=[]
    count=0
    for ps in pairs(list(range(6))):
        arr=[det(*(cols[p[s]] for p,s in zip(ps,ss)))*(-1)**sum(ss) for ss in product((0,1),repeat=3)]
        count+=1
        if min(arr)>0 or max(arr)<0: winners.append((ps,arr))
    assert count==15
    assert winners==[(((0,3),(1,4),(2,5)),[1]*7+[1+t**3])]
    print(count,"pairings, unique consistent orientation",winners)
test(2)
