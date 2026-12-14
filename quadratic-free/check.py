"""Integer gap units. No trigonometry or third-party dependencies."""
from itertools import product

def valid(a):
    return bool(a) and min(a)>0 and 2*max(a)<sum(a)

def walk(a, signs):
    path = [0]
    for x,s in zip(a,signs):
        path.append(path[-1]+x*s)
    return path[-1]==0 and 2*(max(path)-min(path))<sum(a)

def planar(a, facets=False):
    """Find a planar sign certificate, or None. Only integer angular data."""
    if not valid(a): return None
    if facets:
        signs = (1,-1)*(len(a)//2)
        return signs if len(a)%2==0 and walk(a,signs) else None
    # Guess an integer lower endpoint of a window containing the signed walk.
    width=(sum(a)-1)//2
    for low in range(-width,1):
        layer={0:()}
        for x in a:
            layer={z+s*x: path+(s,) for z,path in layer.items()
                   for s in (1,-1) if low<=z+s*x<=low+width}
        if 0 in layer: return layer[0]
    return None

def guard(weights):
    total=sum(weights)
    return (total+1,total+1,4*total+4,4*total+4)+tuple(weights)

def diagonal(a):
    """Return reduced quadrilateral and twice its chosen diagonal length."""
    if not valid(a) or len(a)<4: return None
    a=list(a)
    while len(a)>4:
        for _ in range(len(a)):
            if 2*(a[0]+a[1])<sum(a): break
            a.append(a.pop(0))
        a[:2]=[sum(a[:2])]
        assert valid(a)
    p,q,r,s=a
    lo=max(abs(p-q),abs(r-s))
    hi=min(p+q,r+s)
    assert lo<hi
    return a,lo+hi

if __name__=='__main__':
    count=0
    for k in range(3,8):
        for a in product(range(1,4),repeat=k):
            if not valid(a): continue
            paths=[s for s in product((-1,1),repeat=k) if walk(a,s)]
            assert bool(planar(a))==bool(paths)
            assert bool(planar(a,True))==any(all(s[i]!=s[i-1] for i in range(k)) for s in paths)
            assert bool(diagonal(a))==(k>=4)
            count+=1
    print(count,'admissible gap lists checked')
    count=0
    for k in range(1,6):
        for w in product(range(1,4),repeat=k):
            part=any(sum(x*s for x,s in zip(w,sign))==0 for sign in product((-1,1),repeat=k))
            assert bool(planar(guard(w)))==part
            count+=1
    print(count,'guard reductions checked')
