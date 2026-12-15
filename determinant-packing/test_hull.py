from hull import hull
from random import Random
from itertools import product

def planar(S):
    def chain(seq):
        out=[]
        for p in seq:
            while len(out)>=2:
                a,b=out[-2:]
                if (b[0]-a[0])*(p[1]-a[1])>(b[1]-a[1])*(p[0]-a[0]):
                    break
                out.pop()
            out.append(p)
        return out
    return sorted(set(chain(sorted(S))+chain(sorted(S,reverse=True))))

rng=Random(731)
for _ in range(100):
    A=[[1,0],[-1,0],[0,1],[0,-1]]
    b=[4]*4
    for j in range(rng.randrange(1,6)):
        A.append([rng.randrange(-4,5),rng.randrange(-4,5)])
        b.append(rng.randrange(-8,12))
    S={(x,y) for x,y in product(range(-4,5),repeat=2)
       if all(a*x+c*y<=t for (a,c),t in zip(A,b))}
    X=sorted((x,y) for x,y in S if not any((2*x-u,2*y-v) in S
             for u,v in S if (u,v)!=(x,y)))
    for mode in ('scan','project'):
        result=hull(A,b,mode)
        assert result['vertices']==planar(S) and result['irreducibles']==X
assert hull([[1,1],[-2,1],[1,-2]],[1]*3)['vertices']==[(-1,-1),(0,1),(1,0)]
assert hull([[-1,0],[0,-1],[-1,-1]],[0,0,-3])['vertices']==[(0,3),(3,0)]
assert hull([[1],[-1]],['1/2','-1/2'])['empty']
assert hull([[1],[-1]],['5/2','-1/3'])['vertices']==[(1,),(2,)]
strip=hull([[6,4],[-6,-4]],[7,-1])
assert sorted(6*x+4*y for x,y in strip['generators'])==[2,6]
assert hull([[0,0]],[0])['generators']==[(0,0)]
assert hull([[0,0]],[-1])['empty']
A=[[1,0,0],[0,1,0],[0,0,1],[-1,0,0],[0,-1,0],[0,0,-1]]
R=10**12
assert hull(A,[R]*3+[0]*3)['vertices']==list(product((0,R),repeat=3))
print('100 randomized planar instances in both modes and 8 targeted cases passed')
