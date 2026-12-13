"""A continuous four-platform path. Arithmetic inherited from extended.py."""
from vertical import *
from extended import odd
X=list(map(I,['0','0','-.012','-.052','.080']))
def path(t,baseline=False):
    # With a centered 5 kg payload. H contains all parts except horizontal translations
    # of the plate and attachment centers, which have a common scalar factor t.
    H=zero
    G=I('12.235')*X[-1]
    peaks=[]
    for i in reversed(range(4)):
        cols=[]
        segment=height if i==0 else I('.5069351')
        delta=zero
        for b,a in zip(B,T):
            if i%2:b,a=odd(b),odd(a)
            tdiff=[(X[i+1]-X[i])*t,I(0),segment]
            leg=add(sub(a,b),tdiff)
            length=norm(leg)
            assert length.a>I('.38044').b and length.b<D.a and leg[2].a>0
            v=scale(I(1)/length,leg)
            rest=add(sub(a,b),scale(I('.5069351'),e))
            assert (dot(rest,v)-I('.574')*norm(rest)).a>0
            cols.append(cross(b,v)+v)
            delta=add(delta,add(add(scale(I('.2'),b),scale(I('.15'),a)),scale(I('.0103'),v)))
        mass=I('12.235')+I('16.57')*(3-i)
        h=add(H,[(G-mass*X[i])*t,I(0),I(0)])
        f=solve(cols,cross(h,g)+scale(mass,g))
        if baseline and i==0:assert any(z.a>I("122.48280").b or z.b< -I("122.48280").b for z in f)
        peaks.append(max(a.mag() for a in f))
        H=add(H,delta)
        G=G+I('15.67')*X[i]+I('.9')*X[i+1]
    return peaks[::-1]
def sweep(N):
    vals=[path(I(-S+2*S*j//N,-S+2*S*(j+1)//N)) for j in range(N)]
    assert all(max(v)*100000 < 10227100*S for v in zip(*vals))
    print('Continuous peak bounds',N,[(max(v)*100000+S-1)//S/1e5 for v in zip(*vals)])
sweep(2048)
X=list(map(I,['0','0','0','0','.08']))
assert path(I(1),True)[0]<I('122.48281').a
print('Top-only endpoint 122.48280 to 122.48281 N')
