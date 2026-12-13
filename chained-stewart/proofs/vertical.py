"""Printed coordinates. Global wrenches throughout. Lengths in meters."""
from extended import I,vec,sub,add,dot,norm,scale,solve,B,T,cross,odd,S
e=vec('0 0 1')
zero=vec('0 0 0')
g=vec('0 0 -9.81')
D=I('.580434')
h=I('.033274')
r=I('.1553292')
eps=I('.0000012')
# Check the stated perturbation radii from the exact symmetric coordinates.
c=(I(6).sqrt()+I(2).sqrt())/4
s=(I(6).sqrt()-I(2).sqrt())/4
u=I(2).sqrt()/2
for coord,ideal in [(B,[(c,-s),(c,s),(-s,c),(-u,u),(-u,-u),(-s,-c)]),(T,[(u,-u),(u,u),(s,c),(-c,s),(-c,-s),(s,-c)])]:
    for v,w in zip(coord,ideal):
        assert norm(sub(v[:2],scale(r,w))).b<I('.0000006').a
d=r*(2-I(3).sqrt()).sqrt()
rho=d/(D+eps)-eps/I('.38044')
alpha=(1-rho*rho).sqrt()
zz=min(((D*D-dot(sub(t[:2],b[:2]),sub(t[:2],b[:2]))).sqrt()).a for b,t in zip(B,T))
height=I(str(zz*10**10//S-1))/10**10+h
print('Bottom spacing',height.a/S)
def check(n,m):
    forces=[]
    H=zero
    for i in reversed(range(n)):
        cols=[]
        segment=height if i==0 else I('.5069351')
        delta=zero
        for b,t in zip(B,T):
            if i%2: b,t=odd(b),odd(t)
            rest=add(sub(t,b),scale(I('.5069351'),e))
            t=add(t,scale(segment,e))
            leg=sub(t,b)
            length=norm(leg)
            assert length.a>I('.38044').b and length.b<D.a and leg[2].a>0
            v=scale(I(1)/length,leg)
            assert (dot(rest,v)-I('.574')*norm(rest)).a>0
            cols.append(cross(b,v)+v)
            delta=add(delta,add(add(scale(I('.2'),b),scale(I('.15'),t)),scale(I('.0103'),v)))
        mass=m+I('7.235')+I('16.57')*(n-i-1)
        f=solve(cols,cross(H,g)+scale(mass,g))
        forces.append(max(t.mag() for t in f))
        H=add(H,delta)
    assert forces[-1]==max(forces)
    lower=(mass*I('9.81')/(6*alpha)).a
    assert lower<max(forces)
    print(n,m,'lower, upper',lower*100000//S/1e5,(max(forces)*100000+S-1)//S/1e5)
for n in (3,4,8,16,32,33):
    check(n,5)
