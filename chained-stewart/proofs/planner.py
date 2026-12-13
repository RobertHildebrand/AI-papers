"""Construct the analytic section and independently evaluate full global equilibrium.
Requires NumPy. Arguments to plan are meters and Cayley coordinates."""
import numpy as np
from itertools import product
r,off,L=.1553292,.016637,.580434
d=2*r*np.sin(np.pi/12)
first=2*off+np.sqrt(L**2-d**2)
T0=9.81*61.945/(6*np.sqrt(1-(d/L)**2))
def ring(angles,z):
    a=np.deg2rad(angles)
    return np.c_[r*np.cos(a),r*np.sin(a),np.full(6,z)]
def rotation(q):
    x,y,z=q
    K=np.array([[0,-z,y],[z,0,-x],[-y,x,0.]])
    return np.eye(3)+2*(K+K@K)/(1+np.dot(q,q))
B=[];T=[]
for i in range(4):
    B.append(ring(np.array([-15,15,105,135,225,255])+30*(i%2),off))
    T.append(ring(np.array([-45,45,75,165,195,285])+30*(i%2),-off))
def plan(x,z,q):
    """x = horizontal terminal vector, z = last nominal anchor gap, q = Cayley vector."""
    x=np.asarray(x,dtype=float)
    if np.linalg.norm(x)>.07000000000001 or not .46<=z<=.53 or np.linalg.norm(q)>.01000000000001:
        raise ValueError('Outside the certified domain')
    R=rotation(q)
    Z=first+2*(.5+2*off)
    p=np.array([[0,0,0],[0,0,first],[* (-.16*x),first+.5+2*off],[* (-.64*x),Z],[*x,Z+z+2*off]])
    Rlist=[np.eye(3)]*4+[R]
    def anchors(i):
        return p[i]+B[i]@Rlist[i].T,p[i+1]+T[i]@Rlist[i+1].T
    for it in range(12):
        directions=np.zeros(2)
        for i in (1,2,3):
            a,b=anchors(i)
            legs=b-a
            directions+=(legs/np.maximum(.38044,np.linalg.norm(legs,axis=1))[:,None]).sum(axis=0)[:2]
        new=-p[2,:2]-(13.135*x-.9*off*R[:2,2]+.0103*directions)/16.57
        step=np.linalg.norm(p[3,:2]-new)
        p[3,:2]=new
        if step<1e-14:break
    h=12.235*p[4]
    g=np.array([0,0,-9.81])
    peak=[]
    for i in reversed(range(4)):
        a,b=anchors(i)
        leg=b-a
        length=np.linalg.norm(leg,axis=1)
        u=leg/length[:,None]
        ref=T[i]-B[i]+[0,0,.5069351]
        ref/=np.linalg.norm(ref,axis=1)[:,None]
        assert min(length)>.38044 and max(length)<L+1e-12
        for rot in Rlist[i:i+2]:
            assert np.min(np.sum((ref@rot.T)*u,axis=1))>np.cos(np.deg2rad(55))
        assert min((leg@Rlist[i])[:,2])>0
        W=np.r_[np.cross(h,g),(12.235+16.57*(3-i))*g]
        A=np.c_[np.cross(a,u),u].T
        peak.append(abs(np.linalg.solve(A,W)).max())
        h+=14.47*p[i]+(.2*a+.15*b+.0103*u).sum(axis=0)
    assert abs(peak[-1]-T0)<1e-8 and max(peak[:-1])<98
    return p,R,peak[::-1],it+1
if __name__=='__main__':
    samples=[]
    for a,z,q in product(np.arange(32)*np.pi/16,[.46,.495,.53],np.r_[np.eye(3),-np.eye(3),np.zeros((1,3))]):
        _,_,forces,k=plan(.07*np.array([np.cos(a),np.sin(a)]),z,.01*q)
        samples.append(forces+[k])
    print('Boundary checks',len(samples),'maxima by stage and max iterations',np.max(samples,axis=0))
    print('Example plate centers in meters',plan([.07,0],.495,[0,0,0])[0])
