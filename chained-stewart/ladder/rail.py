import numpy as np
from scipy.spatial.transform import Rotation
from planner import B,T,off
B,T=[np.array(q)[np.arange(6)%2] for q in (B,T)]
U=T-B+[0,0,.5069351]
U/=np.linalg.norm(U,axis=2,keepdims=True)
D=np.diag([-1.,1.,-1.])
rad=.177
scale_mass=1.
def geo(p,R):
 count=p.shape[1]-1
 b=B[np.arange(count)%2]@R[:,:-1].swapaxes(-1,-2)+p[:,:-1,None];t=T[np.arange(count)%2]@R[:,1:].swapaxes(-1,-2)+p[:,1:,None]
 d=np.linalg.norm(t-b,axis=-1);u=(t-b)/d[...,None]
 A=np.concatenate((np.cross(b,u),u),axis=-1).swapaxes(-1,-2)
 m=scale_mass*np.array([7.235]+[14.47]*(count-1)+[7.235]);m[-1]+=5
 H=m[None,:,None]*p
 H[:,:-1]+=(.2*b+.0178*u).sum(2)
 H[:,1:]+=(.15*t-.0075*u).sum(2)
 m[:-1]+=1.2;m[1:]+=.9
 W=np.zeros((len(p),count+1,6));W[:,:,0]=-H[:,:,1];W[:,:,1]=H[:,:,0];W[:,:,5]=-m
 return b,t,d,u,A,W*9.81
def stat(p,R,anchors):
 b,t,d,u,A,W=geo(p,R)
 e=np.arange(p.shape[1])
 weights=(np.abs(e[:,None]-np.array(anchors)[None,:]))
 weights=(weights==weights.min(1)[:,None]).astype(float)
 weights/=weights.sum(1)[:,None]
 reactions=np.zeros_like(W)
 reactions[:,anchors]=-np.einsum('ij,nik->njk',weights,W)
 w=(W+reactions)[:,::-1].cumsum(1)[:,::-1][:,1:]
 f=np.linalg.solve(A,w[...,None])[...,0]
 return f,reactions
def timed(y,x,sign):
 P=np.vstack([[0,0,0],y[:h].reshape(n-1,3),[sign*y[-2],0,0]])
 G=np.concatenate([np.eye(3)[None],Rotation.from_rotvec(y[h:2*h].reshape(n-1,3)).as_matrix(),D[None]])
 rv=Rotation.from_matrix(G[:-1].transpose(0,2,1)@G[1:]).as_rotvec()
 dist=np.einsum('nji,nj->ni',G[:-1],np.diff(P,axis=0))
 t=x[:,None,None]
 a=Rotation.from_rotvec(((t+t*(1-t)*y[-n-2:-2].reshape(n,1))*rv).reshape(-1,3)).as_matrix().reshape(-1,n,3,3)
 move=t*dist+(1-t)*[0,0,.5069351]+t*(1-t)*y[2*h:-n-2].reshape(n,3)
 ps=[np.zeros((len(t),3))];rs=[np.tile(np.eye(3),(len(t),1,1))]
 for i in range(n):
    ps.append(ps[-1]+(rs[-1]@move[:,i,:,None])[:,:,0]);rs.append(rs[-1]@a[:,i])
 return np.stack(ps,axis=1),np.stack(rs,axis=1)
n=6;h=15
def roll(k,x):
 s=(-1)**k
 p,R=timed(np.load(f'timed6_{s}_min.npy'),x,s)
 if k%2:p[:,:,0]+=.78
 return p,R
def lin(x,vertical=False):
 V=Rotation.from_euler('y',0 if vertical else np.pi/2).as_matrix()
 a=.49*np.arange(7)+x[:,None]*np.array([-1,0,1,0,-1,0,1])*.14
 return a[:,:,None]*V[:,2],np.broadcast_to(V,(len(x),7,3,3))
