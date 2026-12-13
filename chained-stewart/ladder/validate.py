from rail import *
import rail
from distances import gap
for k in [0,1,2,3]:
 x=np.linspace(0,1,10001)
 p,R=roll(k,x) if k<2 else lin(x-.5,k==3)
 if k<2:
    M=D@R[:,6].transpose(0,2,1)
    a,g=(p-p[:,6:])@M.transpose(0,2,1)+p[-1,6],M[:,None]@R
    tests=[(p,R,[0]),(a,g,[6])]
 else:tests=[(p,R,[0,4]),(p,R,[2,6])]
 for p,R,s in tests:
    for scale in [1.,.7]:
        rail.scale_mass=scale
        b,t,d,u,A,W=geo(p,R)
        f,w=stat(p,R,s)
        assert abs((w+W).sum(1)).max()<1e-8
        internal=(A@f[...,None])[...,0]
        z=np.zeros_like(internal[:,:1])
        assert abs((w+W)+np.diff(np.concatenate([z,internal,z],axis=1),axis=1)).max()<1e-8
    j=np.minimum(((u@R[:,:-1])*U).sum(-1),((u@R[:,1:])*U).sum(-1))
    assert d.min()>.38044 and d.max()<.580434 and j.min()>np.cos(np.deg2rad(55))
    assert np.linalg.det(A).min()>0 and abs(f).max()<889.644
    assert np.diagonal(R[:,:-1].swapaxes(2,3)@R[:,1:],axis1=2,axis2=3).min()>=.5
    assert ((t-b)@R[:,:-1])[...,2].min()>0
    if k<2:
        floor=p[:,:,2]-rad*np.linalg.norm(R[:,:,2,:2],axis=2)-off*abs(R[:,:,2,2])
        floor[:,0]+=off*np.maximum(0,R[:,0,2,2]);floor[:,6]+=off*np.maximum(0,-R[:,6,2,2])
        assert floor.min()>-1e-10
    a=b[::10].reshape(-1,36,3);h=t[::10].reshape(-1,36,3)
    print(k,s,'stroke range',d.min(),d.max(),'max cone',np.degrees(np.arccos(j.min())),'min axis gap',min(gap(a[:,i],h[:,i],a[:,l],h[:,l]) for i in range(36) for l in range(i)))
