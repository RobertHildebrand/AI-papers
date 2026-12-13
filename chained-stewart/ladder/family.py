import rail
import numpy as np
for n in range(6,39,4):
 stat=rail.stat
 for v in [0,1]:
    V=rail.Rotation.from_euler('y',0 if v else np.pi/2).as_matrix()
    i=np.arange(n+1)
    a=.49*i+np.array([-.07,.07])[:,None]*np.array([-1,0,1,0])[i%4]
    p=a[:,:,None]*V[:,2];R=np.broadcast_to(V,(2,n+1,3,3))
    for s in [i[::4],i[2::4]]:
        f,w=stat(p,R,s)
        print(n,v,s[0],np.max(abs(f)),np.linalg.norm(w[:,:,:3]-np.cross(p,w[:,:,3:]),axis=2).max(),np.linalg.norm(w[:,:,3:],axis=2).max())
