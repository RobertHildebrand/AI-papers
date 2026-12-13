import rail
from rail import *
for ratio in [1,.7,.65]:
 rail.scale_mass=ratio
 for k in range(4):
    x=np.linspace(0,1,10001)
    p,R=roll(k,x) if k<2 else lin(x-.5,k==3)
    if k<2:
        M=R[-1,6]@R[:,6].transpose(0,2,1)
        a,g=(p-p[:,6:])@M.transpose(0,2,1)+p[-1,6],M[:,None]@R
        tests=[(p,R,[0]),(a,g,[6])]
    else:tests=[(p,R,[0,4]),(p,R,[2,6]),(p,R,[0])]
    for p,R,s in tests:
        f,w=stat(p,R,s)
        m=w[:,:,:3]-np.cross(p,w[:,:,3:])
        print(ratio,k,s,abs(f).max().round(3),np.linalg.norm(m,axis=2).max().round(3),np.linalg.norm(w[:,:,3:],axis=2).max().round(3),flush=True)
