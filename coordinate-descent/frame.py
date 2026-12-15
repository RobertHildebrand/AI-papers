"""Exact averaging over type counts, with floating-point matrix arithmetic.
Three directions at 120 degrees, m coordinates per direction.
For each input covariance I, block ones or all ones, track second moments
of the two state entries, three output sums and three remaining input sums.
Remaining marginal second moments are one by exchangeability.
"""
import numpy as np
from itertools import product
def rates(m,d):
    c=1-d
    V=np.sqrt(c)*np.array([[1.,-.5,-.5],[0.,np.sqrt(.75),-np.sqrt(.75)]])
    seed=np.array([m*np.eye(3),m*m*np.eye(3),m*m*np.ones((3,3))])
    L=np.vstack([-V,np.zeros((3,3)),np.eye(3)])
    # First 8 rows are the joint covariance, last scalar is sum of output squares.
    prev={(0,0,0):(L@seed@L.T,np.zeros(3))}
    transforms=[]
    for i,v in enumerate(V.T):
        U=np.eye(9)[:8]
        row=np.r_[v,np.zeros(6),c]
        U[:2,:2]-=np.outer(v,v);U[:2,8]=d*v
        U[2+i]+=row;U[5+i,8]=-1.
        transforms.append(np.vstack([U,row]))
    for k in range(1,3*m+1):
        nxt={}
        for a in range(max(0,k-2*m),min(m,k)+1):
            for b in range(max(0,k-a-m),min(m,k-a)+1):
                counts=(a,b,k-a-b)
                out=np.zeros((3,8,8));energy=np.zeros(3)
                for i,j in enumerate(counts):
                    if not j:continue
                    key=list(counts);key[i]-=1
                    X,t=prev[tuple(key)]
                    Y=np.ones((3,9,9));Y[:,:8,:8]=X
                    Y[:,8,:8]=Y[:,:8,8]=X[:,5+i,:]/(m-j+1)
                    U=transforms[i];Z=U@Y@U.T
                    out+=(j/k)*Z[:,:8,:8]
                    energy+=(j/k)*(t+Z[:,8,8])
                nxt[counts]=out,energy
        prev=nxt
    X,t=prev[(m,m,m)]
    B=X[:,2:5,2:5]
    moments=np.array([t,np.trace(B,axis1=1,axis2=2),B.sum((1,2))])
    n=3*m
    gram=np.array([[n,n,n],[n,n*m,n*m],[n,n*m,n*n]])
    return max(abs(np.linalg.eigvals(np.linalg.solve(gram,moments))))
if __name__=='__main__':
    for d in [.25,.75]:
        c=1-d
        print('d',d,'predicted coefficient',2*(-2*d+2*d**3/(c*(1+d)))/(1+d))
        for m in [2,4,8,16,32,48]:
            p=rates(m,d)
            print(3*m,p,3*m*(p-c/(1+d)),flush=True)
