import numpy as np
from itertools import permutations
def sweep(A,X):
    n=len(A)
    f=[X]
    for s in range(1,1<<n):
        z=np.zeros_like(X)
        for i,a in enumerate(A):
            if s>>i&1:
                Y=f[s^(1<<i)]
                z+=Y-np.outer(a,Y[i])-np.outer(Y[i],a)+Y[i,i]*np.outer(a,a)
        f.append(z/s.bit_count())
    return f[-1]
def worst(A):
    n=len(A);s=np.linalg.eigvalsh(A)[0]
    R=max((1-1/n)**n,(1-s/n)**(2*n))
    V=A+(R-(1-R)*s)*np.eye(n)
    return np.linalg.eigvalsh(sweep(A,V)-R*V)[-1]/s
if __name__=='__main__':
    rng=np.random.default_rng(441)
    for n in range(3,10):
        best=-1e9
        for k in range(100):
            M=rng.normal(size=(n,1+k%n))
            M/=np.linalg.norm(M,axis=1)[:,None]
            c=rng.uniform(.3,.9999,size=n) if k%2 else 1-10**rng.uniform(-4,0)
            M=M*np.sqrt(np.broadcast_to(c,(n,)))[:,None]
            A=M@M.T;np.fill_diagonal(A,1.)
            b=worst(A)
            if b>best:best=b;np.savetxt('test%d.txt'%n,A)
        print(n,best,flush=True)
