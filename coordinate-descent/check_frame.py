"""Compare type counts with a direct enumeration in dimension six."""
from itertools import permutations
from frame import rates
import numpy as np
for d in (.25,.75):
    A=np.kron(1.5*np.eye(3)-.5*np.ones((3,3)),np.ones((2,2)))*(1-d)+d*np.eye(6)
    I=np.eye(6)
    updates=[I-np.outer(e,row) for e,row in zip(I,A)]
    M=np.zeros((36,36))
    for order in permutations(updates):
        T=I
        for U in order:T=U@T
        M+=np.kron(T,T)/720
    p=max(abs(np.linalg.eigvals(M)))
    assert abs(p-rates(2,d))<1e-12
    print('720 orders',d,p)
