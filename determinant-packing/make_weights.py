"""Find one feasible cover. Only the exact rational verification is required."""
from math import ceil
import numpy as np
from scipy.optimize import linprog
n = 64
s = np.arange(1,n+1)
pairs = [(i,j) for i in range(1,n+1) for j in range(i,n+1)]
matrix = np.array([((s>=i)&(s<=j))/np.ceil((j-i+1)/s) for i,j in pairs])
result = linprog(np.ones(len(matrix)), -matrix.T, -1/s)
assert result.success
with open('weights.txt','w') as out:
    for (i,j),w in zip(pairs,result.x):
        if w>0:
            print(i,j,ceil(w*10**9)+100,file=out)
