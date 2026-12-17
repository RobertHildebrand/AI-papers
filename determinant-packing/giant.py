import numpy as np
from scipy.optimize import linprog
from math import ceil
n=2584
k=np.arange(1,n+1)
z=[]
for j in range(1,n+1):
 for a in range(1,min(j,n+1-j)+1):
  if j>55 and a>8 and abs(a-.618*j)>2 and abs(a-.382*j)>2 and a!=1:continue
  if j>21 and (j not in [34,55,89,144,233,377,610,987,1597,2584] and j+a!=2585):continue
  f=np.maximum(0,np.minimum(np.minimum(k,a),a+j-k))
  val=(j*a-(j%k)*(a%k))//k+np.minimum(j%k,a%k)
  z.append((j,a,f/val))
a=np.array([row for _,_,row in z])
res=linprog(np.ones(len(a)),-a.T,-1/k)
print(n,res.fun+2/(n+1))
out=[]
for (i,j,_),t in zip(z,res.x):
 if t>1e-9:out.append((i,j,ceil(t*10**12)+20000))
print(len(out))
open('candidate.txt','w').writelines('%d %d %d\n'%x for x in out)
