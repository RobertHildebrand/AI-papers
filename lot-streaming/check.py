from lot_streaming_1plusm import integer_optimum
from fractions import Fraction as F
from itertools import product
from time import perf_counter
import csv

def brute(U,m,p,t,N):
    def go(u,k,time,ends):
        if not u: return max(ends)
        return min(go(u-x,k-1,time+x+t,ends[:j]+(max(time+x+t,e)+p*x,)+ends[j+1:])
                   for x in range(1 if k>1 else u,u+1) for j,e in enumerate(ends))
    return go(U,N,0,(0,)*m)

def check(U,m,p,t,N):
    M,s,j=integer_optimum(U,m,p,t,N)
    assert len(s)==len(j)<=N and sum(s)==U and min(s)>0
    ends=[0]*m
    time=0
    for x,k in zip(s,j):
        time+=x+t
        ends[k]=max(time,ends[k])+x*p
    assert max(ends)==M
    return M,s,j

if __name__=='__main__':
    rows=[]
    for U,t,m,p in product([100,1000],map(F,['1/5','1','5']),[2,5,10],map(F,['1/5','3/5','1','3','5'])):
        M,s,j=check(U,m,p,t,U//2)
        rows.append((U,t,m,p,M,len(s),str(s),str(j)))
    with open('grid.csv','w') as f:
        w=csv.writer(f); w.writerow('U t m p optimum count sizes machines'.split()); w.writerows(rows)
    ts=[]
    for _ in range(11):
        t0=perf_counter()
        for U,t,m,p,*_rest in rows: integer_optimum(U,m,p,t,U//2)
        ts.append(perf_counter()-t0)
    print('90 cases median seconds',sorted(ts)[5])
    print(check(50,3,F(2),F(2),50))
    count=0
    for U,m,p,t in product(range(1,7),range(1,4),map(F,['1/3','2','7/2']),map(F,['1/5','1','4'])):
        for N in range(1,U+1):
            assert check(U,m,p,t,N)[0]==brute(U,m,p,t,N)
            count+=1
    print('exhaustive checks',count)
