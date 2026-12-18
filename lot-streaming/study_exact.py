"""Recheck the specialized solver during the Gurobi campaign. All times in us."""
import csv,time,statistics
from fractions import Fraction as F
from lot_streaming_1plusm import integer_optimum
with open('grid.csv') as f: grid=list(csv.DictReader(f))
with open('study_exact.csv','w',buffering=1) as f:
    w=csv.writer(f,lineterminator='\n')
    w.writerow('id U t m p makespan count joint_us'.split()+['batch'+str(i) for i in range(7)])
    for i,r in enumerate(grid):
        U,m=int(r['U']),int(r['m'])
        p,t=F(r['p']),F(r['t'])
        args=(U,m,p,t,U//2)
        M,s,j=integer_optimum(*args)
        assert M==F(r['optimum']) and 0<len(j)==len(s)<=U//2 and min(s)>0 and sum(s)==U
        c=0
        free=[0]*m
        for size,k in zip(s,j):
            c+=size+t
            free[k]=max(free[k],c)+size*p
        assert max(free)==M
        samples=[]
        for b in range(7):
            start=time.perf_counter_ns()
            for _ in range(64):
                integer_optimum(*args)
            samples.append((time.perf_counter_ns()-start)/64000)
        w.writerow([i,U,t,m,p,M,len(s),statistics.median(samples),*samples])
        time.sleep(3)
