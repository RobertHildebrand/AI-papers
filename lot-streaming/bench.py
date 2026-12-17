"""Identical exact kernels with different search strategies. Times in microseconds."""
import csv, time, statistics
from fractions import Fraction as F
from lot_streaming_1plusm import integer_optimum

def run(args,sep,count):
    t=time.perf_counter_ns()
    for _ in range(count):
        integer_optimum(*args,separate=sep)
    return (time.perf_counter_ns()-t)/1000/count

def benchmark(args,opt):
    U,m,p,t,N=args
    counts=[]
    for sep in (False,True):
        M,s,j=integer_optimum(*args,separate=sep)
        assert M==opt and sum(s)==U and len(s)==len(j)<=N and min(s)>0
        ends=[0]*m
        c=0
        for q,h in zip(s,j):
            c+=q+t
            ends[h]=max(ends[h],c)+q*p
        assert max(ends)==M
        counts.append(max(1,min(256,round(2000/run(args,sep,2)))))
    samples=[[],[]]
    for i in range(7):
        for sep in (i%2,1-i%2):
            samples[sep].append(run(args,bool(sep),counts[sep]))
    joint,sep=map(statistics.median,samples)
    return [joint,sep,sep/joint,*counts,*samples[0],*samples[1]]

if __name__=='__main__':
    with open('grid.csv') as f, open('times.csv','w') as out:
        w=csv.writer(out,lineterminator='\n')
        w.writerow('U t m p joint separate ratio batchesJ batchesS'.split()+[s+str(i) for s in 'JS' for i in range(7)])
        for r in csv.DictReader(f):
            U=int(r['U'])
            args=U,int(r['m']),F(r['p']),F(r['t']),U//2
            w.writerow([r[k] for k in ['U','t','m','p']]+benchmark(args,F(r['optimum'])))
