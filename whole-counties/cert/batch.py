"""Replay the finite integer model with independent CP-SAT search."""
from repeat import *
from concurrent.futures import ProcessPoolExecutor,as_completed

def attempt(job):
    name,j,pct,sec=job
    try:M=tree(name,C[name][j],pct)
    except OverflowError:return 'OVERFLOW'
    if any(a>b for a,b in M.bounds):return 'EMPTY'
    return check(M,sec)

if __name__=='__main__':
    tasks=[(n,int(j),int(p),int(t)) for n,j,p,t in (l.split() for l in open(sys.argv[1]))]
    with ProcessPoolExecutor(int(sys.argv[2])) as pool:
        F={pool.submit(attempt,x):x for x in tasks}
        for fut in as_completed(F):
            print(*F[fut],fut.result(),flush=True)
