"""Run after sh compile_study.sh. Resume a partial file with the same settings."""
import csv,subprocess,math,os
from concurrent.futures import ThreadPoolExecutor,as_completed
from fractions import Fraction as F
from threading import Lock
with open('grid.csv') as f: grid=list(csv.DictReader(f))
limit=10
fields='id model U t m p D status build sec gap_sec incumbent_tick bound_tick replay_tick nodes vars rows'.split()
out='gurobi.csv'
done=set()
if os.path.exists(out):
    with open(out) as f: done={(int(r['id']),r['model']) for r in csv.DictReader(f)}
large=Lock()
def run(task):
    i,k=task
    r=grid[i]
    U,m=int(r['U']),int(r['m'])
    p,t=F(r['p']),F(r['t'])
    D=math.lcm(p.denominator,t.denominator)
    args=['./gurobi_study',k,*map(str,[U,m,D,int(p*D),int(t*D),limit])]
    def call():
        return subprocess.check_output(args,text=True).strip().splitlines()[-1].split(',')
    if k=='C' and U==1000:
        with large: result=call()
    else: result=call()
    assert len(result)==10 and result[0] in ('2','9'),result
    return [i,k,U,t,m,p,D,*result]
# Interleave the 45 largest size-indexed runs with the other 315 tasks.
small=[(i,k) for i in range(90) for k in 'SABC' if i<45 or k!='C']
tasks=[]
for j in range(45): tasks.extend([(45+j,'C'),*small[7*j:7*j+7]])
with open(out,'a',buffering=1) as f, ThreadPoolExecutor(6) as pool:
    w=csv.writer(f,lineterminator='\n')
    if not done:w.writerow(fields)
    futures={pool.submit(run,t):t for t in tasks if t not in done}
    for future in as_completed(futures):
        try:w.writerow(future.result())
        except Exception as e:print(futures[future],e,flush=True)
