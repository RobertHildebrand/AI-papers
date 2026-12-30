"""This analysis was conducted using data from the Redistricting Data Hub."""
from graph import *
from verify import verify
from time import perf_counter as clock
import os,random,signal,traceback,struct,platform
import improved,classic,repair
from prepare import encode
def digest(x):return hashlib.sha256(array.array('H',x).tobytes()).hexdigest()
def prepare(i):
 r=cases[i];s=r['state'].lower();name=r['state']+'_'+r['type']
 k,L,U=[int(r[a]) for a in ['k','L','U']]
 G,I,p,q,_,_,data=load(s)
 x=published(name,'min-split',I)
 warm=verify(G,I,p,x,k,L,U)['whole']
 c,q,g=encode(I)
 return name,k,L,U,G,I,p,q,data,x,c,g,warm
from design import SEEDS,GROUPS,permutation,search_seed

def trial(meta,G,c,p,q,g,x,N,group,meta_ids):
 # The shared clock includes forking, shuffling, checkpointing and restarts.
 budget=meta['limit']
 arm=f"s{meta['rng_seed']}-g{group}"
 root=Path('results')/(meta['case']+'-'+arm)
 d=dict(meta,arm=arm,group=group,lb=meta['start'],ub=N,events=[],attempts=[],status='limit')
 def save():
  tmp=root.with_suffix('.tmp')
  tmp.write_text(json.dumps(d))
  tmp.replace(root.with_suffix('.json'))
 print('TRIAL',meta['case'],arm,flush=True)
 start=clock()
 for j,key in enumerate(GROUPS[group]):
  begin=clock()-start
  deadline=min(budget,begin+budget/3)
  if begin>=deadline:break
  seed=search_seed(meta["rng_seed"],group,j)
  d["attempts"].append(dict(key=key,search_seed=seed,begin=begin,deadline=deadline))
  save()
  pid=os.fork()
  if not pid:
   try:
    os.setsid()
    signal.signal(signal.SIGALRM,signal.SIG_DFL)
    left=deadline-(clock()-start)
    if left<=0:os._exit(124)
    signal.setitimer(signal.ITIMER_REAL,left)
    random.seed(314)
    perm=permutation(N,group,j)
    d['attempts'][-1]['perm']=perm
    ranks=[perm[v] for v in c]
    def report(stage,lb,ub,y=None):
     if clock()-start>deadline:os._exit(124)
     if lb>d['lb']:
      assert y is not None
      root.with_suffix('.'+str(lb)).write_bytes(array.array('H',y).tobytes())
      d['lb']=lb
     d['ub']=min(ub,d['ub'])
     assert d['lb']<=d['ub']
     ts=clock()-start
     if ts>deadline:os._exit(124)
     d['events'].append((j,stage,ts,d['lb'],d['ub']))
     save()
     if d['lb']==d['ub']:os._exit(0)
    # Preserve the original phase allocations, truncate externally at 40s.
    args=(G,ranks,p,q,g,x,meta['k'],meta['L'],meta['U'],budget,report,clock(),seed)
    if j==1:classic.run(*args)
    else:
     repair.intensive=(j==2)
     improved.run(*args,j==2)
    os._exit(0)
   except BaseException:
    traceback.print_exc();os._exit(1)
  _,code=os.waitpid(pid,0)
  try:os.killpg(pid,signal.SIGKILL) # reap any remaining tile worker
  except ProcessLookupError:pass
  rc=os.waitstatus_to_exitcode(code)
  d=json.loads(root.with_suffix('.json').read_text())
  elapsed=clock()-start
  d['attempts'][-1].update(rc=rc,elapsed=elapsed)
  if rc not in (0,124,-signal.SIGALRM):
   d['status']='error';break
  if d['lb']==d['ub']:
   if elapsed<=budget and d['events']:
    d.update(status='proved',proof_s=elapsed)
   break
 d['elapsed']=elapsed if d['attempts'] else clock()-start
 raw=x if d['lb']==meta['start'] else array.array('H',root.with_suffix('.'+str(d['lb'])).read_bytes())
 check=verify(G,meta_ids,p,raw,meta['k'],meta['L'],meta['U'])
 assert d['lb']==check['whole'] and digest(x)==meta['seed_hash']
 d.update(checked=check['whole'],hash=digest(raw))
 save();print('AUDIT',meta['case'],arm,len(d['attempts']),d['status'],d['lb'],d['ub'],d.get('proof_s'),flush=True)
 with lzma.open(root.with_suffix('.xz'),'wb') as f:f.write(array.array('H',raw).tobytes())

def main(task,limit):
 i=task%len(cases);rng_seed=SEEDS[task//len(cases)]
 before=clock()
 name,k,L,U,G,I,p,q,data,x,c,g,warm=prepare(i)
 N=len({u[:5] for u in I})
 meta=dict(task=task,rng_seed=rng_seed,case=name,i=i,start=warm,seed_hash=digest(x),archive=data['archive'],node_hash=data['block']['sha'],n=len(G),m=G.number_of_edges(),k=k,L=L,U=U,host=platform.node(),job=os.getenv('SLURM_ARRAY_JOB_ID'),limit=limit,load_s=clock()-before)
 print('INPUT',meta,flush=True)
 for seq in range(len(GROUPS)):
  trial(dict(meta,sequence=seq),G,c,p,q,g,x,N,(task+seq)%len(GROUPS),I)
if __name__=='__main__':main(int(sys.argv[1]),float(sys.argv[2]))
