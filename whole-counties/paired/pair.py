"""This analysis was conducted using data from the Redistricting Data Hub."""
from graph import *
from verify import verify
from time import perf_counter as clock
import os,random,signal,traceback,struct,platform
import improved
sys.path.insert(0,'upstream')
import main as sb, utils, gurobipy as gp
def digest(x):return hashlib.sha256(array.array('H',x).tobytes()).hexdigest()
def prepare(i):
 r=cases[i];s=r['state'].lower();name=r['state']+'_'+r['type']
 k,L,U=[int(r[a]) for a in ['k','L','U']]
 G,I,p,q,_,_,data=load(s)
 with zipfile.ZipFile(s+'.zip') as z:
  for l in z.open(s+'geo2020.pl'):
   if l[8:11]==b'750':
    v=l.rstrip(b'\r\n').split(b'|')
    import bisect
    j=bisect.bisect_left(I,v[9].decode());assert I[j]==v[9].decode()
    G.nodes[j].update(GEOID20=I[j],P0010001=p[j],INTPTLAT20=float(v[-5]),INTPTLON20=float(v[-4]),boundary_node=False,boundary_perim=0)
 utils.update_attributes(G,r['state'])
 nx.set_edge_attributes(G,0,'shared_perim')
 assert utils.get_k_L_U(G,r['state'],r['type'])==(k,L,U)
 x=published(name,'min-split',I)
 warm=verify(G,I,p,x,k,L,U)['whole']
 D=[[] for _ in range(k)]
 for v,a in enumerate(x):D[a].append(v)
 return name,k,L,U,G,I,p,q,data,x,D,warm
def main(i,limit):
 before=clock()
 name,k,L,U,G,I,p,q,data,x,D,warm=prepare(i)
 N=len({u[:5] for u in I})
 meta=dict(case=name,i=i,start=warm,seed_hash=digest(x),archive=data['archive'],node_hash=data['block']['sha'],n=len(G),m=G.number_of_edges(),k=k,L=L,U=U,host=platform.node(),job=os.getenv('SLURM_ARRAY_JOB_ID'),limit=limit,load_s=clock()-before)
 print('INPUT',meta,flush=True)
 for arm in (['sb','new'] if i%2==0 else ['new','sb']):
  root=Path('results')/(name+'-'+arm)
  d=dict(meta,arm=arm,lb=warm,ub=N,status='limit',events=[],fails=0)
  def save():
   tmp=root.with_suffix('.tmp');tmp.write_text(json.dumps(d));tmp.replace(root.with_suffix('.json'))
  save()
  pid=os.fork()
  if not pid:
   try:
    random.seed(314)
    if arm=='sb':
     gp.setParam('OutputFlag',0);gp.setParam('Threads',1);gp.setParam('Seed',314)
     model=gp.Model();model.addVar();model.optimize();model.dispose()
    def report(stage,lb,ub,y=None):
     ts=clock()-start
     if ts>limit:os._exit(124)
     if lb>d['lb']:
      assert y is not None
      root.with_suffix('.'+str(lb)).write_bytes(array.array('H',y).tobytes())
      d.update(lb=lb,found_s=ts)
     d['ub']=min(ub,d['ub'])
     assert d['ub']>=d['lb']
     d['events'].append((stage,ts,d['lb'],d['ub']))
     if d['lb']==d['ub'] and 'proof_s' not in d:d['proof_s']=ts
     save()
    if arm=='sb':
     obj,whole,csd=sb.obj,sb.number_of_whole_counties,sb.cluster_sketch_detail
     def bound(*a,**kw):
      b=obj(*a,**kw)
      if not d['fails']:report('master',d['lb'],b)
      return b
     def count(g,plan,*a,**kw):
      v=whole(g,plan,*a,**kw)
      if v>d['lb']:
       y=[-1]*len(I)
       for j,A in enumerate(plan):
        for u in A:
         assert y[u]==-1;y[u]=j
       report('plan',v,d['ub'],y)
      return v
     def details(*a,**kw):
      result=csd(*a,**kw)
      if result[0]=='inconclusive':d['fails']+=1;save()
      return result
     sb.obj=bound;sb.number_of_whole_counties=count;sb.cluster_sketch_detail=details
    signal.signal(signal.SIGALRM,signal.SIG_DFL)
    start=clock();signal.setitimer(signal.ITIMER_REAL,limit)
    if arm=='sb':
     result=sb.solve_max_whole(G,L,U,k,D,verbose=False,time_limit=limit)
     assert result['LB']==d['lb'] and len(result['Fail'])==d['fails']
     report('final',result['LB'],result['UB'])
    else:improved.run(i,limit,G,I,p,q,x,report,start)
    elapsed=clock()-start
    if elapsed<=limit:
     signal.setitimer(signal.ITIMER_REAL,0)
     d.update(elapsed=elapsed,status='returned');save()
    sys.stdout.flush();os._exit(0)
   except BaseException:
    traceback.print_exc();os._exit(1)
  _,code=os.waitpid(pid,0);rc=os.waitstatus_to_exitcode(code)
  d=json.loads(root.with_suffix('.json').read_text())
  if rc not in (0,124,-signal.SIGALRM):d.update(status='error')
  raw=x if d['lb']==warm else array.array('H',root.with_suffix('.'+str(d['lb'])).read_bytes())
  check=verify(G,I,p,raw,k,L,U)
  assert d['lb']==check['whole'] and digest(x)==meta['seed_hash']
  d.update(checked=check['whole'],hash=digest(raw),rc=rc)
  if d['status']=='limit':d['elapsed']=limit
  save();print('AUDIT',name,arm,rc,d['status'],d['lb'],d['ub'],d.get('proof_s'),flush=True)
  with lzma.open(root.with_suffix('.xz'),'wb') as f:f.write(array.array('H',raw).tobytes())
if __name__=='__main__':main(int(sys.argv[1]),float(sys.argv[2]))
