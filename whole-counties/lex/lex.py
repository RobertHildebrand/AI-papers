"""This analysis was conducted using data from the Redistricting Data Hub."""
from graph import *
from verify import verify
from bound import dual
import ctypes as ct,time,os,random
def ints(v):
 return array.array('i',v)
def count(C,x):
 return len(set(zip(C,x)))-len(set(C))
def main(i,seconds=120):
 r=cases[i];s=r['state'];name=s+'_'+r['type']
 K,L,U,N=[int(r[t]) for t in ['k','L','U','n']]
 G,I,p,*_=load(s.lower());del _
 V=sorted(set(j[:5] for j in I));assert len(V)==N
 idx={j:a for a,j in enumerate(V)}
 C=[idx[j[:5]] for j in I]
 H=nx.Graph();H.add_nodes_from(range(N))
 H.add_edges_from((C[u],C[v]) for u,v in G.edges if C[u]!=C[v])
 P=[0]*N
 for j,v in zip(C,p):P[j]+=v
 row=next(d for d in csv.DictReader(open('Tradeoffs.csv')) if d['case']==name)
 S=int(row['optimal_divided'])
 def audit(x):
  assert N-verify(G,I,p,x,K,L,U)['whole']==S
  return count(C,x)
 options={}
 with zipfile.ZipFile('portfolio-results.zip') as z:
  for f in sorted(z.namelist()):
   if f.startswith('results/'+name+'-') and f.endswith('.xz'):
    raw=lzma.decompress(z.read(f));h=hashlib.sha256(raw).hexdigest()
    if h in options:continue
    x=ints(array.array('H',raw))
    options[h]=(count(C,x),f,x)
 starts=sorted(options.values(),key=lambda o:o[:2])
 cap,f,x=starts[0];assert cap==audit(x)==int(row['min_observed_extra'])
 start=time.monotonic()
 F,W,E=json.load(open('reference.json'))[s]
 ref=list(csv.DictReader(open('ref.csv')))[i]
 assert all(ref[t]==r[t] for t in ['state','type','k','L','U','n'])
 same=(V==F and P==W and {tuple(sorted(e)) for e in H.edges}=={tuple(sorted(e)) for e in E})
 transfer=K-int(ref['clusters']) if same else 0
 assert transfer<=cap
 if transfer==cap:lb,status,dt=transfer,'cluster',0
 else:lb,status,dt=dual(H,P,K,L,U,S,cap,seconds*.34)
 raw_bound=lb
 lb=max(lb,transfer)
 print(name,cap,lb,status,dt,flush=True)
 best=cap;sol=x[:];history=[];tried=0
 if cap>lb:
  lib=ct.CDLL('./merge.so')
  fixed=[ints(p),ints(C),ints(int(j[:12])%10000000 for j in I),ints(v for e in G.edges for v in e)]
  def run(y,level,sec,seed):
   nonlocal best,sol,tried
   n=lib.improve(len(G),G.number_of_edges(),K,N,*[ct.c_void_p(a.buffer_info()[0]) for a in fixed+[y]],L,U,seed,ct.c_double(sec),lb,level)
   assert n>=0;tried+=n
   val=count(C,y)
   if val<best:
    assert val>=lb
    sol=y[:];best=val
   history.append((seed,level,val,n,round(time.monotonic()-start,4)))
  seeds=starts[:4]
  for j,(e,fn,y) in enumerate(seeds):
   if best==lb:break
   run(y[:],1,seconds*.24/len(seeds),8371+j)
  for j in range(12):
   left=start+seconds-time.monotonic()
   if best==lb or left<.15:break
   run(sol[:],int(j%4==3),min(seconds*.12,left-.08),9143+j)
 elapsed=time.monotonic()-start
 assert audit(sol)==best and lb<=best<=cap
 raw=array.array('H',sol).tobytes()
 d=dict(case=name,job=os.getenv('SLURM_ARRAY_JOB_ID'),k=K,L=L,U=U,counties=N,whole=N-S,divided=S,unrestricted_start=int(row['starting_extra']),initial=cap,final=best,lower=lb,gap=best-lb,saved=cap-best,graph_match=same,transfer=transfer,restricted=raw_bound,dual_status=status,dual_s=dt,elapsed_s=round(elapsed,4),trees_attempted=tried,source=f,sha256=hashlib.sha256(raw).hexdigest(),history=history)
 Path('results/'+name+'.xz').write_bytes(lzma.compress(raw))
 Path('results/'+name+'.json').write_text(json.dumps(d))
 print('DONE',name,lb,best,cap,elapsed)
if __name__=='__main__':main(int(sys.argv[1]))
