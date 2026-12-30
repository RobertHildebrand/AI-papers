"""This analysis was conducted using data from the Redistricting Data Hub."""
import array,ctypes as ct,csv,hashlib,itertools,json,lzma,random,sys,zipfile
from pathlib import Path
from itertools import accumulate
def table(n):
 with open(n) as f:return list(csv.DictReader(f))
def write(n,rows):
 with open(n,'w') as f:
  w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
def sha(data):return hashlib.sha256(data).hexdigest()
def graph(s,z):
 ids=['%015d'%i for i in accumulate(array.array('Q',lzma.decompress(z.read(s+'.ids.xz'))))]
 with lzma.open(z.open('packed/'+s+'.xz')) as fp:
  meta=json.loads(fp.readline());n=meta['n'];m=meta['m']
  assert n==len(ids) and sha(''.join(ids).encode())==meta['sha']
  deg=fp.read(n);edges=fp.read(4*m)
  assert len(deg)==n and len(edges)==4*m
 lut={}
 counties=array.array('I',(lut.setdefault(a[:5],len(lut)) for a in ids))
 return meta,deg,edges,len(lut),counties.tobytes()
def verify(meta,deg,edges,nc,counties,pop,labels,k,L,U):
 n=meta['n'];nr=len(labels)
 assert len(pop)==4*n and all(len(a)==2*n for a in labels)
 out=(ct.c_int*(3*nr))()
 rc=kernel(n,meta['m'],k,nc,L,U,nr,deg,edges,pop,counties,b''.join(labels),out)
 assert rc==0,rc
 return [out[3*i:3*i+3] for i in range(nr)]
if __name__=='__main__':
 kernel=ct.CDLL(str(Path('verify_blocks.so').resolve())).verify_all
 data=Path(sys.argv[1] if len(sys.argv)>1 else '../portfolio')
 graphs=zipfile.ZipFile(data/'RDH-adjacency.zip')
 inputs=zipfile.ZipFile(data/'frozen140-inputs.zip')
 plans=zipfile.ZipFile(data/'portfolio-results.zip')
 z=zipfile.ZipFile('lex140-results.zip')
 assert sha(z.read('source.sha256'))=='94f2a1a3774a3e5bd4c36e15d80de4a17dd8b83b6d7b158556089882a04639fe'
 assert sha(z.read('freeze.sha256'))=='49f086b7e5e01ae92f05914fb57af82a5f38773a2de2e927f7c3a03fd559837b'
 for line in z.read('source.sha256').decode().splitlines():
  h,f=line.split('  ');assert sha(Path(f).read_bytes())==h
 assert len(z.namelist())==420
 retry=zipfile.ZipFile('lexretry-results.zip')
 assert sha(retry.read('freeze.sha256'))=='afa38649f7a8ab6c967b01c84311d2a44d9603e562018e0004692fdcd4cf9c38'
 for line in retry.read('source.sha256').decode().splitlines():
  h,f=line.split('  ');assert sha(Path('retry' if f in ['bound.py','launch.sh'] else '.',f).read_bytes())==h
 rows=[];ref=json.load(open('reference.json'))
 goals={r['case']:r for r in table('Tradeoffs.csv')};base=table('ref.csv')
 for s,cases in itertools.groupby(enumerate(table('instances.csv')),key=lambda t:t[1]['state']):
  meta,deg,edges,nc,county=graph(s.lower(),graphs)
  c=array.array('I',county);pop=lzma.decompress(inputs.read('replaydata/'+s))
  P=[0]*nc
  for i,v in zip(c,array.array('I',pop)):P[i]+=v
  F,W,A=ref[s];adj=set()
  e=iter(array.array('I',edges))
  for v,t in enumerate(deg):
   for _ in range(t):
    j=v+next(e)
    if c[v]!=c[j]:adj.add((c[v],c[j]))
  names=sorted(set(('%015d'%a)[:5] for a in accumulate(array.array('Q',lzma.decompress(graphs.read(s.lower()+'.ids.xz'))))))
  ok=F==names and W==P and adj=={tuple(sorted(x)) for x in A}
  for i,r in cases:
   case=s+'_'+r['type'];tr=goals[case];k,L,U=[int(r[t]) for t in ('k','L','U')]
   source,job=(retry,'10010345') if i==93 else (z,'10010173')
   d=json.loads(source.read('results/'+case+'.json'));d.pop('history')
   assert (k,L,U,nc,case)==(d['k'],d['L'],d['U'],d['counties'],d['case'])
   assert 'DONE '+case+' ' in source.read('logs/'+job+'-'+str(i)+'.out').decode()
   assert d['job']==job and d['graph_match']==ok
   assert d['transfer']==(k-int(base[i]['clusters']) if ok else 0)
   assert d['lower']==max(d['transfer'],d['restricted'])<=d['final']<=d['initial']==int(tr['min_observed_extra'])
   raw=lzma.decompress(source.read('results/'+case+'.xz'))
   assert sha(raw)==d['sha256']
   orig=lzma.decompress(inputs.read('replaydata/'+case))
   seed=lzma.decompress(plans.read(d['source']))
   vals=verify(meta,deg,edges,nc,county,pop,[orig,seed,raw],k,L,U)
   assert vals[1][0]==vals[2][0]==d['whole']==nc-int(tr['optimal_divided'])
   for a,b in zip([orig,seed,raw],['unrestricted_start','initial','final']):
    assert len(set(zip(c,array.array('H',a))))-nc==d[b]
   assert d['gap']==d['final']-d['lower'] and d['saved']==d['initial']-d['final']
   d.update(minpop=vals[2][1],maxpop=vals[2][2])
   rows.append(d)
 assert len(rows)==140
 write('Lex.csv',rows)
 for g in ['CD','SS','SH','']:
  a=[r for r in rows if r['case'].endswith(g)]
  print(g,len(a),sum(r['graph_match'] for r in a),sum(r['saved']>0 for r in a),sum(r['gap']==0 for r in a),sum(r['lower']>r['unrestricted_start'] for r in a),[sum(r[t] for r in a) for t in ('initial','final','lower','unrestricted_start')])
