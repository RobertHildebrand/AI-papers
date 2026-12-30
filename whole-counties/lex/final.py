"""This analysis was conducted using data from the Redistricting Data Hub."""
import audit as a
from audit import Path,table,write,array,zipfile,lzma,ct,json,sha,sys
a.kernel=ct.CDLL(str(Path('verify_blocks.so').resolve())).verify_all
data=Path(sys.argv[1] if len(sys.argv)>1 else '../portfolio')
graphs=zipfile.ZipFile(data/'RDH-adjacency.zip')
inputs=zipfile.ZipFile(data/'frozen140-inputs.zip')
arc=zipfile.ZipFile('lex140-results.zip')
retry=zipfile.ZipFile('lexretry-results.zip')
sup={r['case']:r for r in map(json.loads,open('support.jsonl'))}
out=[]
params={r['case']:[int(r[f]) for f in ['k','L','U','whole']] for r in table('Lex.csv')}
with zipfile.ZipFile('Plans.zip','w') as z:
 for r in table('Lex.csv'):
  case=r['case'];s=case[:2]
  K,L,U,W=params[case]
  name='results/'+case+'.xz'
  best=(retry if case=='NY_SH' else arc).read(name)
  method='ARC';val=int(r['final'])
  assert sha(lzma.decompress(best))==r['sha256']
  seed=case.replace('_SS','_SH') if s in ['AZ','NJ','WA'] else case
  f=Path('lift',seed+'.xz')
  if f.exists():
   assert params[case]==params[seed]
   x=f.read_bytes();raw=lzma.decompress(x)
   meta,deg,edges,nc,c=a.graph(s.lower(),graphs);p=lzma.decompress(inputs.read('replaydata/'+s))
   C,mn,mx=a.verify(meta,deg,edges,nc,c,p,[raw],K,L,U)[0]
   assert W==C
   e=len(set(zip(array.array('I',c),array.array('H',raw))))-nc
   if e<val:
    method='lift '+seed;val=e;best=x
  lb=max(int(r['lower']),sup.get(case,{}).get('lb',0))
  assert lb<=val and r['graph_match']=='True' and int(r['transfer'])==int(r['unrestricted_start'])
  z.writestr(case+'.xz',best)
  out.append(dict(case=case,k=K,L=L,U=U,counties=r['counties'],whole=W,divided=r['divided'],unrestricted=int(r['transfer']),start=int(r['initial']),arc=int(r['final']),arc_lb=int(r['lower']),lower=lb,upper=val,gap=val-lb,saved=int(r['initial'])-val,method=method,sha256=sha(lzma.decompress(best))))
write('Results.csv',out)
for g in ['CD','SS','SH','']:
 R=[r for r in out if r['case'].endswith(g)]
 print(g,len(R),sum(r['gap']==0 for r in R),sum(r['saved']>0 for r in R),sum(r['lower']>r['unrestricted'] for r in R),[sum(r[t] for r in R) for t in ('unrestricted','start','arc','lower','upper','saved','gap')])
print('changed',[(r['case'],r['lower'],r['upper']) for r in out if r['method']!='ARC' or r['lower']!=r['arc_lb']])
