"""Independent block traversal. Supply either native archives or packed graphs and PL ZIPs."""
import sys,csv,itertools,array,zipfile,lzma,json,hashlib,ctypes as ct
from pathlib import Path
sys.path.insert(0,'lex')
import audit
assert sys.byteorder=='little'
if not __debug__:raise RuntimeError('Enable assertions')
root=Path(sys.argv[1])
audit.kernel=ct.CDLL(str(Path(sys.argv[2] if len(sys.argv)>2 else "verify_blocks.so").resolve())).verify_all
plans=zipfile.ZipFile('data/Plans.zip')
rows=list(csv.DictReader(open('data/Results.csv')))
if (root/'RDH-adjacency.zip').exists():
 graphs=zipfile.ZipFile(root/'RDH-adjacency.zip')
 inputs=zipfile.ZipFile(root/'frozen140-inputs.zip')
def load(s):
 if 'graphs' in globals():
  return (*audit.graph(s.lower(),graphs),lzma.decompress(inputs.read('replaydata/'+s)))
 with zipfile.ZipFile(root/(s.lower()+'.zip')) as z:
  pop={}
  for line in z.open(s.lower()+'geo2020.pl'):
   if line[8:11]==b'750':
    v=line.rstrip(b'\r\n').split(b'|');pop[v[9]]=int(v[-7])
 ids=sorted(pop)
 with lzma.open(root/'packed'/(s.lower()+'.xz')) as f:
  meta=json.loads(f.readline());assert audit.sha(b''.join(ids))==meta['sha']
  deg=f.read(meta['n']);edges=f.read(4*meta['m'])
 lut={};c=array.array('I',(lut.setdefault(i[:5],len(lut)) for i in ids))
 return meta,deg,edges,len(lut),c.tobytes(),array.array('I',(pop[i] for i in ids)).tobytes()
for state,group in itertools.groupby(rows,lambda r:r['case'][:2]):
 meta,deg,edges,nc,c,p=load(state)
 for r in group:
  raw=lzma.decompress(plans.read(r['case']+'.xz'))
  assert audit.sha(raw)==r['sha256']
  k,L,U=map(int,[r['k'],r['L'],r['U']])
  W,mn,mx=audit.verify(meta,deg,edges,nc,c,p,[raw],k,L,U)[0]
  E=len(set(zip(array.array('I',c),array.array('H',raw))))-nc
  assert (W,E,nc)==tuple(int(r[f]) for f in ['whole','upper','counties'])
  print(r['case'],W,E,mn,mx)
