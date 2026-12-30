"""This data was generated using data from the Redistricting Data Hub."""
import csv,zipfile,lzma,hashlib,io,json,re,sys,array,time
from pathlib import Path
def additions(f):
 s=''.join(''.join(o.get('text',[])) for c in json.load(open(f+'.ipynb'))['cells'] for o in c.get('outputs',[]))
 return re.findall(r"\('(\d+)', '(\d+)'\)",s)
def pack(path):
 s=path.name[:2];z=zipfile.ZipFile(path)
 meta=dict(state=s,archive=hashlib.sha256(path.read_bytes()).hexdigest(),credit=__doc__)
 with lzma.open('packed/'+s+'.tmp','wb',preset=3) as w:
  for level,width,src in [('b',15,'links'),('t',11,'tract')]:
   name=s+'_'+level+'_2020_rook_adjacency.csv'
   def rows():
    with z.open(name) as fp:
     for r in csv.DictReader(io.TextIOWrapper(fp,encoding='utf-8-sig')):
      yield r['GEOID20'].zfill(width),r['ADJ_GEOMS']
   ids=sorted(u for u,_ in rows());n=len(ids);idx=dict(zip(ids,range(n)))
   assert len(idx)==n and all(len(i)==width and i.isdigit() for i in ids)
   A=set();B=set()
   for u,nb in rows():
    i=idx[u]
    for v in re.findall(r'\d+',nb):
     j=idx[v.zfill(width)]
     assert i!=j
     if i<j:A.add(i*n+j)
     else:B.add(j*n+i)
   diff=len(A^B);A.update(B);del B
   extra=[(u,v) for u,v in additions(src) if u[:2]==ids[0][:2]]
   original=len(A)
   for u,v in extra:
    i,j=sorted([idx[u],idx[v]]);A.add(i*n+j)
   deg=bytearray(n);delta=array.array('I')
   for e in sorted(A):
    i,j=divmod(e,n);deg[i]+=1;delta.append(j-i)
   dat=dict(n=n,sha=hashlib.sha256(''.join(ids).encode()).hexdigest(),raw=original,m=len(A),asymmetric=diff,links=extra)
   print(s,level,n,original,len(A),diff,flush=True)
   w.write(json.dumps(dat).encode()+b'\n');w.write(deg);w.write(delta.tobytes())
   del A,idx,ids,delta
  w.write(json.dumps(meta).encode())
 Path('packed/'+s+'.tmp').rename('packed/'+s+'.xz')
if __name__=='__main__':
 for _ in range(int(sys.argv[1]) if len(sys.argv)>1 else 1):
  for p in sorted((Path.home()/'Downloads').glob('??_census_2020_adjacencies.zip')):
   if not Path('packed/'+p.name[:2]+'.xz').exists():
    try:pack(p)
    except Exception as e:print(p,repr(e),flush=True)
  if len(list(Path('packed').glob('*.xz')))==49:break
  time.sleep(4)
