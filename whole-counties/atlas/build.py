"""Recreate the public atlas from TIGER2020 block polygons and the label files."""
from pathlib import Path
import numpy as np,zipfile,lzma,struct,hashlib,subprocess,shutil,csv,json,sys
root=Path('..');out=Path('atlas');cache=Path('cache')
if Path('../site').exists():root=Path('../site/whole-counties');out=root/'atlas'
for d in [out,cache,out/'maps',out/'assignments']:d.mkdir(exist_ok=True)
rows={r['case']:r for r in csv.DictReader((root/'data/Results.csv').open())}
refs=json.load((root/'four/reference.json').open())
def labels(case,old=False):
 with zipfile.ZipFile(root/('four' if old else 'data')/'Plans.zip') as z:raw=lzma.decompress(z.read(case+'.xz'))
 if not old:assert hashlib.sha256(raw).hexdigest()==rows[case]['sha256']
 return np.frombuffer(raw,'<u2')
def prep(s,assignment=labels):
 fips=refs[s][0][0][:2]
 cases=[k for k in rows if k[:2]==s]
 with zipfile.ZipFile('raw/'+fips+'.zip') as z:
  tbl=z.read(next(a for a in z.namelist() if a.endswith('.dbf')))
  n,h,b=struct.unpack_from('<IHH',tbl,4);col={};off=1
  for pos in range(32,h-1,32):
   key=tbl[pos:pos+11].strip(b'\0').decode();size=tbl[pos+16]
   if key in ('GEOID20','POP20','ALAND20'):col[key]=np.ndarray((n,),dtype=f'S{size}',buffer=tbl,offset=h+off,strides=(b,)).copy()
   off+=size
  ids=col['GEOID20'];order=ids.argsort();ix=order.argsort();ids=ids[order]
  assert len(set(ids))==n and ids.dtype.itemsize==15
  pop=col['POP20'][order].astype('int64');land=col['ALAND20'][order].astype('int64')
  names,counties=np.unique(ids.astype('S5'),return_inverse=True)
  assert names.astype(str).tolist()==refs[s][0] and np.array_equal(np.bincount(counties,weights=pop),refs[s][1])
  if Path('../portfolio/RDH-adjacency.zip').exists():
   with zipfile.ZipFile('../portfolio/RDH-adjacency.zip') as a:
    old=np.frombuffer(lzma.decompress(a.read(s.lower()+'.ids.xz')),'<u8').cumsum()
    assert np.array_equal(ids.astype('uint64'),old)
  plans=[assignment(k) for k in cases]+[counties]
  if s=='TX':plans.append(labels('TX_SH',True))
  np.savez(cache/(s+'.npz'),ids=ids,pop=pop,land=land,counties=counties)
  with open(cache/(s+'.tmp'),'wb') as f:
   p=subprocess.Popen(['./rings'],stdin=subprocess.PIPE,stdout=f)
   p.stdin.write(struct.pack('<ii',n,len(plans)))
   for x in plans:p.stdin.write(x[ix].astype('<i4').tobytes())
   with z.open(next(a for a in z.namelist() if a.endswith('.shp'))) as shp:shutil.copyfileobj(shp,p.stdin,1<<20)
   p.stdin.close();assert p.wait()==0
  (cache/(s+'.tmp')).replace(cache/(s+'.bin'))
 print(s,n,flush=True)
if __name__=='__main__':
 for s in sys.argv[1:] or sorted(refs):
  if not (cache/(s+'.bin')).exists():
   try:prep(s)
   except Exception as e:
    raise RuntimeError(s) from e
