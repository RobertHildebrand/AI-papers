from render import *
import gzip,collections
def records(name):return list(csv.DictReader((out/(name+'.csv')).open()))
with zipfile.ZipFile('raw/counties.zip') as z:
 t=z.read(next(n for n in z.namelist() if n.endswith('.dbf')))
 n,h,b=struct.unpack_from('<IHH',t,4)
 names={t[j+14:j+19].decode():t[j+119:j+219].strip().decode('latin1') for j in range(h,h+n*b,b)}
def pack(key,data):
 (out/'vectors'/(key+'.bin')).write_bytes(gzip.compress(json.dumps(data,separators=(',',':')).encode(),compresslevel=6,mtime=0))
def path(p):
 # Display coordinates in units of ten metres. Original blocks control all scores.
 v=p.vertices
 rings=np.split(v,np.flatnonzero(p.codes==MP.MOVETO)[1:])
 z=[]
 for r in rings:
  if len(r)>6:
   from shapely import LineString
   u=np.asarray(LineString(r).simplify(.035,preserve_topology=False).coords)
   if len(u)>3:r=u
  r=np.rint(r*[100,-100]).astype(int)
  z.append('M'+' '.join('%d,%d'%(x,y) for x,y in r[:-1])+'Z')
 return ''.join(z)
(out/'vectors').mkdir(exist_ok=True)
plans={r['case']:r for r in records('plans')};(out/'catalog.json').write_text(json.dumps(plans))
dr=collections.defaultdict(list);inc=collections.defaultdict(list)
for a in records('districts'):dr[a['case']].append(a)
for a in records('intersections'):inc[a['case']].append([a['county_fips'],int(a['district']),int(a['population']),int(a['blocks'])])
for s in sys.argv[1:] or sorted(refs):
 d=readrings(s)
 pack(s,[[j,names[j],path(p)] for j,p in zip(refs[s][0],d['county'])])
 for k in d:
  if k in plans:
   pack(k,dict(stats=dr[k],pieces=inc[k],paths=list(map(path,d[k])),colors=colors(d[k])))
 print(s,flush=True)
