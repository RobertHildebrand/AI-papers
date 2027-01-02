"""Run after build.py MD and compiling rings. The seed is the paired MD_CD start."""
import render as r
from build import *
from matplotlib.patches import PathPatch
from matplotlib import pyplot as plt
from tempfile import TemporaryDirectory
a=np.load('cache/MD.npz')
seed=lzma.decompress((root/'data/MD_CD-start.xz').read_bytes())
assert hashlib.sha256(seed).hexdigest()==next(t for t in csv.DictReader(open(root/'data/Frozen-140.csv')) if t['case']=='MD_CD')['seed_sha256']
x=np.frombuffer(seed,'<u2');y=labels('MD_CD');county=a['counties']
with TemporaryDirectory() as folder:
 r.cache=Path(folder)
 with zipfile.ZipFile('raw/24.zip') as z:
  tbl=z.read(next(q for q in z.namelist() if q.endswith('.dbf')))
  n,h,b=struct.unpack_from('<IHH',tbl,4);off=1
  for pos in range(32,h-1,32):
   if tbl[pos:pos+11].strip(b'\0')==b'GEOID20':break
   off+=tbl[pos+16]
  ids=np.ndarray((n,),dtype='S15',buffer=tbl,offset=h+off,strides=(b,))
  ix=ids.argsort().argsort();assert np.array_equal(a['ids'][ix],ids)
  shutil.copy('cache/MD.npz',folder)
  with open(r.cache/'MD.bin','wb') as f:
   p=subprocess.Popen(['./rings'],stdin=subprocess.PIPE,stdout=f)
   p.stdin.write(struct.pack('<ii',n,4))
   for v in [x,y,y,county]:p.stdin.write(v[ix].astype('<i4').tobytes())
   with z.open(next(t for t in z.namelist() if t.endswith('.shp'))) as shp:shutil.copyfileobj(shp,p.stdin,1<<20)
   p.stdin.close();assert p.wait()==0
 r.rows={k:{'k':8} for k in ['MD_A','MD_B','MD_C']}
 maps=r.readrings('MD')
cs=maps['county'];fips=refs['MD'][0]
ink='#18384b';teal='#137e80';orange='#cd5a24';grey='#e1e9ec'
for zoom in [False,True]:
 fig,axs=plt.subplots(1,2,figsize=(7.2,3.15 if zoom else 2.57))
 fig.subplots_adjust(0,0,1,1,wspace=.045)
 for j,ax in enumerate(axs):
  ax.set_aspect('equal');ax.axis('off')
  if not zoom:
   ax.set(xlim=(1391,1809),ylim=(1825,2120))
   for i,p in enumerate(cs):
    d=len(np.unique([x,y][j][county==i]))
    ax.add_patch(PathPatch(p,facecolor={1:grey,2:teal,4:orange}[d],edgecolor='#546e7b',lw=.38))
   for name,point,xy in [('Baltimore County',(1634,2005),(1650,2064)),('Anne Arundel',(1650,1944),(1725,1862)),('Montgomery',(1600,1954),(1500,1912)),("Prince George’s",(1637,1916),(1537,1851))]:
    ax.annotate(name,point,xy,bbox=dict(boxstyle='round,pad=.08',fc='white',alpha=.89,ec='none'),fontsize=8.5,color=ink,ha='center',va='center',arrowprops=dict(arrowstyle='-',color=ink,lw=.7,shrinkB=0))
    value=(4 if name=='Baltimore County' else 1 if name=='Anne Arundel' else 2) if j else 2
    ax.text(*point,str(value),size=7.5,weight='bold',ha='center',va='center',color=ink,bbox=dict(boxstyle='circle,pad=.15',fc='white',ec=ink,lw=.35))
   ax.text(1397,2104,['A   Minimize splits','B   Keep the most counties whole'][j],size=10.5,weight='bold',color=ink)
  else:
   ax.set(xlim=(1609,1682),ylim=(1963,2029))
   clip=PathPatch(cs[2],fc='none',ec=ink,lw=1,zorder=5);ax.add_patch(clip)
   colors=['#226e91','#eda640','#36897c','#ac5361']
   for t,i in enumerate([[1,2],[0,1,2,3]][j]):
    ax.add_patch(PathPatch(maps[['MD_A','MD_B'][j]][i],fc=colors[t],ec='white',lw=.7,clip_path=clip))
    q=[[(1634,1988),(1628,2004)],[(1628,2004),(1649,1996),(1632,1979),(1661,1975)]][j][t]
    assert maps[['MD_A','MD_B'][j]][i].contains_point(q)
    ax.text(*q,str(i+1),weight='bold',ha='center',va='center',fontsize=9,color=ink,bbox=dict(boxstyle='circle,pad=.18',fc='white',ec='none'))
   ax.add_patch(PathPatch(cs[-1],fc='#e7ebed',ec=ink,lw=.65))
   ax.text(1644.7,1978,'Baltimore\nCity',ha='center',va='center',color=ink,size=8)
   ax.text(1612,2026,['A    Two districts','B    Four districts'][j],weight='bold',color=ink,fontsize=10)
 fig.savefig(root/('baltimore.png' if zoom else 'maryland.png'),dpi=350)
