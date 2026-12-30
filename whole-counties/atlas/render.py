from build import *
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.path import Path as MP
from matplotlib.patches import PathPatch
from pyproj import Transformer
import networkx as nx
from PIL import Image
states=dict(zip(sorted(refs),'Alaska|Alabama|Arkansas|Arizona|California|Colorado|Connecticut|Delaware|Florida|Georgia|Iowa|Idaho|Illinois|Indiana|Kansas|Kentucky|Louisiana|Massachusetts|Maryland|Maine|Michigan|Minnesota|Missouri|Mississippi|Montana|North Carolina|North Dakota|Nebraska|New Hampshire|New Jersey|New Mexico|Nevada|New York|Ohio|Oklahoma|Oregon|Pennsylvania|Rhode Island|South Carolina|South Dakota|Tennessee|Texas|Utah|Virginia|Vermont|Washington|Wisconsin|West Virginia|Wyoming'.split('|')))
ch={'CD':'Congress','SS':'State Senate','SH':'State House'}
def chamber(c):return 'Legislature' if c=='NE_SS' else ch[c[3:]]
def readrings(s):
 a=np.load(cache/(s+'.npz'));n=len(refs[s][0])
 keys=[k for k in rows if k[:2]==s]+['county']+(['old'] if s=='TX' else [])
 xy=np.fromfile(cache/(s+'.bin'),'<i4');i=0
 tr=Transformer.from_crs(4269,3338 if s=='AK' else 5070,always_xy=True)
 data={}
 for k in keys:
  data[k]=[]
  for j in range(n if k=='county' else int(rows['TX_SH' if k=='old' else k]['k'])):
   rings=[]
   while xy[i]:
    m=xy[i];i+=1
    v=xy[i:i+2*m].reshape((-1,2))[:,::-1]*1e-6;i+=2*m
    if m>=3:rings.append(np.vstack((v,v[0])))
   i+=1
   pts=np.concatenate(rings)
   u=np.array(tr.transform(*pts.T)).T/1000
   assert np.isfinite(u).all()
   codes=np.full(len(u),MP.LINETO,np.uint8);b=np.cumsum(list(map(len,rings)))
   codes[np.r_[0,b[:-1]]]=MP.MOVETO;codes[b-1]=MP.CLOSEPOLY
   data[k].append(MP(u,codes))
 assert i==len(xy)
 return data
def colors(paths):
 # Match exact shared boundary segments. Extra point contacts are harmless.
 G=nx.Graph();G.add_nodes_from(range(len(paths)))
 seen={}
 for i,p in enumerate(paths):
  a=np.ascontiguousarray(p.vertices).view('complex128').ravel()
  for z in a:
   if z in seen and seen[z]!=i:G.add_edge(i,seen[z])
   else:seen[z]=i
 palette=['#247789','#ecac57','#886ca9','#78bdad','#dc7268','#4873a6','#a3b557','#e6a5bf','#705249','#193845','#cfd6ea','#ba8930']
 col=nx.coloring.greedy_color(G,strategy='saturation_largest_first')
 assert max(col.values())<len(palette)
 return [palette[col[i]] for i in G]
def paint(ax,paths,county,cols,box=None,thin=.37):
 ax.set_aspect('equal');ax.axis('off')
 for p,c in zip(paths,cols):ax.add_artist(PathPatch(p,fc=c,ec='none'))
 for p in county:ax.add_artist(PathPatch(p,fc='none',ec='#24364b',alpha=.50,lw=thin))
 for p in paths:ax.add_artist(PathPatch(p,fc='none',ec='white',lw=thin*2.15))
 if box is None:
  v=np.concatenate([p.vertices for p in paths]);x,y=v.min(0);w,h=np.ptp(v,axis=0);box=x-.015*w,x+1.015*w,y-.015*h,y+1.015*h
 ax.set(xlim=box[:2],ylim=box[2:])
def draw(k,data):
 r=rows[k];s=k[:2];fig=plt.figure(figsize=(10,8),dpi=160,facecolor='#fbfaf6')
 ax=fig.add_axes([.027,.118,.946,.711])
 paint(ax,data[k],data['county'],colors(data[k]))
 def t(x,y,z,n=10,c='#17354a',b=False,ha='left'):
  fig.text(x,y,z,fontsize=n,color=c,weight='bold' if b else 'normal',ha=ha)
 t(.042,.939,'COUNTY SPLITS    /    2020 CENSUS',10,'#247789',True)
 t(.04,.866,states[s]+'  ·  '+chamber(k),23,b=True)
 t(.96,.94,k.replace('_','  /  '),10,'#247789',True,'right')
 t(.96,.878,r['k']+' districts',14,ha='right')
 for y in [.842,.108]:fig.add_artist(plt.Line2D([.04,.96],[y,y],lw=.75,color='#cad4d4'))
 t(.04,.064,r['whole']+' of '+r['counties']+' counties whole',12,b=True)
 t(.40,.064,r['upper']+' total splits',12,b=True)
 t(.96,.064,'Proven optimum' if r['gap']=='0' else 'Optimum between '+r['lower']+' and '+r['upper'],12,'#247789',True,'right')
 t(.04,.024,'White district edges  ·  Dark county lines  ·  Colors repeat  ·  Water blocks included  ·  Census TIGER/Line & Redistricting Data Hub',8)
 f=out/'maps'/(k+'.png');fig.savefig(f);plt.close(fig)
 im=Image.open(f).convert('RGB').quantize(256,dither=Image.Dither.NONE);im.save(f,optimize=True)
if __name__=='__main__':
 for s in sys.argv[1:] or sorted(refs):
  data=readrings(s)
  for k in data:
   if k in rows:draw(k,data);print(k,flush=True)
