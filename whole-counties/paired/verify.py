"""Independently check exported unsigned short labels by union-find on every block edge."""
from graph import *
def verify(G,I,p,x,k,L,U):
 assert len(x)==len(I)==len(p)==len(G) and set(x)==set(range(k))
 parent=list(range(len(x)))
 def root(i):
  while i!=parent[i]:
   parent[i]=parent[parent[i]];i=parent[i]
  return i
 cc=len(x)
 for i,j in G.edges:
  if x[i]==x[j]:
   a,b=root(i),root(j)
   if a!=b:parent[a]=b;cc-=1
 assert cc==k
 w=[0]*k;seen={};split=set()
 for i,d in enumerate(x):
  w[d]+=p[i];c=I[i][:5]
  if seen.setdefault(c,d)!=d:split.add(c)
 assert min(w)>=L and max(w)<=U
 return dict(whole=len(seen)-len(split),min_pop=min(w),max_pop=max(w),districts=cc,split=sorted(split))
def replay(i):
 r=cases[i];s=r['state'].lower();name=r['state']+'_'+r['type']
 d=json.load(open('results/'+name+'.json'));G,I,p,_,_,_,data=load(s)
 assert data==d['graph'] and d['index']==i
 k,L,U=[int(r[a]) for a in ['k','L','U']]
 import math
 h=.005 if name.endswith('CD') else .05
 assert L==math.ceil((1-h)*(sum(p)/k)) and U==math.floor((1+h)*(sum(p)/k))
 for tag,field in [('','best'),('-solver','solver')]:
  if d[field]<0:continue
  fn='results/'+name+tag+'.xz'
  raw=lzma.open(fn).read();x=array.array('H',raw)
  v=verify(G,I,p,x,k,L,U);assert v['whole']==d[field]<=d['upper']
  v['sha']=hashlib.sha256(raw).hexdigest();d[field+'_check']=v
 d['verified']=True
 Path('results/'+name+'.json').write_text(json.dumps(d))
 print('VERIFIED',name,d['solver'],d['best'],d['upper'])
if __name__=='__main__':replay(int(sys.argv[1]))
