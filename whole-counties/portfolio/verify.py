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
