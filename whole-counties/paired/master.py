"""Necessary split sets and conditional decompositions. All weights are integers."""
from itertools import combinations
from heapq import heappop,heappush
import networkx as nx
from collections import defaultdict

class Master:
 def __init__(self,G,I,p,k,L,U):
  self.G,self.p,self.k,self.L,self.U=G,p,k,L,U
  self.c=[z[:5] for z in I]; self.V=defaultdict(list)
  for i,a in enumerate(self.c):self.V[a].append(i)
  self.P={a:sum(p[i] for i in v) for a,v in self.V.items()}
  self.H=H=nx.Graph();H.add_nodes_from(self.P)
  self.entry={}
  for i,j in G.edges:
   a,b=self.c[i],self.c[j]
   if a==b:continue
   H.add_edge(a,b)
   for u,v,w in [(a,b,p[j]),(b,a,p[i])]:
    self.entry[u,v]=min(w,self.entry.get((u,v),w))
 def paths(self):
  G,p,c,H,P=self.G,self.p,self.c,self.H,self.P
  # Singletons and two-county separators around components of small mass.
  for size in (1,2):
   for C in combinations(H,size):
    if any(P[a]>self.U for a in C):continue
    deficit=size*self.U-sum(P[a] for a in C)
    if deficit>=self.L:continue
    R=set(H)-set(C);side=set()
    while R:
     z=[R.pop()];w=0
     for a in z:
      w+=P[a]
      for b in H[a]:
       if b in R:R.remove(b);z.append(b)
     if w<self.L:side.update(z)
    w=sum(P[a] for a in side)
    if not deficit<w<self.L:continue
    Q=[];dist={};end=set()
    for a in C:
     for i in self.V[a]:
      for j in G[i]:
       if c[j] in C:continue
       if c[j] in side:
        if i not in dist:dist[i]=p[i];heappush(Q,(p[i],i))
       else:end.add(i)
    D=sum(p)+1
    while Q:
     d,i=heappop(Q)
     if d!=dist[i]:continue
     if i in end:D=d;break
     for j in G[i]:
      if c[j] in C and d+p[j]<dist.get(j,D):
       dist[j]=d+p[j];heappush(Q,(d+p[j],j))
    h=min(w-deficit,self.L-w,D)
    if h>0:yield [list(C),sorted(side),None if D>sum(p) else D,h]
 def conditional(self,S,limit=6000):
  # Every remaining whole county unable to reach a split VTD must
  # belong to a district made exclusively of whole counties.
  H,P,L,U=self.H,self.P,self.L,self.U
  count=0;memo=set()
  class Budget(Exception):pass
  def tick():
   nonlocal count
   count+=1
   if count>limit:raise Budget
  def rec(R,k):
   tick()
   if (R,k) in memo:return None
   if not R:return [] if k==0 else None
   if k<=0:return None
   lo=hi=0;left=set(R)
   while left:
    z=[left.pop()];w=0
    for a in z:
     w+=P[a]
     for b in H[a]:
      if b in left:left.remove(b);z.append(b)
    low=max(1,(w+U-1)//U);high=w//L
    if low>high:return None
    lo+=low;hi+=high
   if not lo<=k<=hi:return None
   Q=[];dist={}
   for b in S:
    for a in H[b]:
     if a in R and a not in S:
      d=P[a]+self.entry[a,b]
      if d<=U and d<dist.get(a,U+1):dist[a]=d;heappush(Q,(d,a))
   while Q:
    d,a=heappop(Q)
    if d!=dist[a]:continue
    for b in H[a]:
     if b in R and b not in S and d+P[b]<dist.get(b,U+1):
      dist[b]=d+P[b];heappush(Q,(dist[b],b))
   forced=R-S-dist.keys()
   if not forced:return []
   a=min(forced,key=lambda x:(sum(b in R and b not in S and P[b]+P[x]<=U for b in H[x]),-P[x],x))
   def grow(A,front,off,w):
    tick()
    if w>=L:
     t=rec(R-A,k-1)
     if t is not None:return [sorted(A)]+t
    while front:
     b=min(front);front.remove(b)
     if w+P[b]<=U:
      B=A|{b}
      t=grow(B,front|((set(H[b])&R)-S-B-off),off.copy(),w+P[b])
      if t is not None:return t
     off.add(b)
    return None
   t=grow({a},(set(H[a])&R)-S,set(),P[a])
   if t is None:memo.add((R,k))
   return t
  try:
   t=rec(frozenset(H),self.k)
   return ('reject' if t is None else 'open',t,count)
  except Budget:return ('unknown',None,count)

def candidates(F,cuts,budget):
 # All sets of exactly budget allowed splits. Any smaller solution can
 # be padded. Hit an unmet row first, using exclusions to avoid duplicates.
 def visit(S,free):
  n=budget-len(S)
  if n<0 or n>len(free):return
  row=next((t for t in cuts if not S&t),None)
  if row is None:
   for q in combinations(sorted(free),n):yield S|set(q)
  elif n:
   for a in sorted(row&free):
    free=free-{a}
    yield from visit(S|{a},free)
 req={next(iter(t)) for t in cuts if len(t)==1}
 yield from visit(req,set(F)-req)

def quotient(M,S):
 # Contract even disconnected whole counties for a relaxation.
 owner={};p=[];B=[]
 for a,v in M.V.items():
  for A in ([[i] for i in v] if a in S else [v]):
   for i in A:owner[i]=len(B)
   B.append(A);p.append(sum(M.p[i] for i in A))
 H=nx.Graph();H.add_nodes_from(range(len(B)))
 for i,j in M.G.edges:
  a,b=owner[i],owner[j]
  if a!=b and p[a]+p[b]<=M.U:H.add_edge(a,b)
 return H,p,B

def screen(M,S):
 H,p,B=quotient(M,S);L,U=M.L,M.U
 lo=hi=0
 for A in nx.connected_components(H):
  w=sum(p[i] for i in A);l=max(1,(w+U-1)//U);h=w//L
  if l>h:return ['component',min(A)]
  lo+=l;hi+=h
 if not lo<=M.k<=hi:return ['count']
 # No connected district rooted here can contain mass outside this ball.
 # Stop a ball once enough population is reachable (necessary only).
 roots=sorted(H,key=lambda i:(-p[i],i))
 for i in roots[:min(300,len(roots))]:
  Q=[(p[i],i)];seen={i:p[i]};w=0
  while Q and w<L:
   d,j=heappop(Q)
   if seen[j]!=d:continue
   w+=p[j]
   for b in H[j]:
    if d+p[b]<seen.get(b,U+1):
     seen[b]=d+p[b];heappush(Q,(d+p[b],b))
  if w<L:return ['radius',i,w]
 # Removing a single contracted vertex strands residual mass in each branch.
 for a in sorted(nx.articulation_points(H))[:100]:
  if len(H)>8000 and p[a]<L//4:continue
  # Only components of the original component of a contribute.
  done={a};need=p[a]
  for v in H[a]:
   if v in done:continue
   done.add(v);Q=[v];w=0
   for j in Q:
    w+=p[j]
    for b in H[j]:
     if b not in done:done.add(b);Q.append(b)
   need+=max(0,w-w//L*U)
   if need>U:return ['articulation',a,need]
 return None
