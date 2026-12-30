"""Search for separators by expanding boundaries of forced split components."""
import networkx as nx
from time import perf_counter as clock
def blocked(m,W):
 # Enumerate partitions of W, testing necessary connectivity in the quotient
 # where each outside component is a source of divisible population.
 H,P,L,U=m.H,m.P,m.L,m.U
 rem=set(H)-W;pop=[];touch={a:set() for a in W}
 while rem:
  todo=[rem.pop()];w=0
  for v in todo:
   w+=P[v]
   for b in H[v]:
    if b in rem:rem.remove(b);todo.append(b)
    elif b in W:touch[b].add(len(pop))
  pop.append(w)
 if len(pop)<3:return False
 adj={a:{b for b in W if b in H[a] or touch[a]&touch[b]} for a in W}
 order=sorted(W,key=lambda a:(-P[a],a))
 rows=[]
 def feasible(i):
  if i<len(W):
   a=order[i]
   for j,(A,p,T) in enumerate(rows):
    if p+P[a]>U:continue
    rows[j]=A|{a},p+P[a],T|touch[a]
    if feasible(i+1):return True
    rows[j]=A,p,T
   if len(rows)<m.k:
    rows.append(({a},P[a],touch[a]))
    if feasible(i+1):return True
    rows.pop()
   return False
  lo=pop.copy();hi=pop.copy()
  for A,p,T in rows:
   if len(A)>1:
    q=[min(A)];left=A-set(q)
    for a in q:
     b=left&adj[a];left-=b;q.extend(b)
    if left:return False
   if not T and p<L:return False
   for b in T:lo[b]-=U-p
   if len(T)==1:hi[next(iter(T))]-=max(0,L-p)
  start=stop=len(rows)
  for x,y in zip(lo,hi):
   a=max(0,(x+U-1)//U);b=y//L
   if a>b:return False
   start+=a;stop+=b
  return start<=m.k<=stop
 return not feasible(0)

def separators(m,cuts,end):
 H=m.H
 used=set().union(*cuts)
 required={a for a in H if m.P[a]>m.U}
 seen=set()
 for C in sorted(nx.connected_components(H.subgraph(required)),key=lambda C:(len(C),min(C))):
  B=frozenset(nx.node_boundary(H,C))
  if not B or B&used or len(B)>7:continue
  Q=[B]
  for W in Q:
   if clock()>end:return
   if W in seen:continue
   seen.add(W)
   if blocked(m,W):yield set(W);return
   if len(W)<7:
    for b in sorted(nx.node_boundary(H,W)-used,key=lambda b:(-m.P[b],b)):Q.append(W|{b})
