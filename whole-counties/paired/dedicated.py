"""County separator relaxation plus connected tree search."""
import ctypes as ct
from time import perf_counter as clock
from itertools import combinations
from functools import lru_cache
from pathlib import Path
import networkx as nx
kernel=ct.CDLL(str(Path('tree.so').resolve())).improve
def array(seq):
 return (ct.c_int*len(seq))(*seq)

def impossible(H,P,k,L,U,W):
 # Relax every component of H-W to a reservoir of divisible population.
 rem=set(H)-set(W);m=[];touch={a:set() for a in W}
 while rem:
  todo=[rem.pop()];s=0
  for v in todo:
   s+=P[v]
   for x in H[v]:
    if x in rem:rem.remove(x);todo.append(x)
    elif x in touch:touch[x].add(len(m))
  m.append(s)
 groups=[]
 def possible(i):
  if i<len(W):
   a=W[i]
   for j,(s,N) in enumerate(groups):
    if s+P[a]<=U:
     groups[j]=(s+P[a],N|touch[a])
     if possible(i+1):return True
     groups[j]=(s,N)
   if len(groups)<k and P[a]<=U:
    groups.append((P[a],touch[a]))
    if possible(i+1):return True
    groups.pop()
   return False
  lo=m.copy();hi=m.copy()
  for s,N in groups:
   if not N and s<L:return False
   for j in N:lo[j]-=U-s
   if len(N)==1:hi[next(iter(N))]-=max(0,L-s)
  lower=upper=len(groups)
  for x,y in zip(lo,hi):
   a=max(0,(x+U-1)//U);b=y//L
   if a>b:return False
   lower+=a;upper+=b
  return lower<=k<=upper
 return not possible(0)

def conflicts(H,P,k,L,U,end):
 cuts=[];forced=set()
 for a in H:
  if impossible(H,P,k,L,U,[a]):cuts.append({a});forced.add(a)
 def test(S):
  if S&forced or len(S)>8 or any(c<=S for c in cuts):return
  W=sorted(S,key=lambda a:-P[a])
  if not impossible(H,P,k,L,U,W):return
  for a in W.copy():
   if clock()>end:break
   t=[b for b in W if b!=a]
   if impossible(H,P,k,L,U,t):W=t
  cuts.append(set(W))
 for a in sorted(H,key=lambda a:-P[a]):
  if clock()>end:break
  if a in forced:continue
  test({a}|H[a])
  # All possible exits of a whole-county district rooted here.
  dist={a:P[a]};queue=[a];S={a}
  for v in queue:
   for b in H[v]:
    S.add(b);w=dist[v]+P[b]
    if w<dist.get(b,U+1):queue.append(b);dist[b]=w
   if len(S)>8:break
  test(S)
 for size in (2,3,4):
  for a in H:
   if a in forced:continue
   for t in combinations(sorted(H[a]-forced),size-1):
    if clock()>end:return cuts
    if size>2 or a<t[0]:test({a,*t})
 return cuts

def cover(cuts):
 # Branch on a smallest unhit constraint. Disjoint packing is a safe fallback.
 @lru_cache(None)
 def dp(rows):
  if not rows:return 0
  if dp.cache_info().misses>5000:
   used=set();b=0
   for t in rows:
    if used.isdisjoint(t):used.update(t);b+=1
   return b
  return 1+min(dp(tuple(t for t in rows if i not in t)) for i in rows[0])
 return dp(tuple(sorted((tuple(sorted(x)) for x in cuts),key=lambda t:(len(t),t))))

def solve(G,I,p,k,L,U,seed,record,deadline,d):
 F=sorted(set(i[:5] for i in I));n=len(I);nc=len(F)
 ids={f:i for i,f in enumerate(F)};c=[ids[z[:5]] for z in I]
 H={a:set() for a in range(nc)};P=[0]*nc;edges=[]
 for a,v in zip(c,p):P[a]+=v
 for i,j in G.edges:
  edges.extend((i,j))
  if c[i]!=c[j]:H[c[i]].add(c[j]);H[c[j]].add(c[i])
 cuts=conflicts(H,P,k,L,U,min(deadline-.5,clock()+.55))
 goal=nc-cover(cuts)
 record('reservoir',ub=goal,cuts=[[F[i] for i in sorted(x)] for x in cuts])
 if max(p)>U:
  record('oversize',oversize=max(p));return
 if d['lb']==goal:return
 labels=array([-1]*n)
 for a,A in enumerate(seed or []):
  for i in A:labels[i]=a
 args=(n,k,nc,L,U,len(edges)//2,array(p),array(c),array(edges),labels)
 stats=array([0,0])
 for j,seconds in enumerate([.15,.6,2,4,1e6]):
  ms=int(1000*min(seconds,deadline-clock()-.25))
  if ms<=0:break
  value=kernel(*args,goal,314+j,ms,stats)
  plan=None
  if value>d['lb']:
   plan=[[] for _ in range(k)]
   for i,a in enumerate(labels):plan[a].append(i)
  record('trees',plan=plan,trials=stats[0],gains=stats[1])
  assert d['lb']==value
  if value==goal:return
