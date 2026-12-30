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

