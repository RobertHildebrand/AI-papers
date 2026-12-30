from functools import lru_cache
import networkx as nx
from time import perf_counter as clock
def sketch(m,S,limit=50000):
 code={int(a[2:]):a for a in m.P}
 p={i:m.P[a] for i,a in code.items()};L=m.L;U=m.U;g={i:{int(b[2:]) for b in m.H[a]} for i,a in code.items()}
 S={int(a[2:]) for a in S}
 def parts(nodes):
  nodes=set(nodes)
  while nodes:
   Q=[min(nodes)];nodes.remove(Q[0])
   for i in Q:
    b=g[i]&nodes;Q.extend(b);nodes-=b
   yield set(Q)
 comp={j:c for c in parts(S) for j in c}
 reps={j:min(c) for j,c in comp.items()}
 def groups(start,W):
  def visit(A,b,rem,N,closed):
   if rem<=U-L or sum(p[i] for i in b)>=rem-(U-L):yield frozenset(A),frozenset(b),U-rem
   while N:
    i=N.pop();closed.add(i)
    if p[i]>rem:continue
    new=A|{i};nb=b|(g[i]&S)
    for j in list(nb-b):nb.update(comp[j])
    extra=g[i].copy()
    for j in nb-b:extra.update(g[j])
    yield from visit(new,nb,rem-p[i],N|((extra&W)-closed),closed.copy())
  yield from visit(set(),set(),U,{start},set())
 order=[71,105,117,9,101,127,115,81,97,111,21,85,87,61,15,51,55,49,27,43,93,69,119,53,17,83,33,5,73,1,109,19,89,35,107]
 order+=sorted(g)
 @lru_cache(3000)
 def moves(i,w):return list(groups(i,w))
 n=0
 @lru_cache(50000)
 def go(w,dem):
  nonlocal n
  n+=1
  if n>limit:return
  comps=list(parts(w|S))
  for mask in range(1,1<<len(comps)):
   c=set().union(*(x for k,x in enumerate(comps) if mask>>k&1))
   lo=hi=sum(p[j] for j in c)
   for B,v in dem:
    if B.isdisjoint(c):continue
    lo-=U-v
    if B<=c:hi-=max(L-v,0)
   if hi<0 or (lo+U-1)//U>hi//L:return
  if not w:return []
  i=next(i for i in order if i in w)
  for A,B,v in moves(i,w):
   if n>limit:return
   d=dem+((frozenset(reps[j] for j in B),v),) if B else dem
   r=go(w-A,d)
   if r is not None:return [(A,B)]+r
 r=go(frozenset(g)-S,())
 moves.cache_clear();go.cache_clear()
 return r and [(frozenset(map(code.get,A)),frozenset(map(code.get,B))) for A,B in r],n
