"""Exact feasibility on a restricted district neighborhood. A miss proves nothing globally."""
from time import perf_counter as clock
import networkx as nx
from collections import defaultdict
from heapq import heappop,heappush
_env=None
intensive=False
def environment():
 global _env
 if _env is None:
  import gurobipy as gp
  _env=gp.Env(empty=True);_env.setParam('OutputFlag',0);_env.setParam('Threads',1);_env.start()
 return _env

def repair(H,p,labels,k,L,U,seconds=.38):
 if intensive:seconds*=2
 start=clock();stop=start+seconds
 parts=[set() for _ in range(k)]
 for i,d in enumerate(labels):parts[d].add(i)
 bad=[d for d,V in enumerate(parts) if not L<=sum(p[i] for i in V)<=U]
 if not bad or len(bad)>5 or any(not v for v in parts):return False
 adj=[set() for _ in parts]
 for i,j in H.edges:
  a,b=labels[i],labels[j]
  if a!=b:adj[a].add(b);adj[b].add(a)
 # Keep other districts unchanged. Expand outwards from population violations.
 region=set(bad)
 for radius in range(1,7 if intensive else 5):
  new=set.union(*(adj[d] for d in region))-region
  if not new and radius>1:break
  region.update(new)
  if len(region)>35 or clock()>=stop:break
  nodes=sorted(set.union(*(parts[d] for d in region)))
  if len(nodes)>380:break
  # One protected root per district, preferring large indivisible vertices.
  roots={d:max(parts[d],key=lambda i:(p[i],-i)) for d in sorted(region)}
  sub=H.subgraph(nodes)
  ans=assign(sub,p,roots,labels,L,U,min(stop,clock()+(.12 if intensive else .07)*radius))
  if ans:
   for i,d in ans.items():labels[i]=d
   print('REPAIR success',len(bad),radius,len(region),len(nodes),round(clock()-start,4),flush=True)
   return True
 print('REPAIR miss',len(bad),round(clock()-start,4),flush=True)
 return False

def assign(H,p,roots,labels,L,U,stop):
 import gurobipy as gp
 # Domains include only vertices reachable from the root under the population cap.
 options=defaultdict(list);domains={};fixed=set(roots.values())
 for d,a in roots.items():
  dist={a:p[a]};queue=[(p[a],a)]
  while queue:
   v,i=heappop(queue)
   if dist[i]!=v:continue
   for j in H[i]:
    if j not in fixed and v+p[j]<dist.get(j,U+1):
     dist[j]=v+p[j];heappush(queue,(v+p[j],j))
  if sum(p[i] for i in dist)<L:return
  domains[d]=list(dist)
  for i in dist:options[i].append(d)
 if len(options)!=len(H) or sum(map(len,domains.values()))>3200:return
 with gp.Model(env=environment()) as m:
  x={(i,d):m.addVar(vtype='B',obj=int(labels[i]!=d)) for i in H for d in options[i]}
  for i in H:m.addConstr(gp.quicksum(x[i,d] for d in options[i])==1)
  for d,V in domains.items():
   mass=gp.quicksum(p[i]*x[i,d] for i in V)
   m.addConstr(mass>=L);m.addConstr(mass<=U)
   for i in V:
    if i!=roots[d]:m.addConstr(x[i,d]<=gp.quicksum(x[j,d] for j in H[i] if (j,d) in x))
  # Separate disconnected assignments, never accept a disconnected incumbent.
  m.Params.SolutionLimit=1
  while clock()<stop:
   m.Params.TimeLimit=max(0,stop-clock());m.optimize()
   if not m.SolCount:return
   sol={i:d for (i,d),v in x.items() if v.X>.5}
   if len(sol)!=len(H):return
   ok=True
   for d,V in domains.items():
    A={i for i in V if sol[i]==d}
    if roots[d] not in A or not L<=sum(p[i] for i in A)<=U:return
    for C in nx.connected_components(H.subgraph(A)):
     if roots[d] in C:continue
     ok=False
     N={j for i in C for j in H[i] if j not in C and (j,d) in x}
     out=gp.quicksum(x[j,d] for j in N)
     for i in C:m.addConstr(x[i,d]<=out)
   if ok:return sol

def block_repair(G,c,p,x,S,k,L,U):
 """Try exact subset sums on removable boundary leaves. Freeze whole counties."""
 D=[[] for _ in range(k)];w=[0]*k
 for i,a in enumerate(x):D[a].append(i);w[a]+=p[i]
 bad=[a for a in range(k) if not L<=w[a]<=U]
 if not bad or len(bad)>5:return
 def move(a,b):
  low=max(w[a]-U,L-w[b],1);high=min(w[a]-L,U-w[b])
  if low>high:return False
  edge={i for i in D[a] if c[i] in S and 0<p[i]<=high and any(x[j]==b for j in G[i])}
  if not edge:return False
  # Grow a spanning tree prioritizing interior vertices. Any subset of leaves
  # can move simultaneously while the donor stays connected.
  root=next((i for i in D[a] if i not in edge),D[a][0])
  seen={root};interior=[root];rim=[];edge.discard(root)
  while interior or rim:
   i=(interior or rim).pop()
   for j in G[i]:
    if x[j]==a and j not in seen:
     seen.add(j);edge.discard(i)
     (rim if j in edge else interior).append(j)
  if len(seen)!=len(D[a]):return False
  reach=1;hist=[];mask=(1<<(high+1))-1
  for i in sorted(edge):
   hist.append((i,reach));reach|=(reach<<p[i])&mask
   if reach>>low:break
  if not reach>>low:return False
  mass=reach.bit_length()-1
  for i,prev in reversed(hist):
   if not (prev>>mass)&1:
    x[i]=b;D[a].remove(i);D[b].append(i)
    w[a]-=p[i];w[b]+=p[i];mass-=p[i]
  assert mass==0 and L<=w[a]<=U and L<=w[b]<=U
  return True
 for a in bad:
  if L<=w[a]<=U:continue
  nbr=sorted({x[j] for i in D[a] for j in G[i] if a!=x[j]})
  if not any(move(a,b) if w[a]>U else move(b,a) for b in nbr):return
 return x
