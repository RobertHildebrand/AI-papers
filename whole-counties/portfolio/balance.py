import ctypes as ct
from dedicated import array
from pathlib import Path
import networkx as nx
bal=ct.CDLL(str(Path('anneal.so').resolve())).balance
def solve(M,S,rng,ms,region=None,q=None,init=None,blocks=None,hybrid=None):
 if region is None:region=list(M.G)
 if q is None:q=M.k
 A=set(region);groups=[]
 for f,V in M.V.items():
  U=A.intersection(V)
  if not U:continue
  if f in S:groups.extend([[i] for i in sorted(U)])
  else:groups.extend([sorted(t) for t in nx.connected_components(M.G.subgraph(U))])
 if blocks is not None:groups=blocks
 n=len(groups);idx={i:b for b,V in enumerate(groups) for i in V}
 w=[sum(M.p[j] for j in V) for V in groups]
 if n<q or max(w)>M.U:return None,-1
 E=sorted({(idx[i],idx[j]) for i in region for j in M.G[i] if j in A and idx[i]<idx[j] and w[idx[i]]+w[idx[j]]<=M.U})
 H=nx.Graph();H.add_nodes_from(range(n));H.add_edges_from(E)
 parts=list(nx.connected_components(H))
 counts=[max(1,(sum(w[i] for i in t)+M.U-1)//M.U) for t in parts]
 high=[sum(w[i] for i in t)//M.L for t in parts]
 if sum(counts)>q or sum(high)<q or any(a>b for a,b in zip(counts,high)):return None,-2
 while sum(counts)<q:counts[rng.choice([a for a,x in enumerate(counts) if x<high[a]])]+=1
 D=[];residual=0
 for t,k in sorted(zip(parts,counts),key=lambda z:z[1]):
  T=sorted(t)
  if k==1:D.append([i for a in T for i in groups[a]]);continue
  m={v:j for j,v in enumerate(T)};e=[m[b] for edge in H.subgraph(t).edges for b in edge]
  labels=array([-1]*len(t))
  if init and len(parts)==1:
   for d,V in enumerate(init):
    for v in V:labels[idx[v]]=d
  z=bal(len(t),k,M.L,M.U,len(e)//2,array([w[a] for a in T]),array(e),labels,rng.randrange(1<<30),ms)
  if z and hybrid is not None and 0<z<=5 and min(labels)>=0:
   from repair import repair
   if repair(nx.relabel_nodes(H.subgraph(T),m),[w[a] for a in T],labels,k,M.L,M.U):
    hybrid.append('mip');z=0
   else:
    residual+=z;z=0
  if z:return None,z
  R=[[] for _ in range(k)]
  for a,b in zip(T,labels):R[b].extend(groups[a])
  D+=R
 return D,residual
