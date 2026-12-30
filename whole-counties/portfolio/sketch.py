from dedicated import array
import ctypes as ct
from pathlib import Path
import networkx as nx
search=ct.CDLL(str(Path('reservoir.so').resolve())).search
search.restype=ct.c_longlong
def sketch(m,S,ms,mode=0,order=0):
 F=list(m.P);n=len(F)
 if n>128:return None,0
 if order==1:F.sort(key=lambda a:-m.P[a])
 if order==2:F.sort(key=lambda a:m.P[a])
 if order==3:F.reverse()
 labels=array([-1]*n)
 count=search(n,m.L,m.U,array([m.P[a] for a in F]),array([int(b in m.H[a]) for a in F for b in F]),array([int(a in S) for a in F]),mode,ms,labels)
 if count<=0:return None,count
 cc=list(nx.connected_components(m.H.subgraph(S)));rows=[]
 for j in range(max(labels)+1):
  A=frozenset(a for a,b in zip(F,labels) if b==j)
  T=nx.node_boundary(m.H,A)
  rows.append((A,frozenset().union(*(c for c in cc if c&T))))
 return rows,count
