from regions import *
from itertools import combinations
def portals(m,end):
 H,P,L,U=m.H,m.P,m.L,m.U
 for a in sorted(nx.articulation_points(H)):
  if P[a]<=U:continue
  F=max(nx.connected_components(H.subgraph(set(H)-{a})),key=len)
  roots=sorted(F.intersection(H[a]))
  if len(roots)!=2:continue
  if any(P[b]>U for b in roots):continue
  def grow(A):
   if len(seen)>1500 or clock()>end:raise TimeoutError
   if A in seen:return
   seen.add(A)
   yield A
   for b in sorted((nx.node_boundary(H,A)&F)-set(roots)):
    if sum(P[v] for v in A)+P[b]<=U:yield from grow(A|{b})
  seen=set();x,y=[list(grow(frozenset([b]))) for b in roots];pool=[]
  for i in x:
   for j in y:
    if clock()>end:raise TimeoutError
    if i&j:continue
    R=F-i-j;w=sum(P[v] for v in R);k=round(2*w/(L+U))
    if 0<k<m.k and k*L<=w<=k*U and nx.is_connected(H.subgraph(R)):
     pool.append((abs(w/k-(L+U)/2),sorted(i),sorted(j),R,k))
  yield from sorted(pool)
def via_separator(m,patterns,rng,end):
 try:pool=list(portals(m,end))
 except TimeoutError:return
 for _,a,b,R,k in pool[:10]:
  print(a,b,k,flush=True)
  for S,_ in patterns:
   V=[v for c in sorted(R) for v in m.V[c]]
   z=solve(m,S,rng,650,V,k)[0]
   if z:
    if S.intersection(a+b):continue
    T=set(m.P)-R;V=[v for c in sorted(T) for v in m.V[c]]
    bs=[[v for c in g for v in m.V[c]] for g in (a,b)]+[m.V[c] for c in sorted(T-S-set(a+b))]+[[v] for c in sorted(T&S) for v in m.V[c]]
    if any(len(t)>1 and not nx.is_connected(m.G.subgraph(t)) for t in bs):continue
    r=solve(m,S,rng,3000,V,m.k-k,blocks=bs)[0]
    if r:return z+r
   if clock()>end:return
def clusters(m,r,S,end):
 C=[frozenset(c) for c in nx.connected_components(m.H.subgraph(S))]
 def rec(T,R):
  if not T:
   if not R:yield []
   return
  for n in range(1,len(T)+1):
   for sub in combinations(T,n):
    if T[0] not in sub:continue
    X=frozenset.union(*sub)
    F=[i for i in R if r[i][1]<=X];opt=[i for i in R if r[i][1]&X and i not in F]
    for j in range(len(opt)+1):
     for extra in combinations(opt,j):
      if clock()>end:raise TimeoutError
      B=F+list(extra);A=X.union(*(r[i][0] for i in B));w=sum(m.P[a] for a in A)
      k=round(w*2/(m.L+m.U))
      if k<len(B) or not k*m.L<=w<=k*m.U or not nx.is_connected(m.H.subgraph(A)):continue
      for z in rec([c for c in T if c not in sub],R-set(B)):
       yield [(A,k,[r[i][0] for i in B])]+z
 fixed=[(a,1,[a]) for a,b in r if not b]
 for z in rec(sorted(C,key=min),{i for i,c in enumerate(r) if c[1]}):yield fixed+z
def via_reservoir(m,patterns,rng,end):
 from sketch import sketch
 for S,mode,order in [(S,mode,o) for mode,o in [(1,0),(2,1),(2,0),(3,2)] for S,_ in patterns]:
  if clock()>=end:return
  r,n=sketch(m,S,650,mode,order)
  print('sketch',n,round(end-clock(),1),flush=True)
  if not r:continue
  cache={}
  try:plans=sorted(clusters(m,r,S,end),key=lambda z:sum(k*k for A,k,B in z))
  except TimeoutError:return
  for z in plans[:2]:
   print('parts',[k for A,k,B in z],flush=True)
   D=[]
   for A,k,B in sorted(z,key=lambda e:e[1]):
    if clock()>end:return
    if A not in cache:
     V=[v for c in sorted(A) for v in m.V[c]]
     bs=[[v for c in sorted(g) for v in m.V[c]] for g in B]+[[v] for c in sorted(A&S) for v in m.V[c]]
     bs=[sorted(t) for g in bs[:len(B)] for t in nx.connected_components(m.G.subgraph(g))]+bs[len(B):]
     y=connector(m,A,k,B,S,rng) if k>2 else None
     if not y:y,e=solve(m,S,rng,900,V,k,blocks=bs)
     else:e=0
     print('cluster',k,len(bs),e,round(end-clock(),2),flush=True)
     if not y:break
     cache[A]=y
    D+=cache[A]
   else:return D
   if clock()>end:return
def connector(m,A,k,B,S,rng):
 # Build the incidence graph of fixed groups and movable counties.
 H=nx.Graph();G=m.G
 nodes=[{c} for c in sorted(A&S)]+B
 ix={c:i for i,t in enumerate(nodes) for c in t}
 H.add_nodes_from(range(len(nodes)))
 for a,b in m.H.subgraph(A).edges:
  if a in S or b in S:H.add_edge(ix[a],ix[b])
 for c in sorted(A&S):
  if m.P[c]>m.U:continue
  T=sorted(nx.connected_components(H.subgraph(set(H)-{ix[c]})),key=min)
  if len(T)<3:continue
  roots=[t&set(H[ix[c]]) for t in T]
  if any(len(t)!=1 or min(t)<len(A&S) for t in roots):continue
  R=[set().union(*(nodes[i] for i in t)) for t in T]
  w=[sum(m.P[a] for a in t) for t in R];q=[(v+m.U-1)//m.U for v in w]
  if sum(q)!=k:continue
  offsets=[v-(j-1)*((sum(w)+m.P[c])//k) for v,j in zip(w,q)]
  if min(offsets)<m.U//2:continue
  X=[[v for a in sorted(nodes[min(t)]) for v in m.V[a]] for t in roots]+[[i] for i in m.V[c]]
  free=set(m.V[c]);anchors=[[] for _ in T]
  for j in range(len(T)):
   t=set(X[j])
   while not nx.is_connected(G.subgraph(t)):
    base=nx.node_connected_component(G.subgraph(t),min(t))
    # Protect the narrowest entry to other branches. Try each boundary county separately.
    contacts=[{i for i in free if any(m.c[u] in nodes[min(root)] for u in G[i])} for root in roots]
    if not all(contacts):return
    far=min((i for i in range(len(T)) if i!=j),key=lambda i:len(contacts[i]))
    small=min(range(len(T)),key=lambda i:q[i])
    dist=nx.multi_source_dijkstra_path_length(G.subgraph(free),contacts[small],weight=None)
    boundary={m.c[v] for v in base}
    starts=max(boundary,key=lambda a:sum(1 for v in m.V[a] if any(u in free for u in G[v])))
    permitted=(free-contacts[far]) | (t-base) | set(m.V[starts])
    d,paths=nx.multi_source_dijkstra(G.subgraph(permitted),m.V[starts],weight=lambda a,b,e:(2+m.p[b])*(1+dist.get(b,0))**1.4)
    goal=min(t-base,key=lambda u:d.get(u,float('inf')))
    if goal not in paths:return
    add=set(paths[goal])-t
    if not add:return
    anchors[j]+=sorted(add);t.update(add);free-=add
    offsets[j]+=sum(m.p[u] for u in add)
   X[j]=sorted(t)
  free=sorted(free);X=X[:len(T)]+[[i] for i in free]
  ids={v:j for j,t in enumerate(X) for v in t}
  edges=sorted({(a,ids[u]) for v,a in ids.items() for u in G[v] if u in ids and ids[u]>a})
  r=len(T)
  H2=nx.Graph();H2.add_nodes_from(range(len(X)));H2.add_edges_from(edges)
  for attempt in range(40):
   labels=branchcut(H2,r,w,q,anchors,m,X,rng)
   if labels is None:continue
   D=[]
   for j in sorted(range(r),key=lambda j:q[j]):
    V=[v for a in sorted(R[j]) for v in m.V[a]]+anchors[j]+[i for h,i in enumerate(free,r) if labels[h]==labels[j]]
    fixed=[]
    for a in sorted(T[j]):
     if a<len(A&S):continue
     vs=[v for b in sorted(nodes[a]) for v in m.V[b]]
     if a in roots[j]:vs+=anchors[j]+[i for h,i in enumerate(free,r) if labels[h]==labels[j]]
     if not nx.is_connected(G.subgraph(vs)):print('island',nodes[a],[len(t) for t in nx.connected_components(G.subgraph(vs))],flush=True);break
     fixed.append(vs)
    else:
     bs=fixed+[[i] for b in sorted(R[j]&S) for i in m.V[b]]
     z,e=solve(m,S,rng,1100,V,q[j],blocks=bs)
     print('branch',q[j],e,flush=True)
     if z:D+=z;continue
    break
   else:return D

def branchcut(H2,r,w,q,anchors,m,X,rng):
 # Grow out from the peripheral roots, then absorb any stranded pieces.
 center=max(range(r),key=lambda j:len(H2[j]))
 lab=[center]*len(X)
 avail=set(H2)-set(range(r))
 for j in sorted(set(range(r))-{center},key=lambda j:q[j]):
  touch=set(H2[j])&avail
  if not touch:return
  part=max((t for t in nx.connected_components(H2.subgraph(avail)) if touch&t),key=len);touch&=part
  target=q[j]*(m.U+m.L)//2-w[j]
  taken=set();front=sorted(touch);mass=0
  while front and mass<target:
   h=rng.randrange(len(front));i=front[h];front[h]=front[-1];front.pop()
   if i in taken:continue
   taken.add(i);mass+=m.p[X[i][0]]
   front.extend(a for a in H2[i] if a in part and a not in taken)
  remain=set(nx.node_connected_component(H2.subgraph((part-taken)|{center}),center))
  take=part-remain
  if not q[j]*m.L<=sum(m.p[X[i][0]] for i in take)+w[j]<=q[j]*m.U:return
  for i in take:lab[i]=j
  lab[j]=j;avail-=take
 if not q[center]*m.L<=sum(m.p[X[i][0]] for i in avail)+w[center]+sum(m.p[i] for i in anchors[center])<=q[center]*m.U:return
 if not nx.is_connected(H2.subgraph(avail|{center})):return
 return lab
