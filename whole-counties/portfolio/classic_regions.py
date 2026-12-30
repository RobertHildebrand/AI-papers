from collections import defaultdict
import networkx as nx
from time import perf_counter as clock
def columns(m,S,h,end):
 P,L,U=m.P,m.L,m.U
 H={a:{b for b in m.H[a] if a in S or b in S or P[a]+P[b]<=U} for a in P}
 seen=set()
 def grow(A,t,w,F,dist):
  if A in seen:return
  if len(seen)>150000 or (len(seen)%1024==0 and clock()>=end):raise TimeoutError
  seen.add(A)
  if t==h:
   for k in range((w+U-1)//U,min(m.k,w//L)+1):
    if (t or k==1) and k<=len(A)+sum(P[b]//L+1 for b in A&S):yield A,k
  for b in sorted(F):
   if h and b not in S and len(A)-t>= (4 if h==1 else 2):continue
   if b in S:
    if t>=h:continue
    d=0
   else:
    d=P[b]+(0 if h==0 else min(dist[a] for a in A&H[b]))
    if d>U or (not h and w+P[b]>U):continue
   B=A|{b}
   D=dist.copy();D[b]=d
   if h:
    Q=[b]
    for i in Q:
     for a in H[i]&B-S:
      if D[i]+P[a]<D[a]:D[a]=D[i]+P[a];Q.append(a)
   yield from grow(B,t+(b in S),w+P[b],(F|H[b])-B,D)
 for a in sorted(S if h else set(H)-S):
  yield from grow(frozenset([a]),int(h>0),P[a],H[a],{a:0})
from classic_balance import solve
from master import Master
def fine(m,cap):
 owner=[-1]*len(m.p);ids=[];p=[]
 for i,c in enumerate(m.c):
  if owner[i]!=-1:continue
  j=len(ids);ids.append(c);owner[i]=j;A=[i];w=m.p[i]
  for u in A:
   for v in m.G[u]:
    if owner[v]==-1 and m.c[v]==c and w<cap and len(A)<32:
     owner[v]=j;A.append(v);w+=m.p[v]
  p.append(w)
 G=nx.Graph();G.add_nodes_from(range(len(p)));G.add_edges_from((owner[a],owner[b]) for a,b in m.G.edges if owner[a]!=owner[b])
 return Master(G,ids,p,m.k,m.L,m.U),owner
def label(m,B,owner):
 y=[-1]*len(m.p)
 for i,D in enumerate(B):
  for a in D:y[a]=i
 assert min(y)>=0
 return [y[i] for i in owner]
def region_cover(M,patterns,rng,end):
 m,owner=fine(M,400);cache={};miss=set()
 for h in [2,3,4]:
  for S,_ in patterns:
   try:cols=[c for j in range(h+1) for c in columns(m,S,j,end)]
   except TimeoutError:return
   cols.sort(key=lambda c:(len(c[0]&S),len(c[0]-S),abs(sum(m.P[a] for a in c[0])/c[1]-(m.L+m.U)/2)))
   def key(c):return (*c,c[0]&S)
   n=0
   pool=[c for c in cols if key(c) not in miss]
   for b in mip(m,pool,miss,key):
    if clock()>end:return
    if not b:break
    n+=1
    for c in b:
     if clock()>end:return
     if key(c) in cache:continue
     A,k=c;V=[i for a in sorted(A) for i in m.V[a]]
     z=solve(m,S,rng,45,V,k)[0]
     if z is None or any(len(t)>1 for t in ({d for d,D in enumerate(z) if any(m.c[u]==a for u in D)} for a in A-S)):
      miss.add(key(c));break
     cache[key(c)]=z
    else:
     print('cover',h,n,len(cache),len(miss),flush=True)
     return label(m,[D for c in b for D in cache[key(c)]],owner)
   print('attempt',h,n,len(cache),len(miss),round(end-clock(),2),flush=True)
def mip(m,cols,miss,key):
 import gurobipy as gp
 with gp.Env(empty=True) as env:
  env.setParam('OutputFlag',0);env.setParam('Threads',1);env.start()
  with gp.Model(env=env) as g:
   X=g.addVars(len(cols),vtype='B')
   by=defaultdict(list)
   for j,(A,k) in enumerate(cols):
    for a in A:by[a].append(X[j])
   for a in m.P:g.addConstr(gp.quicksum(by[a])==1)
   g.addConstr(gp.quicksum(k*X[j] for j,(A,k) in enumerate(cols))==m.k)
   g.setObjective(gp.quicksum((len(A)**2+2*abs(sum(m.P[a] for a in A)/k-(m.L+m.U)/2)/(m.U-m.L))*X[j] for j,(A,k) in enumerate(cols)))
   g.Params.TimeLimit=1
   while True:
    g.optimize()
    if not g.SolCount:break
    idx=[j for j in X if X[j].X>.5]
    yield [cols[j] for j in idx]
    for j in idx:
     if key(cols[j]) in miss:X[j].UB=0
