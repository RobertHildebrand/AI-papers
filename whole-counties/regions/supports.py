import networkx as nx, json,csv,math,sys,random
from collections import defaultdict
from functools import lru_cache
from pathlib import Path

root=Path(__file__).resolve().parents[1]/'four'
def gen(H,W,D,L,U,t=2,limit=100000):
 seen=0;out=[]
 def visit(C,front,blocked,p,a):
  nonlocal seen
  seen+=1
  if seen>limit:raise OverflowError
  if a or p>=L:out.append((C,p))
  while front:
   j=front.pop()
   v=p+(0 if j in D else W[j])
   if v<=U and a+(j in D)<=t:visit(C|{j},(front|set(H[j]))-C-blocked-{j},blocked.copy(),v,a+(j in D))
   blocked.add(j)
 for i in H:
  visit({i},{j for j in H[i] if j>i},set(range(i)),0 if i in D else W[i],int(i in D))
 return out
def model(D,R,t,sec,relax,cut,rand=0):
 import gurobipy as gp
 m=gp.Model();m.Params.OutputFlag=0;m.Params.Threads=1;m.Params.TimeLimit=sec
 m.Params.MIPGap=0;m.Params.FeasibilityTol=1e-8;m.Params.IntFeasTol=1e-8
 m.Params.Seed=rng.randrange(100000)
 if not relax:m.Params.MIPFocus=1
 # z is a singleton-anchor fragment of a district with more than t anchors.
 inc=defaultdict(list);flows=defaultdict(list);extra=defaultdict(list)
 N=[];Q=[];Z=[];mass=[];X=[];cost=[]
 for C,p in R:
  B=C&D;d=len(B)
  x=m.addVar(vtype='I',ub=1 if C-D else K)
  X.append(x);N.append(x)
  for i in C:inc[i].append(x)
  if d:
   Q.append(d*x)
   if d==1:
    i=next(iter(B));flows[i].append((max(0,L-p)*x,(U-p)*x))
    if relax and t<S:
     z=m.addVar(vtype='I',ub=1 if C-D else K)
     Z.append(z);mass.append(p*z)
     for j in C:inc[j].append(z)
     extra[i].append(z)
   else:
    y=[m.addVar() for i in B]
    for i,a in zip(B,y):flows[i].append((a,a))
    m.addConstr(gp.quicksum(y)>=max(0,L-p)*x);m.addConstr(gp.quicksum(y)<=(U-p)*x)
 if Z:
  h=m.addVar(vtype='I',ub=K)
  m.addConstr(gp.quicksum(Z)>=(t+1)*h)
  for i in D:
   v=m.addVar();mass.append(v);flows[i].append((v,v))
   b=gp.quicksum(extra[i]);m.addConstr(b<=h);m.addConstr(v<=U*b)
  m.addConstr(gp.quicksum(mass)>=L*h);m.addConstr(gp.quicksum(mass)<=U*h)
  N.append(h);Q.extend(Z)
 for i in H:
  a=gp.quicksum(inc[i])
  if i not in D:m.addConstr(a==1);continue
  m.addConstr(a>=max(2,(W[i]+U-1)//U))
  m.addConstr(gp.quicksum(x for x,y in flows[i])<=W[i])
  m.addConstr(gp.quicksum(y for x,y in flows[i])>=W[i])
 m.addConstr(gp.quicksum(N)==K)
 obj=gp.quicksum(Q)-S
 m.addConstr(obj<=cut);m.addConstr(obj>=lo)
 m.setObjective(obj+(gp.quicksum(rng.random()*x for x in X)*rand/K if rand else 0))
 if not relax:m.Params.BestObjStop=lo+rand+.00001
 m.optimize()
 lb=lo
 if relax:
  assert not rand
  if m.Status==3:lb=cut+1
  elif m.Status in (2,9) and math.isfinite(m.ObjBoundC):lb=max(lo,min(cut+1,math.ceil(m.ObjBoundC-.0001)))
 sol=[]
 if m.SolCount and not any(z.X>.5 for z in Z):
  sol=[C for x,(C,p) in zip(X,R) for _ in range(round(x.X))]
 if False:print('IP',len(R),t,relax,m.Status,lb,round(m.ObjVal,3) if m.SolCount else '-',len(sol),round(m.Runtime,2))
 assert m.Status==3 or sol; m.dispose()
 return lb,sol

rng=random.Random(130)
F,W,edges=json.load(open(root/'reference.json'))['FL']
L,U=765375,773067
hh=nx.Graph();hh.add_nodes_from(range(len(F)));hh.add_edges_from(edges)
def obstruction(G,D):
 G=G.copy()
 G.remove_edges_from([(a,b) for a,b in G.edges if not {a,b}&D and W[a]+W[b]>U])
 if not nx.is_connected(G):return True
 for a,b in list(nx.bridges(G)):
  if {a,b}<=D:continue
  G.remove_edge(a,b)
  # One whole endpoint forces a unique crossing district.
  required=0
  for i in (a,b):
   w=sum(W[c] for c in nx.node_connected_component(G,i))
   floor=W[i] if i not in D else 0
   required+=max(floor,w-((w-floor)//L)*U)
  G.add_edge(a,b)
  if required>U:return True
 return False

@lru_cache(None)
def feasible(C,D,q,e):
 global H,S,K,lo
 H=hh.subgraph(C);K=q;S=len(D);lo=q-1
 if q==1:return True
 if obstruction(H,D):return False
 try:R=gen(H,W,D,L,U,S,120000)
 except OverflowError:return True
 _,sol=model(D,R,S,15,False,q-1+e)
 return bool(sol)
def check(j,line,cut):
 X=set(json.load(open(root/'sets/1.json'))[j])
 a=list(map(int,line.split()))
 groups=sorted([(frozenset(j for j in hh if m>>j&1),q) for m,q in zip(a[::2],a[1::2])],key=lambda t:len(t[0]))
 for C,q in groups:
  if not feasible(C,C&X,q,cut+len(groups)-28):return False
 return True
