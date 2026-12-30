"""Run from regions. Default is the restricted test. --free removes the fixing."""
from supports import *
state='KS'
F,W,edges=json.load(open(root/'reference.json'))[state]
H=nx.Graph()
H.add_nodes_from(range(len(F)))
H.add_edges_from(edges)
K,L,U=125,22328,24678
D={i for i in H if W[i]>U}
with open('../atlas/intersections.csv') as stream:
    groups=defaultdict(set)
    for row in csv.DictReader(stream):
        if row['case']=='KS_SH':groups[row['district']].add(F.index(row['county_fips']))
Y=list(groups.values())
assert len(Y)==K
def graph(B,e,f):
 d={i:max(2,(W[i]+U-1)//U)+int(i==18)+int(i==e)+int(i==f) for i in B}
 assert sum(d.values())-len(B)==91
 return d
def supports(B,d):
 cost=[max(0,W[i]-(d[i]-1)*U) if i in B else W[i] for i in H]
 def rec(C,todo,ban,w):
  if w>=L or B&C:yield C
  while todo:
   j=todo.pop()
   if w+cost[j]<=U:yield from rec(C|{j},(todo|set(H[j]))-C-ban-{j},ban.copy(),w+cost[j])
   ban.add(j)
 for i in H:
  yield from rec({i},{j for j in H[i] if j>i},set(range(i)),cost[i])
def solve(B,d,R,sec):
 m=gp.Model();m.Params.OutputFlag=0;m.Params.Threads=1;m.Params.TimeLimit=sec;m.Params.MIPFocus=1;m.Params.Presolve=1
 near=defaultdict(list);A=defaultdict(list)
 for i,C in enumerate(R):
  for j in C:near[j].append(i)
  if B&C:A[tuple(sorted(B&C))].append(i)
 X=m.addVars(len(R),vtype='I',ub=[1 if C-B else min(d[j] for j in C) for C in R])
 m.addConstr(X.sum()==K)
 for j in H:m.addConstr(gp.quicksum(X[i] for i in near[j])==d.get(j,1))
 flows=defaultdict(list)
 for G,I in A.items():
  mass=[]
  for j in G:
   y=m.addVar();mass.append(y);flows[j].append(y)
  p=[sum(W[j] for j in R[i]-B) for i in I]
  m.addConstr(gp.quicksum(mass)>=gp.LinExpr([max(0,L-t) for t in p],[X[i] for i in I]))
  m.addConstr(gp.quicksum(mass)<=gp.LinExpr([U-t for t in p],[X[i] for i in I]))
 for j in B:m.addConstr(gp.quicksum(flows[j])==W[j])
 global mstatus
 m.optimize();mstatus=m.Status
 print('mip',len(R),len(A),m.Status,m.NodeCount,m.Runtime,flush=True)
 if m.SolCount:return [C for i,C in enumerate(R) for _ in range(round(X[i].X))]

for b in json.load(open(root/'sets/2.json'))[::-1]:
 B=set(b)
 for e in [18,62]:
  for f in [45,51,104,22]:
   counts=graph(B,e,f)
   print('RUN',B-D,e,f)
   R=list(supports(B,counts))
   for lim in ([200] if '--free' in sys.argv else [5]):
    groups=[C for C in Y if not C&B and len(C)>=lim]
    X=set().union(*groups)
    P=[C for C in R if not C&X or C in groups]
    sol=solve(B,counts,P,20)
    if sol:print("Relaxed supports",sol)
    if '--free' not in sys.argv:assert mstatus==3
