exec(open('bounds.py').read())
# rooted packet network. One outgoing edge per nonroot fragment.
def flow(B,R,cut,sec):
 m=gp.Model();m.Params.OutputFlag=0;m.Params.Threads=1;m.Params.TimeLimit=sec
 m.Params.FeasibilityTol=m.Params.IntFeasTol=1e-8
 m.Params.MIPFocus=2
 Q=gp.quicksum
 inc=defaultdict(list);touch=defaultdict(list);bulk=defaultdict(list)
 pure=[];neigh=defaultdict(set);bridge=defaultdict(list);unit={};limits=defaultdict(list);wide=defaultdict(list)
 X=[];large=defaultdict(list)
 for C,p in R:
  x=m.addVar(vtype='I',ub=1 if C-B else K)
  X.append(x)
  for j in C:inc[j].append(x)
  if not C&B:pure.append(x);continue
  a=next(iter(C&B));touch[a].append(x);bulk[a].append(p*x)
  if p>U//2:large[a].append(x)
  if len(C)==1:unit[a]=x
  # Every component of the whole counties touched by a district
  # assigned to one incident divided county. Edges between roots
  # can be chosen via a single intervening whole component.
  A=set().union(*(H[j] for j in C))&B-{a}
  for b in A:
   neigh[a].add(b);neigh[b].add(a)
   bridge[min(a,b),max(a,b)].append(x)
   limits[min(a,b),max(a,b)].append(min(U-p,U//2)*x)
   if p>U//2:wide[a,b].append(x)
 for j in set(H)-B:m.addConstr(Q(inc[j])==1)
 n=m.addVars(sorted(B),vtype='I',ub=K)
 edges=[(a,b) for a in sorted(B) for b in sorted(neigh[a])]
 y=m.addVars(edges,vtype='I',ub=K);f=m.addVars(edges)
 for a,b in edges:
  m.addConstr(f[a,b]<=(U//2)*y[a,b])
  if a<b:

   if b not in H[a]:
    m.addConstr(y[a,b]+y[b,a]<=Q(bridge[a,b]))
    m.addConstr(f[a,b]+f[b,a]<=Q(limits[a,b]))
    m.addConstr(y[a,b]<=Q(bridge[a,b])-Q(wide[a,b]))
    m.addConstr(y[b,a]<=Q(bridge[a,b])-Q(wide[b,a]))
 for a in B:
  d=Q(touch[a]);w=W[a]+Q(bulk[a]);out=y.sum(a,'*');into=y.sum('*',a)
  m.addConstr(d>=max(2,(W[a]+U-1)//U))
  m.addConstr(w<=U*d-(U-U//2)*out)
  m.addConstr(Q(large[a])<=n[a])
  for b in neigh[a]:
   m.addConstr(U*(d+Q(touch[b])-y[a,b]-y[b,a])>=w+W[b]+Q(bulk[b]))
  z=w+f.sum('*',a)-f.sum(a,'*')
  m.addConstr(z>=L*n[a]);m.addConstr(z<=U*n[a])
  m.addConstr(n[a]==d-out)
 m.addConstr(n.sum()+Q(pure)==K)
 m.addConstr(y.sum()+K-Q(pure)-S<=cut)
 m.setObjective(y.sum()+K-Q(pure)-S)
 m.optimize()
 print('FLOW',m.Status,m.ObjBound,m.ObjVal if m.SolCount else '-',round(m.Runtime,2),flush=True)
 lb=lo
 if m.Status==3:lb=cut+1
 elif m.Status in (2,9) and math.isfinite(m.ObjBoundC):lb=max(lo,min(cut+1,math.ceil(m.ObjBoundC-.0001)))
 sol=[]
 if m.SolCount:
  G=nx.Graph();G.add_nodes_from(B);G.add_edges_from(e for e in edges if y[e].X>.5)
  sel=[C for x,(C,p) in zip(X,R) if x.X>.5]
  sol=[C for C in sel if not C&B]
  for V in nx.connected_components(G):
   A=set().union(V,*(C for C in sel if V&C))
   sol.extend([A]*sum(round(n[i].X) for i in V))
  assert len(sol)==K
 m.dispose()
 return lb,sol
