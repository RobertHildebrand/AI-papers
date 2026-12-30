exec(open('price.py').read().rsplit('if __name__',1)[0])
def hall(R,B,cut,sec,seed):
 real=B-dummy.keys();Q=gp.quicksum
 m=gp.Model();m.Params.Threads=4;m.Params.MIPFocus=2;m.Params.Seed=seed;m.Params.TimeLimit=sec
 m.Params.FeasibilityTol=m.Params.IntFeasTol=1e-8
 T=defaultdict(list);I=defaultdict(list);cost=[]
 for C,p in R:
  A=frozenset(C&B);x=m.addVar(vtype='I',ub=K if C<=B else 1)
  for a in C:I[a].append(x)
  T[A].append((x,p,C))
 for a in H:
  d=Q(I[a])
  if a not in B:m.addConstr(d==1)
  else:
   z=m.addVar(vtype='I',lb=max(1 if a in dummy else 2,math.ceil(W[a]/U)))
   z.BranchPriority=5;m.addConstr(z==d)
   if a in real:cost.append(z)
 m.addConstr(Q(cost)<=cut+S)
 m.addConstr(Q(x for A in T for x,p,C in T[A])==K)
 # An anchor subset can use only the residual capacities of districts meeting it.
 # Pool districts with the same anchor set.
 V=defaultdict(list)
 for A in T:
  if not A:continue
  a=[m.addVar() for j in A]
  for j,x in zip(A,a):V[j].append(x)
  m.addConstr(Q(a)>=Q(max(0,L-p)*x for x,p,C in T[A]))
  m.addConstr(Q(a)<=Q((U-p)*x for x,p,C in T[A]))
 for j in B:m.addConstr(Q(V[j])==W[j])
 m.Params.NodefileStart=2; m.Params.SoftMemLimit=20; m.optimize();print('STATUS',m.Status,m.SolCount,m.NodeCount,m.Runtime)
 if m.SolCount:print('SOL',[(sorted(C),round(x.X)) for A in T for x,p,C in T[A] if x.X>.5])
 print('BOUND',cut+1 if m.Status==3 else lo)
if __name__=='__main__':hall(thin(R,B),B,19,360,23)
