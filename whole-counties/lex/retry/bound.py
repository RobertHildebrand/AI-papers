"""This analysis was conducted using data from the Redistricting Data Hub."""
import gurobipy as gp, networkx as nx, math,time
from gurobipy import GRB
def dual(H,P,k,L,U,S,cap,seconds):
 # Root each county cluster at its largest county, breaking ties by index.
 simple=sum(max(0,(p-1)//U) for p in P)
 base=simple+S-sum(p>U for p in P)
 if base>=cap:return base,'capacity',0
 start=time.monotonic()
 order=sorted(H,key=lambda i:(-P[i],i))
 m=gp.Model();m.Params.Threads=1;m.Params.OutputFlag=1;m.Params.NumericFocus=2
 m.Params.LazyConstraints=1;m.Params.MIPGap=0;m.Params.FeasibilityTol=1e-6
 m.Params.IntFeasTol=1e-6
 A=H.copy();D={}
 for i in order:
  D[i]=sorted(nx.node_connected_component(A,i));A.remove_node(i)
 x=m.addVars([(i,j) for i in order for j in D[i]],vtype='B')
 q=m.addVars(order,vtype='I',ub=k)
 y=m.addVars(order,vtype='B')
 b=m.addVars(order,vtype='B')
 m.addConstr(y.sum()==S);m.addConstr(q.sum()==k)
 # b marks clusters with two or more districts. Every district in such
 # a cluster touches a divided county. Require at least one per cluster.
 t=m.addVars(x.keys(),vtype='C',ub=1)
 for j in order:
  m.addConstr(x.sum('*',j)==1);m.addConstr(t.sum('*',j)==y[j])
  if P[j]>U:y[j].LB=1
 for i,V in D.items():
  root=x[i,i];z=gp.quicksum(P[j]*x[i,j] for j in V)
  m.addConstr(z>=L*q[i]);m.addConstr(z<=U*q[i])
  top=min(k,sum(P[j] for j in V)//L)
  m.addConstr(q[i]>=root+b[i]);m.addConstr(q[i]<=root+(top-1)*b[i]);m.addConstr(q[i]<=top*root)
  m.addConstr(t.sum(i,'*')>=b[i])
  for j in V:
   m.addConstr(t[i,j]<=x[i,j]);m.addConstr(t[i,j]<=b[i])
   if i!=j:
    m.addConstr(x[i,j]<=root)
    m.addConstr(x[i,j]<=gp.quicksum(x[i,h] for h in H[j] if (i,h) in x))
   # If j is whole and q>1, the next county on its district path
   # to a divided county is either divided or fits beside j.
   if P[j]<=U:
    m.addConstr(x[i,j]+b[i]-1<=t[i,j]+gp.quicksum(x[i,h] if P[j]+P[h]<=U else t[i,h] for h in H[j] if (i,h) in x))
 obj=gp.quicksum(x[i,i] for i in order)
 m.setObjective(obj,GRB.MAXIMIZE)
 error=[]
 def cuts(model,where):
  if where!=GRB.Callback.MIPSOL:return
  try:
   X=model.cbGetSolution(x)
   for i,V in D.items():
    if X[i,i]<.5:continue
    for C in nx.connected_components(H.subgraph([j for j in V if X[i,j]>.5])):
     if i in C:continue
     edge={h for j in C for h in H[j] if h not in C and (i,h) in x}
     sep=gp.quicksum(x[i,h] for h in edge)
     for j in C:model.cbLazy(x[i,j]<=sep)
  except Exception as e:
   error.append(e);model.terminate()
 m.Params.TimeLimit=max(.1,seconds-time.monotonic()+start)
 m.Params.BestBdStop=k-cap+.0001
 m.optimize(cuts)
 if error:raise error[0]
 if m.Status not in [GRB.OPTIMAL,GRB.TIME_LIMIT,GRB.USER_OBJ_LIMIT]:return base,"fallback"+str(m.Status),time.monotonic()-start
 lb=max(base,k-math.floor(min(k,m.ObjBoundC)+1e-4))
 assert lb<=cap,(lb,cap)
 return lb,str(m.Status),round(time.monotonic()-start,4)
