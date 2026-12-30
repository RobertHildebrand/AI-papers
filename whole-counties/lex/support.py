"""County support relaxation for a forced divided set. Data from the Redistricting Data Hub."""
import networkx as nx,gurobipy as gp
from gurobipy import GRB
import csv,json,time,math,sys
def build(F,W,A,L,U,limit=60000):
 H=nx.Graph();H.add_nodes_from(range(len(F)));H.add_edges_from(A)
 D={i for i in H if W[i]>U}
 seen=0;out=[]
 def visit(C,front,blocked,p):
  nonlocal seen
  seen+=1
  if seen>limit:raise OverflowError
  if C&D or p>=L:out.append((C,p))
  while front:
   j=min(front);front.remove(j)
   v=p+(0 if j in D else W[j])
   if v<=U:visit(C|{j},(front|set(H[j]))-C-blocked-{j},blocked.copy(),v)
   blocked.add(j)
 for i in H:
  visit({i},{j for j in H[i] if j>i},set(range(i)),0 if i in D else W[i])
 return D,out
def solve(case,r,ref,seconds=24):
 k,L,U,S,cap=map(int,(r['k'],r['L'],r['U'],r['divided'],r['final']))
 F,W,A=ref[case[:2]]
 if sum(p>U for p in W)!=S:return
 try:D,R=build(F,W,A,L,U)
 except OverflowError:return
 start=time.monotonic()
 m=gp.Model();m.Params.Threads=1;m.Params.OutputFlag=0;m.Params.MIPGap=0
 m.Params.TimeLimit=seconds
 x=m.addVars(len(R),vtype='I',ub=k)
 y=m.addVars([(i,j) for i,(C,p) in enumerate(R) for j in sorted(C&D)])
 m.addConstr(x.sum()==k)
 for i,(C,p) in enumerate(R):
  if C-D:x[i].UB=1
  if C&D:
   m.addConstr(y.sum(i,'*')>=max(0,L-p)*x[i])
   m.addConstr(y.sum(i,'*')<=(U-p)*x[i])
 for j in range(len(F)):
  a=gp.quicksum(x[i] for i,(C,p) in enumerate(R) if j in C)
  if j in D:
   m.addConstr(y.sum('*',j)==W[j]);m.addConstr(a>=max(2,math.ceil(W[j]/U)))
  else:m.addConstr(a==1)
 m.setObjective(gp.quicksum(len(C&D)*x[i] for i,(C,p) in enumerate(R))-S)
 m.optimize()
 assert m.Status in (2,9)
 val=math.ceil(max(0,m.ObjBoundC)-1e-4)
 assert val<=cap,(case,val,cap)
 print(case,len(R),val,cap,flush=True)
 return dict(case=case,columns=len(R),lb=val,status=m.Status,seconds=round(time.monotonic()-start,3))
if __name__=='__main__':
 ref=json.load(open('reference.json'))
 for r in csv.DictReader(open(sys.argv[1])):
  if int(r['gap'])>0:
   out=solve(r['case'],r,ref)
   if out:open('support.jsonl','a').write(json.dumps(out)+'\n')
