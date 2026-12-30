exec(open('subset.py').read().split('if __name__')[0])
def thin(R,B):
 V=set(H)-B
 Q=set(frozenset(C-B) for C,p in R)
 P=prune([(v,0) for v in Q if v],B)
 ok={v for v,p in P}|{frozenset()}
 return [(C,p) for C,p in R if frozenset(C-B) in ok]
def price(R,B,cut):
 # Solve projection LP. Count crossing edges and whole weights for selected subsets.
 Q=gp.quicksum
 m=gp.Model();m.Params.OutputFlag=0;m.Params.Threads=1
 real=B-dummy.keys()
 X=[m.addVar(ub=K if C<=B else 1) for C,p in R]
 inc={a:[] for a in H};flows=defaultdict(list)
 for x,(C,p) in zip(X,R):
  for a in C:inc[a].append(x)
  if C&B:
   f={a:m.addVar() for a in C&B}
   for a,y in f.items():flows[a].append(y)
   m.addConstr(Q(f.values())>=(L-p)*x);m.addConstr(Q(f.values())<=(U-p)*x)
 for a in H:
  if a not in B:m.addConstr(Q(inc[a])==1)
  else:
   m.addConstr(Q(inc[a])>=max(2,math.ceil(W[a]/U)))
   m.addConstr(Q(flows[a])==W[a])
 m.addConstr(Q(X)==K)
 m.setObjective(Q(x for a in real for x in inc[a])-S)
 m.optimize()
 print('lp',m.Status,m.ObjVal if m.SolCount else None)
 if not m.SolCount:return R
 return [c for x,c in zip(X,R) if x.X>.00001 or x.RC+m.ObjVal<=cut+.0001]
if __name__=='__main__':
 R=thin(R,B)
 print(len(R))
 R=price(R,B,19);print('remain',len(R))
 print(model(B,R,20,400,True,19)[0])
