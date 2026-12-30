from support import *
from localdata import loadlocal
import random,os,array,lzma
from verify import verify
from improved import contract
from master import Master
from balance import solve as balance
ref=json.load(open('reference.json'))
case=sys.argv[1];s=case[:2];r=next(a for a in csv.DictReader(open('Lex.csv')) if a['case']==case)
K,L,U,S,cap=map(int,(r['k'],r['L'],r['U'],r['divided'],r['final']))
k=K
F,W,A=ref[s]
D,R=build(F,W,A,L,U)
def model():
 start=time.monotonic()
 m=gp.Model();m.Params.Threads=1;m.Params.OutputFlag=0;m.Params.MIPGap=0
 m.Params.TimeLimit=35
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
 if not m.SolCount:return []
 return [C for i,(C,p) in enumerate(R) for _ in range(round(x[i].X))]
districts=model()
print(case,districts,flush=True)
if not districts:quit()
G,I,p=loadlocal(s.lower());c=[F.index(i[:5]) for i in I]
rng=random.Random(255)
best=cap
for level in (11,12,15):
 if best<=sum(len(C&D) for C in districts)-S:break
 Q=[i[:level] for i in I]
 H,J,w,owner,_=contract(G,c,p,Q,Q,None,L,set())
 M=Master(H,J,w,K,L,U)
 parts=nx.Graph()
 for C in districts:
  parts.add_nodes_from(C);parts.add_edges_from((min(C),j) for j in C)
 X=[]
 for V in nx.connected_components(parts):
  n=sum(bool(C&V) for C in districts)
  B=[i for i,j in enumerate(J) if j in V]
  if n==1:
   if nx.is_connected(H.subgraph(B)):X.append(B);continue
   break
  score=999;Z=None
  for attempt in range(24 if level<15 else 4):
   Y,z=balance(M,D,rng,320,B,n)
   if not Y or z:continue
   a=sum(len(set(J[i] for i in d)) for d in Y)-len(V)
   if a<score:Z=Y;score=a
   if a<=n-1:break
  print(level,V,n,score,flush=True)
  if Z is None:break
  X.extend(Z)
 if len(X)!=K:continue
 label={j:h for h,B in enumerate(X) for j in B};raw=[label[a] for a in owner]
 assert verify(G,I,p,raw,K,L,U)['whole']==len(F)-S
 v=len(set(zip(c,raw)))-len(F)
 print('feasible',case,v,flush=True)
 if v<best:
  best=v
  with lzma.open('lift/'+case+'.xz','wb') as f:f.write(array.array('H',raw).tobytes())
