from graph import *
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
rows=[r for r in csv.DictReader(open('Results.csv')) if int(r['gap'])]
def setup(r):
 global K,L,U,S,lo,cap,H,F,W,D
 K,L,U,S,lo,cap=map(int,(r['k'],r['L'],r['U'],r['divided'],r['lower'],r['upper']))
 F,W,A=json.load(open('reference.json'))[r['case'][:2]]
 H=nx.Graph();H.add_nodes_from(range(len(F)));H.add_edges_from(A)
 D={i for i in H if W[i]>U}
from master import Master
from verify import verify
from time import monotonic as clock
from itertools import combinations
import gurobipy as gp,random,math,os
def model(D,R,t,sec,relax,cut,rand=0):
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
 print('IP',len(R),t,relax,m.Status,lb,round(m.ObjVal,3) if m.SolCount else '-',len(sol),round(m.Runtime,2))
 m.dispose()
 return lb,sol

import contact
def contract(G,ids,p,q,g,x,L,refine):
 # Only connected, same-label pieces can be contracted. Split large tracts into block groups.
 mass=Counter()
 for j,w in zip(q,p):mass[j]+=w
 key=[((0,t) if mass[t]<L*.55 else (1,i),d) for i,t,d in zip(g,q,x or [0]*len(p))]
 if refine:key=[j if a in refine else b for j,(a,b) in enumerate(zip(ids,key))]
 owner=[-1]*len(p);I=[];w=[];D=None if x is None else [[] for _ in range(max(x)+1)]
 for i,u in enumerate(key):
  if owner[i]>=0:continue
  b=len(I);owner[i]=b;A=[i]
  for j in A:
   for v in G[j]:
    if owner[v]<0 and key[v]==u:owner[v]=b;A.append(v)
  I.append(ids[i]);w.append(sum(p[j] for j in A))
  if x is not None:D[x[i]].append(b)
 H=nx.Graph();H.add_nodes_from(range(len(I)))
 H.add_edges_from((owner[i],owner[j]) for i,j in G.edges if owner[i]!=owner[j])
 return H,I,w,owner,D

class Lift:
 def __init__(self,G,I,p,C):
  self.G,self.I,self.p,self.C=G,I,p,C
  self.layers={};self.cache={};self.raw=defaultdict(list)
  for i,a in enumerate(C):self.raw[a].append(i)
 def layer(self,l):
  if l not in self.layers:
   Q=[i[:l] for i in self.I]
   T,J,w,owner,_=contract(self.G,self.C,self.p,Q,Q,None,L,set())
   self.layers[l]=(Master(T,J,w,K,L,U),owner)
  return self.layers[l]
 def attempt(self,B,sol,rounds):
  global cap
  A=nx.Graph()
  for R in sol:
   A.add_nodes_from(R);A.add_edges_from((min(R),j) for j in R)
  X=[-1]*len(self.I);off=0;score=0
  for V in sorted(nx.connected_components(A),key=lambda v:len(v&B),reverse=True):
   n=sum(bool(R&V) for R in sol)
   key=(frozenset(V),n,frozenset(B&V))
   best,z=self.cache.get(key,(999,None))
   nodes=[i for j in V for i in self.raw[j]]
   for h in range(rounds):
    if best<=n-1 or clock()>stop:break
    l=(11,12,11,12,15)[h%5]
    M,o=self.layer(l)
    reg=[i for j in V for i in M.V[j]]
    if n==1:
     if not nx.is_connected(M.G.subgraph(reg)):return
     best=0;z=dict.fromkeys(nodes,0);break
    Y,b=contact.solve(M,B,rng,(400 if l<15 else 1400),reg,n)
    if not Y or b:continue
    val=sum(len({M.c[i] for i in d}) for d in Y)-len(V)
    if val<best:
     labels={i:j for j,d in enumerate(Y) for i in d}
     best=val;z={i:labels[o[i]] for i in nodes}
   if z is None:
    print('MISS',V,n);return
   if len(self.cache)<400:self.cache[key]=best,z
   for i in nodes:X[i]=off+z[i]
   off+=n;score+=best
  print('LIFT',score,round(clock()-start,1))
  if score<cap:
   if verify(self.G,self.I,self.p,X,K,L,U)['whole']!=len(F)-S:return
   assert score==len(set(zip(self.C,X)))-len(F) and lo<=score
   Path(f'results/{worker}.xz').write_bytes(lzma.compress(array.array('H',X).tobytes()))
   cap=score;save()
def save():
 print('SCORE',case,lo,cap,round(clock()-start,2))
 Path('retry/'+case+'.json').write_text(json.dumps(dict(case=case,lower=lo,upper=cap,seconds=round(clock()-start,2),proof=proof)))
def shrink(B,t,level):
 # Restrict whole counties to agglomerations from the incumbent.
 T=H.copy();P=W.copy();groups={i:{i} for i in T}
 edges=[(i,j) for i,j in T.edges if i not in B and j not in B and hits[i]==hits[j]]
 rng.shuffle(edges)
 for i,j in edges:
  if rng.random()>level:continue
  a,b=min(groups[i]),min(groups[j])
  if a==b:continue
  a,b=sorted([a,b]);v=groups[a]|groups[b]
  for u in v:groups[u]=v
  P[a]+=P[b];T.add_edges_from([(a,u) for u in T[b] if u!=a]);T.remove_node(b)
 return [(set().union(*(groups[i] for i in C)),p) for C,p in gen(T,P,B,L,U,t,60000)]
def run(idx,seconds):
 global case,rng,stop,start,cap,lo,hits,proof
 r=rows[idx];setup(r);case=r['case'];rng=random.Random(8659+idx);proof=[]
 start=clock();stop=start+seconds;save()
 if Path('packed').exists():G,I,p,*_=load(case[:2].lower());del _
 else:
  from localdata import loadlocal
  G,I,p=loadlocal(case[:2].lower())
 ix={a:i for i,a in enumerate(F)};C=[ix[i[:5]] for i in I]
 with zipfile.ZipFile('Plans.zip') as z:x=array.array('H',lzma.decompress(z.read(case+'.xz')))
 hits=defaultdict(set)
 for i,j in zip(C,x):hits[i].add(j)
 base={i for i in H if len(hits[i])>1}
 assert len(base)==S and D<=base
 lift=Lift(G,I,p,C)
 sets=[base];full=True
 selector=Master(H,list(H),W,K,L,U);selector.entry=dict.fromkeys(selector.entry,0)
 for E in combinations(sorted(set(H)-D),S-len(D)):
  if clock()>start+min(30,seconds*.12) or len(sets)>65:full=False;break
  B=D|set(E)
  if B!=base and selector.conditional(B,1300)[0]!='reject':sets.append(B)
 print('SETS',len(sets),full,base)
 bounds=[lo]*len(sets);turn=0;fails=0
 while clock()<stop-1 and cap>lo and turn<100:
  j=turn%len(sets);cycle=turn//len(sets);turn+=1
  B=sets[j]
  if bounds[j]>=cap:continue
  t=min(S,(2,3,2,4,3,2)[cycle%6])
  relax=cycle in [0,1,3,6] and full
  try:R=gen(H,W,B,L,U,t,80000)
  except OverflowError:
   relax=False
   try:R=shrink(B,t,rng.choice([1,1,.95,.86]))
   except OverflowError:
    fails+=1
    if fails>=5:break
    continue
  sec=max(1,min(50 if cycle else 18,(stop-clock())*.45))
  bound,sol=model(B,R,t,sec,relax,cap-1,0 if relax or cycle<2 else rng.choice([.95,1.8]))
  if relax:
   bounds[j]=max(bounds[j],bound);lo=max(lo,min(bounds))
   proof.append([sorted(B),t,bound]);save()
  if sol:lift.attempt(B,sol,10 if cycle<3 else 20)
  if clock()>=stop or cap==lo:break
  if relax and not sol and bound<cap:
   _,sol=model(B,R,t,max(1,min(32,(stop-clock())*.45)),False,cap-1)
   if sol:lift.attempt(B,sol,10)
 if lo<cap and stop-clock()>5:
  from bound import dual
  v,status,dt=dual(H,W,K,L,U,S,cap,stop-clock())
  proof.append(['cluster',status,v]);lo=max(lo,v)
 save()
 print('DONE',case,lo,cap,int(r['upper']),clock()-start)
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]))
