dummy={}
def grouped(R,B,cut,sec,seed):
 real=B-dummy.keys();Q=gp.quicksum
 m=gp.Model();m.Params.OutputFlag=0;m.Params.Threads=1;m.Params.MIPFocus=1;m.Params.Seed=seed;m.Params.TimeLimit=sec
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
 m.optimize()
 if m.SolCount:print('SOL',[(sorted(C),round(x.X)) for A in T for x,p,C in T[A] if x.X>.5])
 return 0,([C for A in T for x,p,C in T[A] for _ in range(round(x.X))] if m.SolCount else [])

exec(open('neigh.py').read().rsplit("if __name__",1)[0])
def build(B,Z,t,limit=30000):
 T=H.copy();P=W.copy();groups={i:{i} for i in T}
 for R in Z:
  for V in nx.connected_components(H.subgraph(R-B)):
   a=min(V);P[a]=sum(W[j] for j in V);groups[a]=V
   N=set().union(*(T[j] for j in V))-V
   T.remove_nodes_from(V-{a});T.add_edges_from((a,b) for b in N)
 R=gen(T,P,B,L,U,t,limit)
 return [(set().union(*(groups[i] for i in C)),p) for C,p in R]
def batch(i,seed,seconds):
 global start,stop,rng,worker,case,proof,H,K,S,cap,lo
 start=clock();stop=start+seconds;rng=random.Random(seed);worker=f'{i}-{seed}';proof=[]
 setup(rows[i]);case=rows[i]['case']
 if Path('packed').exists():G,I,p,*_=load(case[:2].lower());del _
 else:
  from localdata import loadlocal
  G,I,p=loadlocal(case[:2].lower())
 ix={a:i for i,a in enumerate(F)};C=[ix[j[:5]] for j in I]
 with zipfile.ZipFile('Plans.zip') as z:x=array.array('H',lzma.decompress(z.read(case+'.xz')))
 Y=[set() for _ in range(K)]
 for a,b in zip(C,x):Y[b].add(a)
 base={a for a in H if sum(a in R for R in Y)>1}
 lift=Lift(G,I,p,C)
 for V in parts(Y):
  J={j:d for d,j in enumerate(j for j,R in enumerate(Y) if R&V)}
  lift.cache[frozenset(V),len(J),frozenset(base&V)]=sum(len(Y[j]) for j in J)-len(V),{u:J[x[u]] for a in V for u in lift.raw[a]}
 sets=list(map(set,json.load(open(f'sets/{i}.json'))))
 seen=set()
 for it in range(1000):
  if clock()>stop or cap<=lo:break
  B=base if rng.random()<.52 else rng.choice(sets)
  t=rng.choice([2,2,3,4])
  v=rng.uniform(.05,.55)
  Z=[R-base for R in Y if len(R-base)>1 and (rng.random()>v and (i!=2 or not R&{0,1,5,8,9,15,24,36,53,66,69,102,103}))]
  key=str((B,t,Z))
  if key in seen:continue
  seen.add(key)
  try:R=build(B,Z,t,16000)
  except OverflowError:continue
  print('MASK',it,sorted(B-D),t,len(R))
  _,sol=grouped(R,B,cap-1,20,rng.randrange(10000))
  if sol:
   print('TRY',[sorted(v) for v in sol if len(v)>1])
   lift.attempt(B,sol,16)
 print('DONE',case,lo,cap,clock()-start)
if __name__=='__main__':batch(*map(int,sys.argv[1:]))
