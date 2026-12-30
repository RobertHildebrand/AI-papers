exec(open('guarded.py').read().split('if __name__')[0])
def parts(Y):
 A=nx.Graph()
 for R in Y:A.add_edges_from((min(R),j) for j in R)
 return list(nx.connected_components(A))
def search(i,seed,seconds):
 global start,stop,rng,worker,case,proof,H,K,S,cap,lo
 start=clock();stop=start+seconds;rng=random.Random(seed);worker=f'{i}-{seed}';proof=[]
 setup(rows[i]);case=rows[i]['case'];hh=H;kk=K;ss=S;ll=lo
 if Path('packed').exists():G,I,p,*_=load(case[:2].lower());del _
 else:
  from localdata import loadlocal
  G,I,p=loadlocal(case[:2].lower())
 ix={a:i for i,a in enumerate(F)};C=[ix[j[:5]] for j in I]
 with zipfile.ZipFile('Plans.zip') as z:x=array.array('H',lzma.decompress(z.read(case+'.xz')))
 Y=[set() for _ in range(K)]
 for a,b in zip(C,x):Y[b].add(a)
 B={a for a in H if sum(a in R for R in Y)>1}
 lift=Lift(G,I,p,C);P=parts(Y)
 for V in P:
  J={j:d for d,j in enumerate(j for j,R in enumerate(Y) if R&V)}
  lift.cache[frozenset(V),len(J),frozenset(B&V)]=sum(len(Y[j]) for j in J)-len(V),{u:J[x[u]] for a in V for u in lift.raw[a]}
 extra=[a for a in B if sum(a in R for R in Y)>max(2,math.ceil(W[a]/U))]
 seen=set()
 while clock()<stop and cap>lo:
  H=hh;K=kk;S=ss;lo=ll;root=rng.choice(extra);V=next(v.copy() for v in P if root in v)
  for _ in range(rng.randint(2,16)):
   N={b for a in V for b in hh[a]}-V
   if not N:break
   V.update(next(v for b in [rng.choice(sorted(N))] for v in P if b in v))
  t=rng.choice([1,2,2,3])
  if (frozenset(V),t) in seen:continue
  seen.add((frozenset(V),t))
  Z=[R for R in Y if not R&V];T=B&V
  bound=cap-1-(sum(map(len,Z))-len(hh)+len(V))
  if bound<sum(max(1,math.ceil(W[a]/U)-1) for a in T):continue
  H=hh.subgraph(V);K=kk-len(Z);S=len(T);lo=0
  try:R=gen(H,W,T,L,U,t,30000)
  except OverflowError:H=hh;K=kk;S=ss;lo=ll;continue
  _,sol=model(T,R,t,4,False,bound)
  if sol:
   H=hh;K=kk;S=ss;lo=ll
   print('TRY',sorted(V),[sorted(v) for v in sol if len(v)>1])
   lift.attempt(B,Z+sol,20)
  H=hh;K=kk;S=ss;lo=ll
 print('DONE',case,lo,cap,clock()-start)
if __name__=='__main__':search(*map(int,sys.argv[1:]))
