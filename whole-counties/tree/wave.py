exec(open('guarded.py').read().split("if __name__")[0])
exec(open('flow.py').read())
worker=int(sys.argv[1]);mode=sys.argv[2]
rng=random.Random(13787+worker)
start=clock();stop=start+int(sys.argv[3])
proof=[]
def save():
 Path(f'results/{worker}.json').write_text(json.dumps(dict(case=case,worker=worker,lower=lo,upper=cap,proof=proof,seconds=round(clock()-start,2))))
def attempt(B,sol):
 global lift,hits
 if lift is None:base=load_base()
 if not sol or clock()>stop:return
 lift.attempt(B,sol,6)
def load_base():
 global lift,hits
 if Path('packed').exists():G,I,p,*_=load(case[:2].lower());del _
 else:
  from localdata import loadlocal
  G,I,p=loadlocal(case[:2].lower())
 ix={a:i for i,a in enumerate(F)};C=[ix[a[:5]] for a in I]
 lift=Lift(G,I,p,C)
 with zipfile.ZipFile('Plans.zip') as z:x=array.array('H',lzma.decompress(z.read(case+'.xz')))
 hits=defaultdict(set)
 for i,j in zip(C,x):hits[i].add(j)
 return {i for i in H if len(hits[i])>1}
def run(i,offset,stride):
 global lift,case
 setup(rows[i]);case=rows[i]['case'];lift=None
 sets=list(map(set,json.load(open('sets/'+str(i)+'.json'))))
 print('START',case,len(sets),offset,stride)
 save()
 if mode=='proof':
  for j in range(offset,len(sets),stride):
   B=sets[j]
   if clock()>stop-1:break
   try:R=gen(H,W,B,L,U,1,165000)
   except OverflowError:continue
   sec=max(1,(stop-clock())/len(range(j,len(sets),stride)))
   print('MASK',j,len(R),round(sec))
   b,sol=flow(B,R,cap-1,sec)
   proof.append([j,b,[sorted(C) for C in sol]]);save()
  return
 base=load_base();level=.56+.09*(offset%4)
 for it in range(500):
  if clock()>stop or lo>=cap:break
  B=base if rng.random()<.53 else rng.choice(sets)
  t=rng.choice([1,2,2,3,4])
  try:R=shrink(B,t,level)
  except OverflowError:level=min(1,level+.045);continue
  if len(R)>21000:level=min(1,level+.035);continue
  if len(R)<1600:level=max(.02,level-.035)
  if it%3==0:
   _,sol=flow(B,[(C,p) for C,p in R if len(C&B)<=1],cap-1,6)
  else:_,sol=model(B,R,t,11,False,cap-1,.93)
  if sol:attempt(B,sol)
 save()
jobs=[]
for i,n in [(11,10),(15,4),(14,4),(5,1),(9,1),(12,2),(2,14),(6,2),(10,1)]:
 for j in range(n):jobs.append((i,j,n,'proof'))
for i in [0,1,4,5,6,10,13,14,2,12,15,11,9]:
 for j in range(2):jobs.append((i,j,2,'seek'))
i,j,n,mode=jobs[worker]
run(i,j,n)
print('DONE',worker,case,lo,cap,len(proof),round(clock()-start))
