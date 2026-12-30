exec(open('guarded.py').read().replace("'retry/","'alternate/").split("if __name__")[0])
def packet(idx,seconds):
 global case,proof,rng,stop,start,cap,lo,hits
 r=rows[idx];setup(r);case=r['case'];proof=[];rng=random.Random(idx+9731);start=clock();stop=start+seconds
 cap=lo+1
 G,I,p=load(case[:2].lower())[:3] if Path('packed').exists() else __import__('localdata').loadlocal(case[:2].lower())
 ix={a:i for i,a in enumerate(F)};C=[ix[i[:5]] for i in I]
 lift=Lift(G,I,p,C)
 with zipfile.ZipFile('Plans.zip') as z:x=array.array('H',lzma.decompress(z.read(case+'.xz')))
 hits=defaultdict(set)
 for i,j in zip(C,x):hits[i].add(j)
 base={i for i in H if len(hits[i])>1}
 sets=[base];M=Master(H,list(H),W,K,L,U);M.entry=dict.fromkeys(M.entry,0)
 for E in combinations(sorted(set(H)-D),S-len(D)):
  if len(sets)>15 or clock()>start+8:break
  B=D|set(E)
  if B!=base and M.conditional(B,20000)[0]!='reject':sets.append(B)
 level=.58
 for j in range(200):
  if clock()>stop or cap<=lo:break
  B=base if j%3==0 else rng.choice(sets)
  t=rng.choice([1,2,2,3,3,4])
  try:R=shrink(B,t,level)
  except OverflowError:level=min(.98,level+.07);continue
  if len(R)>12000:level=min(.98,level+.06);continue
  if len(R)<1800:level=max(.1,level-.045)
  _,sol=model(B,R,t,min(9,max(1,stop-clock())),False,cap-1,.9)
  if sol:lift.attempt(B,sol,5)
for i in sys.argv[1:]:packet(int(i),85)
