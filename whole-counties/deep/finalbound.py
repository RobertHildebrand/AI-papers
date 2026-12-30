exec(open('guarded.py').read().replace("'retry/","'follow/").split("if __name__")[0])
def refine(idx,t,inc,seconds):
 global case,proof,rng,stop,start,cap,lo
 r=rows[idx];setup(r);case=r['case'];proof=[];rng=random.Random(idx+141);start=clock();stop=start+seconds
 M=Master(H,list(H),W,K,L,U);M.entry=dict.fromkeys(M.entry,0)
 sets=[]
 for E in combinations(sorted(set(H)-D),S-len(D)):
  if clock()>stop or len(sets)>125:return
  B=D|set(E)
  if M.conditional(B,50000)[0]!='reject':sets.append(B)
 print('SETS',case,len(sets))
 assert sets
 bounds=[]
 for B in sets:
  if clock()>stop:return
  try:R=gen(H,W,B,L,U,t,100000)
  except OverflowError:return
  val,sol=model(B,R,t,max(2,min(60,stop-clock())),True,inc-1)
  proof.append([sorted(B),t,val]);bounds.append(val)
  if val<inc:return
 lo=min(bounds);save()
for s in sys.argv[1:]:refine(*map(int,s.split(',')))
