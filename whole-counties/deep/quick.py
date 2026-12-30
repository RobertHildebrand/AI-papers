exec(open('guarded.py').read().replace("'retry/","'quick/").split("if __name__")[0])
def quick(idx):
 global case,proof,rng,stop,start,cap,lo
 r=rows[idx];setup(r);case=r['case'];proof=[];rng=random.Random(idx+101);start=clock();stop=start+110
 M=Master(H,list(H),W,K,L,U);M.entry=dict.fromkeys(M.entry,0)
 sets=[]
 for E in combinations(sorted(set(H)-D),S-len(D)):
  if clock()>start+7 or len(sets)>25:return
  B=D|set(E)
  if M.conditional(B,35000)[0]!='reject':sets.append(B)
 print('SETS',case,len(sets))
 assert sets
 bounds=[]
 for B in sets:
  if clock()>stop:return
  try:R=gen(H,W,B,L,U,1,85000)
  except OverflowError:return
  val,sol=model(B,R,1,15,True,cap-1)
  proof.append([sorted(B),1,val]);bounds.append(val)
  if val==lo:return
 lo=min(bounds);save()
for i in map(int,sys.argv[1:]):quick(i)
