exec(open('deep.py').read().split("if __name__")[0])
import ctypes as ct
from localdata import loadlocal
from contact import array as vec
fun=ct.CDLL(str(Path('region.so').resolve())).balance
def regional(idx,seconds):
 global case,proof,rng,stop,start,cap,lo
 r=rows[idx];setup(r);case=r['case'];proof=[];rng=random.Random(idx+70);start=clock();stop=start+seconds
 G,I,p=loadlocal(case[:2].lower())
 ix={a:i for i,a in enumerate(F)};C=[ix[i[:5]] for i in I]
 lift=Lift(G,I,p,C)
 v=vec([w+50000000*(i in D) for i,w in enumerate(W)])
 E=vec([i for e in H.edges for i in e]);N=len(W)
 count=0;seen=set()
 while clock()<stop and cap>lo:
  h=K-rng.randrange(lo,cap)
  labels=vec([-1]*N)
  z=fun(N,h,L,U,len(E)//2,v,E,labels,rng.randrange(100000000),1500)
  if z:continue
  parts=[{j for j,y in enumerate(labels) if y==a} for a in range(h)]
  nums=[sum(W[j] for j in V)//L for V in parts]
  if sum(nums)!=K:continue
  key=tuple(sorted(tuple(sorted(V)) for V in parts if V&D))
  if key in seen:continue
  seen.add(key);count+=1
  print(case,count,key,nums,round(clock()-start,1))
  lift.attempt(D,[V for V,n in zip(parts,nums) for _ in range(n)],5)
 save()
if __name__=='__main__':regional(int(sys.argv[1]),int(sys.argv[2]))
