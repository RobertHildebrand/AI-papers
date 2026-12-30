exec(open('deep.py').read().replace('results/','polish/').split("if __name__")[0])
import ctypes as ct
from localdata import loadlocal
from contact import array as vec
fun=ct.CDLL(str(Path('region.so').resolve())).balance
def regional(idx,seconds):
 global case,proof,rng,stop,start,cap,lo
 r=rows[idx];setup(r);case=r['case'];proof=[];rng=random.Random(idx+901);start=clock();stop=start+seconds
 G,I,p=loadlocal(case[:2].lower())
 ix={a:i for i,a in enumerate(F)};C=[ix[i[:5]] for i in I]
 with zipfile.ZipFile('Plans.zip') as z:x=array.array('H',lzma.decompress(z.read(case+'.xz')))
 hits=defaultdict(set)
 for i,j in zip(C,x):hits[i].add(j)
 D={i for i in H if len(hits[i])>1}
 lift=Lift(G,I,p,C)
 v=vec([w+50000000*(i in D) for i,w in enumerate(W)])
 E=vec([i for e in H.edges if D.intersection(e) or W[e[0]]+W[e[1]]<=U for i in e]);N=len(W)
 count=0;seen=set()
 while clock()<stop and cap>lo:
  h=K-(lo if rng.random()<.55 else rng.randrange(lo,cap))
  labels=vec([-1]*N)
  z=fun(N,h,L,U,len(E)//2,v,E,labels,rng.randrange(100000000),1500)
  if z:continue
  parts=[{j for j,y in enumerate(labels) if y==a} for a in range(h)]
  nums=[max(2,(sum(W[j] for j in V)+U-1)//U) if V&D else 1 for V in parts]
  for i,V in enumerate(parts):
   if V&D:nums[i]+=max(0,min(K-sum(nums),sum(W[j] for j in V)//L-nums[i]))
  if sum(nums)!=K:continue
  def reachable(V):
   if not V&D:return True
   adj=H.subgraph(V)
   dist=nx.multi_source_dijkstra_path_length(adj,V&D,cutoff=U,weight=lambda i,j,d:0 if j in D else W[j])
   return len(dist)==len(V)
  if not all(reachable(V) for V in parts):continue
  key=tuple(sorted(tuple(sorted(V)) for V in parts if V&D))
  if key in seen:continue
  seen.add(key);count+=1
  print(case,count,key,nums,round(clock()-start,1))
  lift.attempt(D,[V for V,n in zip(parts,nums) for _ in range(n)],4)
 save()
if __name__=='__main__':regional(int(sys.argv[1]),int(sys.argv[2]))
