"""Lifting a cluster with exactly two oversized counties sharing one district."""
from localdata import loadlocal
from improved import contract
from master import Master
from balance import solve
from verify import verify
import json,random,lzma,array,networkx as nx
from pathlib import Path
case='AZ_SH';G,I,p=loadlocal('az')
F,W,A=json.load(open('reference.json'))['AZ']
c=[F.index(i[:5]) for i in I]
L,U=226465,250302
Q=[i[:11] for i in I]
H,J,w,owner,_=contract(G,c,p,Q,Q,None,L,set())
M=Master(H,J,w,30,L,U)
rng=random.Random(17208)
B=lambda V:[i for i,j in enumerate(J) if j in V]
fixed=[B(V) for V in [{0,1,12,5},{8,6},{13}]]
def pair(B,k,split,forced=None):
 blocks=[[i] for i in B if J[i]==split]
 if forced:blocks.append(list(forced))
 for j in set(J[i] for i in B)-{split}:
  if not forced or j!=11:blocks.extend(list(t) for t in nx.connected_components(H.subgraph([i for i in B if J[i]==j])))
 for _ in range(4):
  Y,z=solve(M,{split},rng,160,B,k,blocks=blocks)
  if Y and not z:return Y
 return []
south=pair(B({10,14}),5,10);assert south
west=B({7});east=B({11,2,3,9,4})
for step in range(800):
 root=rng.choice([v for v in M.V[11] if any(J[u]==7 for u in H[v])])
 T=set();front={root};target=rng.randint(19000,88000)
 while front and sum(w[i] for i in T)<target:
  i=rng.choice(sorted(front));T.add(i);front.remove(i)
  front.update(j for j in H[i] if J[j]==11 and j not in T)
 if not nx.is_connected(H.subgraph(set(east)-T)):continue
 Z=pair(sorted(set(east)-T),3,11)
 if not Z:continue
 R=pair(west+sorted(T),19,7,sorted(T))
 if not R:continue
 groups=fixed+south+Z+R
 d={i:j for j,V in enumerate(groups) for i in V};raw=[d[v] for v in owner]
 if len(set(zip(c,raw)))-len(F)!=25:continue
 assert verify(G,I,p,raw,30,L,U)['whole']==12
 print('verified',step,len(T),flush=True)
 Path('lift/AZ_SH.xz').write_bytes(lzma.compress(array.array('H',raw).tobytes()))
 break
