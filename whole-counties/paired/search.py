from dedicated import kernel,array
import networkx as nx
import subprocess,random
from collections import defaultdict

def lift(M,region,S,q,rng,ms,seed=None):
 # Preserve connected whole counties in one supernode. Disconnected ones
 # remain separate and the full map score is always recomputed.
 if q<1:return
 parts=defaultdict(list)
 for i in region:parts[M.c[i]].append(i)
 groups=[];county=[]
 for a,(f,v) in enumerate(parts.items()):
  if f in S or len(v)!=len(M.V[f]):chunks=([i] for i in v)
  else:chunks=nx.connected_components(M.G.subgraph(v))
  for x in chunks:groups.append(list(x));county.append(a)
 n=len(groups)
 if n<q:return
 owner={v:i for i,A in enumerate(groups) for v in A}
 p=[sum(M.p[i] for i in A) for A in groups]
 if max(p)>M.U:return
 edges=set()
 for i,a in owner.items():
  for j in M.G[i]:
   b=owner.get(j,-1)
   if b>a and p[a]+p[b]<=M.U:edges.add((a,b))
 if len(edges)<n-1:return
 labels=array([-1]*n);stats=array([0,0])
 if seed:
  for d,A in enumerate(seed):
   for i in A:labels[owner[i]]=d
 value=kernel(n,q,len(parts),M.L,M.U,len(edges),array(p),array(county),
       array([x for t in sorted(edges) for x in t]),labels,len(parts) if seed else 0,rng.randrange(1<<30),ms,stats)
 if value<0:return
 D=[[] for a in range(q)]
 for i,a in enumerate(labels):D[a].extend(groups[i])
 return D

def tile(M,rng,seconds):
 F=list(M.H);rng.shuffle(F);idx={a:i for i,a in enumerate(F)}
 if len(F)>127:return
 lines=[f'{len(F)} {M.L} {M.U} {M.k}']
 for a in F:lines.append(' '.join(map(str,[M.P[a],len(M.H[a]),*(idx[b] for b in M.H[a])])))
 try:
  r=subprocess.run(['./tile',str(rng.randrange(100000)),str(seconds),str(rng.choice([3000,40000,250000]))],input='\n'.join(lines)+'\n',text=True,capture_output=True,timeout=seconds+1)
 except subprocess.TimeoutExpired:return
 if r.stdout:return [[i for b in row.split() for i in M.V[F[int(b)]]] for row in r.stdout.splitlines()]

def repair(M,D,rng):
 where=defaultdict(set);lab={}
 for j,A in enumerate(D):
  for v in A:where[M.c[v]].add(j);lab[v]=j
 S={a for a,b in where.items() if len(b)>1}
 options=sorted(a for a in S if M.P[a]<=M.U)
 if not options:return
 a=rng.choice(options);J=where[a].copy()
 target=min(M.k,len(J)+rng.choice([0,1,1,2,3,4,6]))
 while len(J)<target:
  N=[lab[v] for j in J for i in D[j] for v in M.G[i] if lab[v] not in J]
  if not N:break
  J.add(rng.choice(N))
 region=[v for j in J for v in D[j]]
 z=lift(M,region,S-{a},len(J),rng,18)
 if z:return z+[A for j,A in enumerate(D) if j not in J]
