"""This analysis was conducted using data from the Redistricting Data Hub."""
from graph import *
from master import Master,candidates,screen
from dedicated import conflicts,cover
from search import lift,tile,repair as patch
from balance import solve
from florida import testFL
from sc import check
from time import perf_counter as clock
import os,random,traceback
def contract(G,ids,p,q,x,L):
 # Only connected, same-label pieces can be contracted. Split large tracts into block groups.
 mass=Counter()
 for j,w in zip(q,p):mass[j]+=w
 key=[(i[:11] if mass[t]<L*.55 else i[:12],d) for i,t,d in zip(ids,q,x or [0]*len(p))]
 if ids[0][:2]=='12' and L>500000:
  pop=Counter()
  for a,b in zip(ids,p):pop[a[:5]]+=b
  key=[a if .15*L<pop[a[:5]]<L*.35 else b for a,b in zip(ids,key)]
 owner=[-1]*len(p);I=[];w=[];D=None if x is None else [[] for _ in range(max(x)+1)]
 for i,u in enumerate(key):
  if owner[i]>=0:continue
  b=len(I);owner[i]=b;A=[i]
  for j in A:
   for v in G[j]:
    if owner[v]<0 and key[v]==u:owner[v]=b;A.append(v)
  I.append(ids[i]);w.append(sum(p[j] for j in A))
  if x is not None:D[x[i]].append(b)
 H=nx.Graph();H.add_nodes_from(range(len(I)))
 H.add_edges_from((owner[i],owner[j]) for i,j in G.edges if owner[i]!=owner[j])
 return H,I,w,owner,D

def run(i,seconds,G,I,p,q,seed,report,t):
 r=cases[i];name=r['state']+'_'+r['type'];rng=random.Random(913+i+int(os.getenv("TRIAL","0")))
 k,L,U=[int(r[a]) for a in ['k','L','U']]
 M=Master(G,I,p,k,L,U);N=len(M.P)
 A=(G,I,p);best=-1;x=None;ub=N;d={'proofs':[]}
 def offer(y,source):
  nonlocal x,best
  if y is None:return
  a=audit(*A,y,k,L,U)[0];assert a['valid'] and a['whole']<=ub,(source,a,ub)
  if a['whole']>best:
   best=a['whole'];x=y
   if source!='start':report(source,best,ub,y)
 offer(seed,'start')
 paths=list(M.paths());d['paths']=paths
 cuts=conflicts({a:set(M.H[a]) for a in M.H},M.P,k,L,U,clock()+2)+[set(t[0]) for t in paths]
 if name=='FL_CD':
  W,n=testFL(M);d['separator_survivors']=n
  if n==0:cuts.append(W)
 cuts=sorted(set(map(frozenset,cuts)),key=lambda a:(len(a),sorted(a)))
 d['cuts']=[sorted(c) for c in cuts];ub=N-cover(cuts);assert best<=ub
 if name=='SC_CD' and ub==N:
  yes,d['sc_states']=check(M)
  if not yes:ub-=1
 # Two whole counties unable to fit together cannot both require the same whole first neighbor.
 S={a for a in M.H if M.P[a]>U};unique={}
 for a in M.H:
  if M.P[a]>=L or S.intersection(M.H[a]):continue
  opts=[b for b in M.H[a] if M.P[a]+M.P[b]<=U]
  if len(opts)==1:
   b=opts[0]
   if b in unique and unique[b]+M.P[a]>U:ub=min(ub,N-len(S)-1)
   unique[b]=max(unique.get(b,0),M.P[a])
 report('bound',best,ub)
 start=clock();end=t+seconds;pending=[]
 while ub>best and clock()<start+seconds*.2:
  count=0
  for S in candidates(M.P,cuts,N-ub):
   if clock()>=start+seconds*.2 or count>=5000 or len(pending)>=16:break
   count+=1;status,B,_=M.conditional(S,12000)
   if status=='reject':continue
   if not S and B and len(B)==k:
    labels={f:h for h,b in enumerate(B) for f in b};y=[labels[c] for c in M.c]
    if audit(*A,y,k,L,U)[0]['valid']:offer(y,'county');break
   if not pending and len(G)<100000 and clock()<start+seconds*.12 and screen(M,S):continue
   pending.append((S,B))
  else:
   if not pending:
    d['proofs'].append([ub,count]);ub-=1;report('exclude',best,ub);continue
  break
 assert ub>=best;report('patterns',best,ub)
 if i in (29,136):
  from regions import house
  offer(house(M,pending,rng,end),'regions')
 if best<ub:
  C,J,w,owner,D=contract(G,I,p,q,x,L);m=Master(C,J,w,k,L,U);d['coarse']=len(C)
  if i in (22,92):
   from congress import ny,label,florida
   z=(ny if i==92 else florida)(m,pending,rng,end)
   if z:offer(label(m,z,owner),'portal')
   if best==ub:return
  def attempt(Z,tag):
   nonlocal D
   if not Z:return
   y=[-1]*len(C);cnt=defaultdict(set)
   for b,R in enumerate(Z):
    for u in R:y[u]=b;cnt[m.c[u]].add(b)
   value=sum(len(a)==1 for a in cnt.values())
   if value>best:
    assert min(y)>=0 and len(Z)==k
    offer([y[j] for j in owner],tag);D=Z
   elif value==best and rng.random()<.2:D=Z
  step=0
  while best<ub and clock()<end:
   step+=1
   if pending and step%5==1:
    S,B=rng.choice(pending)
    if not S:attempt(tile(m,rng,1),'county-tile')
    if best==ub:break
    if B:
     fixed=[[j for a in b for j in m.V[a]] for b in B]
     R=sorted(set(C)-{j for b in fixed for j in b})
     if R and k>len(B) and all(nx.is_connected(C.subgraph(b)) for b in fixed):
      z=lift(m,R,S,k-len(B),rng,150)
      if z:attempt(fixed+z,'decomposition')
    if best<ub:
     attempt(lift(m,C,S,k,rng,150),'contract')
     if best<ub and step%10==1:attempt(solve(m,S,rng,250)[0],'balance')
   elif D is None or step%8==0:attempt(lift(m,C,set(m.P),k,rng,300,D),'trees')
   else:attempt(patch(m,D,rng),'local')
  d['iterations']=step
