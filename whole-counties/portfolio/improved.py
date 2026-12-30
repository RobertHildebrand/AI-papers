"""This analysis was conducted using data from the Redistricting Data Hub."""
from collections import Counter,defaultdict
import networkx as nx
from master import Master,candidates,screen
from dedicated import conflicts,cover
from search import lift,tile,repair as patch
from balance import solve
from cuts import separators
from exact import check
from time import perf_counter as clock
import random
def audit(G,ids,p,x,k,L,U):
 assert len(x)==len(G) and set(x)==set(range(k))
 totals=[0]*k;counties=defaultdict(set);pieces=[[] for _ in range(k)];seen=bytearray(len(G))
 for i,d in enumerate(x):
  totals[d]+=p[i];counties[ids[i]].add(d)
  if seen[i]:continue
  A=[i];seen[i]=1
  for u in A:
   for v in G[u]:
    if not seen[v] and x[v]==d:seen[v]=1;A.append(v)
  pieces[d].append(A)
 bad=sum(len(a)>1 for a in pieces);whole=sum(len(a)==1 for a in counties.values())
 return dict(whole=whole,bad=bad,small=min(totals),large=max(totals),valid=not bad and L<=min(totals) and max(totals)<=U),pieces,totals

def contract(G,ids,p,q,g,x,L,refine):
 # Only connected, same-label pieces can be contracted. Split large tracts into block groups.
 mass=Counter()
 for j,w in zip(q,p):mass[j]+=w
 key=[((0,t) if mass[t]<L*.55 else (1,i),d) for i,t,d in zip(g,q,x or [0]*len(p))]
 if refine:key=[j if a in refine else b for j,(a,b) in enumerate(zip(ids,key))]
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

def run(G,I,p,q,g,seed,k,L,U,seconds,report,t,rng_seed,restart=False):
 """I, q and g are integer county, tract and block-group labels."""
 rng=random.Random(rng_seed)
 tight=(U-L)*20<L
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
 extra=[]
 if tight and N-cover(cuts)>best:
  extra=list(separators(M,cuts,clock()+2))
  cuts+=extra
  if extra:print('split row discovered',len(extra[0]),flush=True)
 cuts=sorted(set(map(frozenset,cuts)),key=lambda a:(len(a),sorted(a)))
 d['cuts']=[sorted(c) for c in cuts];ub=N-cover(cuts);assert best<=ub
 if ub==N and best<N:
  yes,d['states']=check(M,clock()+seconds*.12)
  if yes is False:ub-=1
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
   if clock()>=start+seconds*.2 or count>=5000 or len(pending)>=64:break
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
 if best<ub:
  refine={a for S,_ in pending for a in S if M.P[a]<L/2} if extra else set()
  C,J,w,owner,D=contract(G,I,p,q,g,x,L,refine);m=Master(C,J,w,k,L,U);d['coarse']=len(C)
  if tight and pending:
   from decompose import via_separator,label,via_reservoir
   z=via_separator(m,pending,rng,min(end,clock()+seconds*.08))
   if z:offer(label(m,z,owner),'articulation')
   if best==ub:return
   if extra:
    z=via_reservoir(m,pending,rng,min(end,clock()+seconds*.58))
    if z:offer(label(m,z,owner),'reservoir')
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
  def hybrid(S,B):
   from repair import block_repair
   fixed=[[j for a in b for j in m.V[a]] for b in B] if B else []
   if any(not nx.is_connected(C.subgraph(t)) for t in fixed):fixed=[]
   region=sorted(set(C)-{i for t in fixed for i in t})
   if not region or len(fixed)>=k:return
   repair_log=[]
   Z,bad=solve(m,S,rng,250,region,k-len(fixed),hybrid=repair_log)
   if Z is None or bad>5:return
   Z=fixed+Z
   if not bad:
    attempt(Z,'mip-repair' if repair_log else ('fixed-balance' if fixed else 'balance'))
   else:
    labels=[-1]*len(C)
    for a,T in enumerate(Z):
     for i in T:labels[i]=a
    y=block_repair(G,I,p,[labels[j] for j in owner],S,k,L,U)
    if y:offer(y,'block-repair')
  step=0
  while best<ub and clock()<end:
   step+=1
   if not restart and step==6 and pending and k>=N:
    from regions import region_cover
    offer(region_cover(M,pending,random.Random(rng_seed),min(end,clock()+seconds*.15)),'regions')
    if best==ub:break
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
     if best<ub and step%10==1:
      hybrid(S,B if step%20==1 else None)
      if best<ub and k>=30 and not tight:
       for _ in range(3):
        s,b=rng.choice(pending)
        hybrid(s,b if _%2 else None)
        if best==ub:break
   elif D is None or step%8==0:attempt(lift(m,C,set(m.P),k,rng,300,D),'trees')
   else:attempt(patch(m,D,rng),'local')
  d['iterations']=step
