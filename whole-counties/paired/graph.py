"""This analysis was conducted using data from the Redistricting Data Hub."""
import csv,io,json,zipfile,lzma,array,hashlib,sys
from collections import Counter,defaultdict
from pathlib import Path
import networkx as nx
cases=list(csv.DictReader(open('instances.csv')))
def readgraph(f,ids):
 d=json.loads(f.readline());n=len(ids)
 assert n==d['n'] and hashlib.sha256(''.join(ids).encode()).hexdigest()==d['sha']
 deg=f.read(n);offsets=array.array('I',f.read(4*d['m']));it=iter(offsets)
 assert len(offsets)==sum(deg)
 G=nx.Graph();G.add_nodes_from(range(n))
 G.add_edges_from((i,i+next(it)) for i,v in enumerate(deg) for _ in range(v))
 assert len(G)==n and G.number_of_edges()==d['m']
 d['components']=nx.number_connected_components(G)
 return G,d
def load(s):
 with zipfile.ZipFile(s+'.zip') as z:
  pop={}
  for l in z.open(s+'geo2020.pl'):
   if l[8:11]==b'750':
    t=l.rstrip(b'\r\n').split(b'|');pop[t[9].decode()]=int(t[-7])
 ids=sorted(pop);p=[pop[i] for i in ids];del pop
 T=sorted(set(i[:11] for i in ids));ix={u:j for j,u in enumerate(T)};q=[ix[i[:11]] for i in ids]
 with lzma.open('packed/'+s+'.xz') as f:
  G,b=readgraph(f,ids);H,t=readgraph(f,T);data=json.loads(f.read())
 assert data['state']==s
 block_edges={(min(q[i],q[j]),max(q[i],q[j])) for i,j in G.edges if q[i]!=q[j]}
 tract_edges=set(H.edges)
 data.update(block=b,tract=t,pop=sum(p),only_tract=len(tract_edges-block_edges),only_block=len(block_edges-tract_edges))
 return G,ids,p,q,H,T,data
def baf(file,ids):
 d={u.zfill(15):int(v)-1 for u,v in filter(bool,csv.reader(file))}
 assert len(d)==len(ids)
 return [d[u] for u in ids]
def published(name,mode,ids):
 with zipfile.ZipFile('paper.zip') as z:
  fn,=[f for f in z.namelist() if '/'+mode+'-plans/' in f and '_'+name+'_' in f and f.endswith('University).baf')]
  with z.open(fn) as f:return baf(io.TextIOWrapper(f),ids)
def audit(G,ids,p,x,k,L,U):
 assert len(x)==len(G) and set(x)==set(range(k))
 totals=[0]*k;counties=defaultdict(set);pieces=[[] for _ in range(k)];seen=bytearray(len(G))
 for i,d in enumerate(x):
  totals[d]+=p[i];counties[ids[i][:5]].add(d)
  if seen[i]:continue
  A=[i];seen[i]=1
  for u in A:
   for v in G[u]:
    if not seen[v] and x[v]==d:seen[v]=1;A.append(v)
  pieces[d].append(A)
 bad=sum(len(a)>1 for a in pieces);whole=sum(len(a)==1 for a in counties.values())
 return dict(whole=whole,bad=bad,small=min(totals),large=max(totals),valid=not bad and L<=min(totals) and max(totals)<=U),pieces,totals
def repair(G,ids,p,x,k,L,U):
 a,D,w=audit(G,ids,p,x,k,L,U)
 if a['valid']:return x
 y=x.copy();pending=[]
 for d,B in enumerate(D):
  for A in sorted(B,key=lambda A:(sum(p[i] for i in A),len(A)),reverse=True)[1:]:
   w[d]-=sum(p[i] for i in A)
   for i in A:y[i]=-1
   pending.append(A)
 while pending:
  left=[]
  for A in pending:
   nb=Counter(y[j] for i in A for j in G[i] if y[j]>=0)
   if not nb:left.append(A);continue
   mass=sum(p[i] for i in A)
   d=min(nb,key=lambda a:(max(0,w[a]+mass-U),-min(mass,max(0,L-w[a])),-nb[a]))
   w[d]+=mass
   for i in A:y[i]=d
  if len(left)==len(pending):return None
  pending=left
 if L<=min(w) and max(w)<=U:return y
 return None
