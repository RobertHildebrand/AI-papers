import json,csv,itertools
from functools import lru_cache
def check(name,target):
 s,t=name.split('_')
 r=next(a for a in csv.DictReader(open('instances.csv')) if a['state']==s and a['type']==t)
 k,L,U=map(int,(r['k'],r['L'],r['U']))
 F,P,A=json.load(open('reference.json'))[s]
 D=[i for i,p in enumerate(P) if p>U];W=[i for i,p in enumerate(P) if p<=U]
 assert len(D)==3 and min(P)>0
 adj=[0]*len(P)
 for i,j in A:adj[i]|=1<<j;adj[j]|=1<<i
 def connected(c):
  v=c&-c;seen=v
  while v:
   b=v&-v;v^=b;new=adj[b.bit_length()-1]&c&~seen;seen|=new;v|=new
  return seen==c
 pure=[]; sets=[]
 def gen(pos,mask,w):
  if w>U:return
  if pos==len(W):
   if w>=L and connected(mask):pure.append(mask)
   if mask and w<=U:sets.append((mask,w))
   return
  j=W[pos];gen(pos+1,mask,w);gen(pos+1,mask|1<<j,w+P[j])
 gen(0,0,0)
 print(name,'pure',len(pure),'valid packs needed',k-target-3)
 allw=sum(1<<i for i in W)
 @lru_cache(None)
 def pack(rem):
  return max([0]+[1+pack(rem^a) for a in pure if rem&a==a])
 assert pack(allw)<=k-target-3+1
 # Cover residual whole counties by mixed districts, then fill any remaining
 # slots with districts supported entirely on the three oversized counties.
 by={i:[] for i in W};sizes=[P[i] for i in D];total=0;leaves=0
 for mask,w in sets:
  for t0 in range(3):
   for t1 in range(t0,3):
    if not connected(mask|1<<D[t0]|1<<D[t1]):continue
    for i in W:
     if mask>>i&1:by[i].append((mask,w,t0,t1))
 def assign(rem,n,room,counts,wts,pair):
  nonlocal leaves
  if n<0:return
  if rem:
   i=(rem&-rem).bit_length()-1
   for m,w,a,b in by[i]:
    if m&rem!=m:continue
    if a!=b:
     if room:assign(rem^m,n-1,0,counts,wts,(a,b,w))
    else:
     counts[a]+=1;wts[a]+=w
     assign(rem^m,n-1,room,counts,wts,pair)
     counts[a]-=1;wts[a]-=w
   return
  if room and n:
   for a,b in itertools.combinations(range(3),2):
    if connected(1<<D[a]|1<<D[b]):assign(0,n-1,0,counts,wts,(a,b,0))
  for x in range(n+1):
   for y in range(n-x+1):
    leaves+=1
    lo=hi=0
    for j,u in enumerate((x,y,n-x-y)):
     q=counts[j]+u;v=wts[j]+sizes[j]
     if pair and j in pair[:2]:
      if v<q*L:break
      lo+=max(0,v-q*U);hi+=min(sizes[j],v-q*L)
     elif not q*L<=v<=q*U:break
    else:
     if not pair or (lo+pair[2]<=U and hi+pair[2]>=L):raise ValueError('relaxation survives')
 def choose(rem,h,first):
  nonlocal total
  if h+pack(rem)<k-target-3:return
  if h>=k-target-3:
   total+=1;assign(rem,k-h,target+3-k+h,[0]*3,[0]*3,None)
  for i in range(first,len(pure)):
   m=pure[i]
   if rem&m==m:choose(rem^m,h+1,i+1)
 choose(allw,0,0)
 print('max pure',pack(allw),'packs',total,'tests',leaves,'lower bound',target+1)
if __name__=='__main__':
 for a,b in [('AZ_SH',24),('AZ_SS',24),('MD_CD',4)]:check(a,b)
