"""Exact, finite truss assembly with persistent full-joint grips.
Python 3.10+, standard library. See README for the input semantics.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
import json, hashlib, heapq, math, sys, argparse, time
from pathlib import Path

def need(ok,msg='invalid certificate or data'):
    if not ok: raise ValueError(msg)

def rational(x): return F(str(x))
def digest(d):return hashlib.sha256(json.dumps(d,sort_keys=True,separators=(',',':')).encode()).hexdigest()

def solve_linear(K,p):
    # Positive pivots on the reduced symmetric PSD matrix are equivalent to rigidity.
    n=len(p)
    for i in range(n):
        if K[i][i]<=0:return None
        for j in range(i+1,n):
            if not K[j][i]:continue
            y=K[j][i]/K[i][i]
            for k in range(i+1,n):K[j][k]-=K[i][k]*y
            p[j]-=p[i]*y
    for i in range(n-1,-1,-1):
        p[i]=(p[i]-sum(K[i][j]*p[j] for j in range(i+1,n)))/K[i][i]
    return p

class Problem:
    def __init__(self,data):
        self.hash=digest(data)
        need(set(data)<=set('points anchors bars robots loads gravity_axis displacement max_utilization batch objective'.split()))
        self.P=[tuple(map(rational,p)) for p in data['points']]
        n=self.n=len(self.P);d=self.d=len(self.P[0]);self.A=set(data['anchors'])
        need(d in (2,3) and all(len(x)==d for x in self.P) and self.A<=set(range(n)) and self.A)
        self.g=data.get('gravity_axis',1);need(0<=self.g<d)
        self.p=[tuple(map(rational,row)) for row in data.get('loads',[[0]*d for _ in self.P])]
        need(len(self.p)==n and all(len(x)==d for x in self.p))
        self.bar=[];self.end=[]
        for i,j,b,w,t,c in data['bars']:
            need(0<=i<n and 0<=j<n and self.P[i]!=self.P[j])
            v=tuple(a-z for a,z in zip(self.P[i],self.P[j]))
            l2=sum(x*x for x in v);b,w,t,c=map(rational,(b,w,t,c))
            need(min(b,t,c)>0 and w>=0)
            row={i*d+k:x for k,x in enumerate(v) if x}
            row.update({j*d+k:-x for k,x in enumerate(v) if x})
            self.bar.append((row,b,w,l2,t*t,c*c));self.end.append({i,j})
        m=self.m=len(self.bar);need(m>0)
        self.R=len(data['robots']);need(self.R>0)
        self.fleet=[]
        for r in data['robots']:
            need(set(r)<=set('grip joints bars'.split()))
            G=rational(r['grip']);nodes=set(r.get('joints',range(n)));es=set(r.get('bars',range(m)))
            need(G>=0 and nodes<=set(range(n)) and es<=set(range(m)))
            self.fleet.append((G,nodes,es))
        self.limit=rational(data.get('max_utilization',1));self.box=rational(data['displacement'])
        self.batch=data.get('batch',1)
        self.obj=data.get('objective','peak')
        need(type(self.batch)==int and 1<=self.batch<=self.R and self.box>=0 and self.limit>=0 and self.obj in ('peak','rounds'))
        self.start=(0,)+(-1,)*self.R;self.goal=((1<<m)-1,)+(-1,)*self.R

    def members(self,s):
        while s:
            b=s & -s;yield b.bit_length()-1;s-=b
    def active(self,s):
        return self.A.union(*(self.end[i] for i in self.members(s)))

    @lru_cache(maxsize=100000)
    def mechanics(self,s,held):
        n,d=self.n,self.d
        active=self.active(s)
        free=sorted(active-self.A-set(held))
        if d*len(free)>s.bit_count():return None
        D=[i*d+k for i in free for k in range(d)]
        pos={j:i for i,j in enumerate(D)}
        K=[[F(0)]*len(D) for _ in D]
        p=[a for x in self.p for a in x]
        for e in self.members(s):
            row,b,w,*_=self.bar[e]
            for u in self.end[e]:p[u*d+self.g]-=w/2
            a=[(pos[i],x) for i,x in row.items() if i in pos]
            for i,x in a:
                for j,y in a:K[i][j]+=b*x*y
        sol=solve_linear(K,[p[i] for i in D])
        if sol is None or max(map(abs,sol),default=0)>self.box:return None
        u=dict(zip(D,sol));z=F(0);res=[-a for a in p]
        for e in self.members(s):
            row,b,_,l2,t2,c2=self.bar[e]
            v=b*sum(a*u.get(i,0) for i,a in row.items())
            z=max(z,v*v*l2/(t2 if v>=0 else c2))
            for i,a in row.items():res[i]+=v*a
        need(all(not res[i] for i in D),'equilibrium failure')
        if z>self.limit**2:return None
        return z,{i:max(abs(res[i*d+j]) for j in range(d)) for i in held}

    def cost(self,q):
        x=self.mechanics(q[0],tuple(sorted(i for i in q[1:] if i>=0)))
        if x is None:return None
        z,r=x
        return None if any(h>=0 and r[h]>self.fleet[b][0] for b,h in enumerate(q[1:])) else z

    def moves(self,q):
        s=q[0];H=q[1:];active=self.active(s)
        # Release any nonempty set simultaneously. No direct transfers or regripping.
        occupied=[j for j,h in enumerate(H) if h>=0]
        for k in range(1,len(occupied)+1):
            for ids in combinations(occupied,k):
                yield (s,)+tuple(-1 if j in ids else h for j,h in enumerate(H)),('release',ids)
        # Parallel operations always attach to the pre-round structure.
        choices=[]
        for j,(g,nodes,bars) in enumerate(self.fleet):
            opts=[]
            for e in sorted(bars):
                ends=self.end[e]
                if s>>e&1 or not ends&active:continue
                fresh=ends-active
                if H[j]>=0 and (H[j] not in ends or fresh):continue
                if not fresh<=nodes:continue
                opts.append((e,next(iter(fresh),-1)))
            choices.append(opts)
        def assign(j0,mask,grip,ops,new):
            if len(ops)>=self.batch:return
            for j in range(j0,self.R):
                for e,a in choices[j]:
                    if mask>>e&1 or a in new:continue
                    G=grip if a==-1 else grip[:j]+(a,)+grip[j+1:]
                    b=mask|1<<e
                    op=ops+((j,e),)
                    yield (b,)+G,('add',op)
                    yield from assign(j+1,b,G,op,new if a<0 else new|{a})
        yield from assign(0,s,H,(),set())
    def extend(self,v,q,n,z):
        return max(v,z) if self.obj=='peak' else v+int(q[0]!=n[0])
    def bound(self):
        return self.cost(self.goal) if self.obj=='peak' else (self.m+self.batch-1)//self.batch

def search(P,budget=0,seconds=0):
    # Dijkstra labels. A heuristic is used only for tie breaking.
    t=time.monotonic();finish=P.cost(P.goal)
    ans={'sha256':P.hash,'objective':P.obj}
    if finish is None:return dict(ans,status='INFEASIBLE',reason='terminal')
    lb=P.bound();root=P.start
    Q=[(lb,0,0,0,root)];best={root:0};parent={};settled={}
    while Q:
        _,v,_,_,q=heapq.heappop(Q)
        if v!=best[q] or q in settled:continue
        if q==P.goal:
            path=[]
            while q!=root:
                q0,act=parent[q];path.append([list(q),act]);q=q0
            return dict(ans,status='OPTIMAL',value=str(v),path=path[::-1],
                        reason='bound' if v==lb else 'closure',
                        labels=[] if v==lb else [[list(a),str(b)] for a,b in settled.items() if b<v])
        if (budget and len(settled)>=budget) or (seconds and time.monotonic()-t>seconds):
            return dict(ans,status='UNKNOWN',settled=len(settled),lower_bound=str(max(lb,v)))
        settled[q]=v
        for n,act in P.moves(q):
            if n in settled:continue
            z=P.cost(n)
            if z is None:continue
            w=P.extend(v,q,n,z)
            if n not in best or best[n]>w:
                best[n]=w;parent[n]=q,act
                heapq.heappush(Q,(max(lb,w),w,-n[0].bit_count(),sum(i>=0 for i in n[1:]),n))
    return dict(ans,status='INFEASIBLE',reason='closure',labels=[[list(a),str(b)] for a,b in settled.items()])

def verify(P,c):
    need(c['sha256']==P.hash and c['objective']==P.obj)
    infeas=c['status']=='INFEASIBLE'
    if c['reason']=='terminal':
        need(infeas and P.cost(P.goal) is None);return
    if not infeas:
        need(c['status']=='OPTIMAL')
        q=P.start;v=0
        for state,act in c['path']:
            n=tuple(state)
            need(any(a==n and json.dumps(b)==json.dumps(act) for a,b in P.moves(q)),'illegal move')
            z=P.cost(n);need(z is not None,'failed mechanics')
            v=P.extend(v,q,n,z);q=n
        need(q==P.goal and v==F(c['value']),'incorrect objective')
        if c['reason']=='bound':
            need(P.bound()==v);return
    need(c['reason']=='closure')
    labels={tuple(q):F(x) for q,x in c['labels']}
    need(labels.get(P.start)==0 and P.goal not in labels)
    # Follow the supplied invariant from its root. Extra disconnected records are immaterial.
    reached={P.start};stack=[P.start]
    while stack:
        q=stack.pop()
        for n,_ in P.moves(q):
            z=P.cost(n)
            if z is None:continue
            w=P.extend(labels[q],q,n,z)
            if infeas or w<v:
                need(n in labels and labels[n]<=w,'closure failure')
                if n not in reached:stack.append(n);reached.add(n)
    need(reached==set(labels),'unreachable records')

def main():
    a=argparse.ArgumentParser()
    a.add_argument('instance');a.add_argument('proof');a.add_argument('--check',action='store_true')
    a.add_argument('--states',type=int,default=0);a.add_argument('--seconds',type=float,default=0)
    args=a.parse_args()
    P=Problem(json.loads(Path(args.instance).read_text(),parse_float=str))
    out=Path(args.proof)
    if args.check:c=json.loads(out.read_text())
    else:
        c=search(P,args.states,args.seconds)
        out.write_text(json.dumps(c,indent=1))
    if c['status']!='UNKNOWN':verify(P,c)
    else:need(not args.check,'UNKNOWN is not a certificate')
    print(args.instance,c['status'],c.get('reason',''),len(c.get('labels',[])), 'states in proof',
          (math.sqrt(float(F(c['value']))) if P.obj=='peak' else int(c['value'])) if 'value' in c else '')
if __name__=='__main__':main()
