exec(open('bounds.py').read())
exec(open('prune.py').read())
def cuts(m,B,R,X,n,y,f,edges,dummy):
 Q=gp.quicksum
 # A component heavier than half capacity can never be an outgoing vertex.
 # A directed edge must fit at its parent. Bound all edges from a given neighbor by
 # the contacts with enough remaining space. Threshold inequalities also condition on
 # the witness used to cross a nonadjacent pair.
 T={a:[(x,C,p) for x,(C,p) in zip(X,R) if a in C] for a in B}
 for a,b in edges:
  direct=b in H[a]
  def witness(C,target):return any(target in H[z] for z in C)
  def avail(c):return Q(x for x,C,p in T[a] if p<=c)
  m.addConstr(y[a,b]+y[b,a]<=avail(U))
  # Outgoing subtrees of a must include at least the weight of their fragments.
  for h in [U//8,U//4,3*U//8,U//2]:
   m.addConstr(f[a,b]>=h*y[a,b]-Q((h-p)*x for x,C,p in T[a] if p<h))
   m.addConstr(f[a,b]<=h*y[a,b]+Q((min(U//2,U-p)-h)*x for x,C,p in T[b] if U-p>h))
  if not direct:
   # Match low-mass children or high-capacity parents, allowing the bridge on either end.
   for h in [U//8,U//4,3*U//8,U//2]:
    for k in [0,h,U//2]:
     m.addConstr(y[a,b]<=Q(x for x,C,p in T[a] if p<=U//2 and p<=(h if witness(C,b) else k))+Q(x for x,C,p in T[b] if U-p>(min(h,k) if witness(C,a) else h)))
 # Every subset A needs enough distinct districts for itself, plus every whole
 # county whose every covering option is anchored inside A.
 for d in [1,2,3,4]:
  for V in combinations(sorted(B),d):
   A=set(V)
   if d>1 and not nx.is_connected(adjacency.subgraph(A)):continue
   inside=[(a,b) for a,b in edges if a in A and b in A]
   covers=sum(W[a] for a in A)+sum(W[j] for j in forced if forced[j]<=A)
   req=math.ceil(covers/U)
   if req>sum(max(1 if a in dummy else 2,math.ceil(W[a]/U)) for a in A)-len(A)+1:
    m.addConstr(Q(x for a in A for x,C,p in T[a])-Q(y[e] for e in inside)>=req)
def prep(B,R,cut,sec,dummy):
 global adjacency,forced
 adjacency=nx.Graph();adjacency.add_nodes_from(B)
 forced={a:set() for a in H if a not in B}
 for C,p in R:
  for j in C-B:forced[j]|=C&B or {-1}
  for a in C&B:
   for j in C:
    for b in H[j]:
     if b in B and a!=b:adjacency.add_edge(a,b)
 return flow(B,R,cut,sec,dummy)
src=open('tight.py').read().replace('def flow(B,R,cut,sec):','def flow(B,R,cut,sec,dummy):').replace('max(2,(W','max(1 if a in dummy else 2,(W').replace('y.sum()+K-Q(pure)-S','y.sum()+K-Q(pure)-S-Q(Q(touch[a]) for a in dummy)').replace(' m.optimize()', ''' for a in dummy:
  m.addConstr(Q(touch[a])<=dummy[a][0]);m.addConstr(Q(touch[a])-unit[a]<=dummy[a][1])
 cuts(m,B,R,X,n,y,f,edges,dummy)
 m.optimize()''')
exec(src)
for name,fn in [('project','project'),('regional','region')]:
 code=open(name+'.py').read().split('def '+fn)[1].split(' R=gen')[0]
 exec('def '+fn+code+'''
 R=gen(H,W,B,L,U,1,50000)
 R=prune(R,B)
 print('SIZE',len(R),flush=True)
 return prep(B,R,lo,sec,dummy)
''')
if __name__=='__main__':
 i,j,sec=map(int,sys.argv[1:])
 b,sol=project(j,sec) if i==1 else region(i,j,sec)
 print('BOUND',i,j,b,Counter(tuple(sorted(c)) for c in sol))
