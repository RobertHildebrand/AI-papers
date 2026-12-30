from repair import repair,block_repair,environment
import networkx as nx
environment()
g=nx.path_graph(5)
y=[0,0,0,1,1]
p=[8,2,2,1,7]
assert repair(g,p,y,2,10,10,1.) and y==[0,0,1,1,1]
# Two leaves move together, neither would suffice alone.
g=nx.Graph([(0,1),(0,2),(1,3),(2,3)])
assert block_repair(g,[0,0,0,1],[10,2,3,5],[0,0,0,1],{0},2,10,10)==[0,1,1,1]
assert block_repair(g,[0,0,0,1],[10,2,3,5],[0,0,0,1],{1},2,10,10) is None
# A donor articulation vertex cannot move even if its population fits.
g=nx.Graph([(0,1),(1,2),(1,3)])
assert block_repair(g,[0,0,0,1],[5,2,5,8],[0,0,0,1],{0},2,10,10) is None
print('All checks passed')
# Cross-check the rooted MIP on small graphs against exhaustive enumeration.
import itertools,random,time
from repair import assign
rng=random.Random(42071)
for n in range(5,10):
 for _ in range(12):
  H=nx.path_graph(n)
  for i,j in itertools.combinations(range(n),2):
   if rng.random()<.18:H.add_edge(i,j)
  p=[rng.randrange(0,6) for _ in range(n)]
  k=3;roots={i:i for i in range(k)}
  L=max(1,sum(p)//k-1);U=L+2
  def feasible(y):
   for d in roots:
    A=[i for i in H if y[i]==d]
    if y[d]!=d or not L<=sum(p[i] for i in A)<=U or not nx.is_connected(H.subgraph(A)):return False
   return True
  y=assign(H,p,roots,[i%k for i in H],L,U,time.perf_counter()+2)
  assert (y is not None)==any(feasible(tuple(range(k))+t) for t in itertools.product(range(k),repeat=n-k))
  if y:assert feasible(y)
print('60 rooted feasibility checks passed')
