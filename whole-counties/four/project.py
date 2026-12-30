exec(open('pool.py').read().rsplit('if __name__',1)[0])
def project(j,sec):
 global H,W
 setup(rows[1]);B=set(json.load(open('sets/1.json'))[j])
 small={0,1,2,3,6,9,11,13,16,17,18,19,21,22,28,30,31,32,35,36,37,38,44,53,54,60,61,62,64,66}-B
 dummy={};T=H.copy()
 for V in nx.connected_components(H.subgraph(small)):
  if len(V)<2:continue
  a=min(V);ext=set().union(*(H[v] for v in V))-V
  dummy[a]=(len(V),sum(bool(set(H[v])-V) for v in V))
  T.remove_nodes_from(V-{a});T.add_edges_from((a,b) for b in ext)
  W[a]=sum(W[v] for v in V)
 H=T;B=B|dummy.keys()
 R=gen(H,W,B,L,U,1,50000)
 b,sol=flow(B,R,cap-1,sec,dummy)
 print('BOUND',j,b,len(R),sorted(B-D-dummy.keys()))
 return b
if __name__=='__main__':
 j,n=map(int,sys.argv[1:])
 for i in range(j,226,n):project(i,32)
