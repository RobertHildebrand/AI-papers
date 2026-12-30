exec(open('pool.py').read().rsplit('if __name__',1)[0])
def region(i,j,sec):
 global H,W
 setup(rows[i]);B=set(json.load(open(f'sets/{i}.json'))[j])
 small=({3,5,7,10,11,16,17,22,24,28,31,44,45,46,50,51,52,56,57} if i==0 else (set(H)-{0,1,2,5,6,8,9,10,15,20,21,24,36,42,43,49,53,57,58,63,65,66,69,95,98,102,103}))-B
 dummy={};T=H.copy()
 for V in nx.connected_components(H.subgraph(small)):
  if len(V)<2:continue
  a=min(V);ext=set().union(*(H[v] for v in V))-V
  dummy[a]=(len(V),sum(bool(set(H[v])-V) for v in V))
  T.remove_nodes_from(V-{a});T.add_edges_from((a,b) for b in ext)
  W[a]=sum(W[v] for v in V)
 H=T;B=B|dummy.keys()
 R=gen(H,W,B,L,U,1,50000)
 print(len(R),dummy)
 b,sol=flow(B,R,cap-1,sec,dummy)
 print('BOUND',j,b,len(R),sorted(B-D-dummy.keys()),[sorted(V) for V in set(map(frozenset,sol))])
if __name__=='__main__':region(*map(int,sys.argv[1:]))
