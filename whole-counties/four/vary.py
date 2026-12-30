exec(open('enhanced.py').read().rsplit("if __name__",1)[0])
exec(('def test'+open('regional.py').read().split('def region')[1].split(' dummy=')[0]).replace('global H,W','global H,W,dummy,B')+'''
 if i==2:small={a for a in H if W[a]<U*.17}-B
 elif i==0:small=small|({a for a in H if W[a]<U*.085}-B)
 dummy={};T=H.copy()
 for V in nx.connected_components(H.subgraph(small)):
  if len(V)<2:continue
  a=min(V);ext=set().union(*(H[v] for v in V))-V
  dummy[a]=(len(V),sum(bool(set(H[v])-V) for v in V))
  T.remove_nodes_from(V-{a});T.add_edges_from((a,b) for b in ext)
  W[a]=sum(W[v] for v in V)
 H=T;B=B|dummy.keys()
 R=gen(H,W,B,L,U,1,60000)
 print('SIZE',len(R),dummy,flush=True)
 R=prune(R,B)
 print('KEPT',len(R),flush=True)
 return prep(B,R,lo,sec,dummy)
''')
if __name__=='__main__':
 i,j=map(int,sys.argv[1:])
 b,sol=test(i,j,280)
 print('BOUND',i,j,b,Counter(tuple(sorted(c)) for c in sol))
