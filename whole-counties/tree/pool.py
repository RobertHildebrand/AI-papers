exec(open('tight.py').read().replace("def flow(B,R,cut,sec):","def flow(B,R,cut,sec,dummy):").replace('  m.addConstr(d>=max(2,(W[a]+U-1)//U))','''  m.addConstr(d>=max(1 if a in dummy else 2,(W[a]+U-1)//U))
  if a in dummy:
   m.addConstr(d<=dummy[a][0])
   m.addConstr(d-unit[a]<=dummy[a][1])''').replace("y.sum()+K-Q(pure)-S","y.sum()+K-Q(pure)-S-Q(Q(touch[a]) for a in dummy)"))
def pool(i,j,pct,sec=40):
 global H,W
 setup(rows[i]);B=set(json.load(open(f'sets/{i}.json'))[j])
 small={v for v in H if v not in B and W[v]<=U*pct/100}
 dummy={};T=H.copy()
 for V in nx.connected_components(H.subgraph(small)):
  if len(V)<2:continue
  a=min(V);ext=set().union(*(H[v] for v in V))-V
  dummy[a]=(len(V),sum(bool(set(H[v])-V) for v in V))
  T.remove_nodes_from(V-{a});T.add_edges_from((a,b) for b in ext)
  W[a]=sum(W[v] for v in V)
 H=T;B=B|dummy.keys()
 R=gen(H,W,B,L,U,1,50000)
 print('MODEL',rows[i]['case'],j,pct,len(dummy),len(H),len(R),flush=True)
 return flow(B,R,cap-1,sec,dummy)
if __name__=='__main__':
 for i in map(int,sys.argv[1:]):
  for pct in [5,10,15,20,25,30,40,50]:
   try:
    b,sol=pool(i,0,pct,12)
    print('RES',b,cap)
    if b>lo:json.dump([i,0,pct,b],open(f'pool/{i}.json','w'))
    break
   except OverflowError:pass
