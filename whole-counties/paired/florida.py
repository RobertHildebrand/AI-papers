import networkx as nx
def testFL(M):
 W={'12%03d'%v for v in [127,69,119,53,101,105,81]}
 H=M.H;L=M.L;U=M.U
 def mass(A):return sum(M.P[a] for a in A)
 def parts(w):
  if not w:yield [];return
  a=min(w)
  for q in parts(w-{a}):
   yield [{a}]+q
   for j in range(len(q)):yield q[:j]+[q[j]|{a}]+q[j+1:]
 R=set(H)-W;cc=list(nx.connected_components(H.subgraph(R)))
 def passes(G):
  if any(mass(A)>U or not A<=nx.node_connected_component(H.subgraph(R|A),min(A)) for A in G):return False
  lo=hi=len(G)
  for C in cc:
   x=y=mass(C)
   for A in G:
    touch=set(nx.node_boundary(H,A))-W
    if touch&C:x-=U-mass(A)
    if touch<=C:y-=max(0,L-mass(A))
   a=max(0,(x+U-1)//U);b=y//L
   if a>b:return False
   lo+=a;hi+=b
  return lo<=M.k<=hi
 return W,sum(passes(g) for g in parts(W))
