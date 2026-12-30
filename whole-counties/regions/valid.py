def valid(V,B,U,W,H):
 # Cost counts only WHOLE vertices, so reaching through a divided county resets the budget.
 a=V&B
 if not a:return True
 reach={i:{i} for i in a}
 seen=set(a)
 for i in a:
  dist={j:0 if j==i else U+1 for j in V}
  for _ in V:
   for j in V-a|{i}:
    for t in H[j]:
     if t in V:dist[t]=min(dist[t],dist[j]+(0 if t in B else W[t]))
  low={t for t in V if dist[t]<=U}
  seen|=low;reach[i]|=a&low
 start={min(a)}
 for _ in a:start.update(set.union(*(reach[x] for x in start)))
 return start==a and seen==V
