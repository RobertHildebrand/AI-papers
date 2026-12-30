def prune(R,B):
 V=set(H)-B
 masks=[sum(1<<a for a in C-B) for C,p in R]
 while True:
  I={a:0 for a in V}
  for j,(C,p) in enumerate(R):
   for a in C-B:I[a]|=1<<j
  Ls=sorted(I.values(),key=int.bit_count)
  keep=[]
  for j,(C,p) in enumerate(R):
   z=0
   for a in C-B:z|=I[a]
   z&=~(1<<j)
   if all(q&~z for q in Ls):keep.append((C,p))
  if len(keep)==len(R) or not keep:return keep
  R=keep
