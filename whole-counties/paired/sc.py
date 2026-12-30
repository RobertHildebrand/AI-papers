from functools import lru_cache
def check(M):
 F=sorted(M.P);p=[M.P[a] for a in F];L,U=M.L,M.U
 adj=[sum(1<<F.index(v) for v in M.H[a]) for a in F]
 def bits(s):
  while s:
   b=s&-s;s-=b;yield b.bit_length()-1
 def mass(s):return sum(p[i] for i in bits(s))
 def good(R,h):
  lo=hi=0
  while R:
   C=R&-R;fr=C
   while fr:
    b=fr&-fr;fr-=b
    add=adj[b.bit_length()-1]&R&~C
    fr|=add;C|=add
   R^=C;v=mass(C);a=(v+U-1)//U;b=v//L
   if a>b:return False
   lo+=a;hi+=b
  return lo<=h<=hi
 @lru_cache(None)
 def prove(R,h):
  if h==1:return L<=mass(R)<=U
  root=max(bits(R),key=lambda a:(p[a],-a))
  def grow(A,w,front,off):
   if w>=L and good(R^A,h-1) and prove(R^A,h-1):return True
   while front:
    b=front&-front;front-=b;i=b.bit_length()-1
    if w+p[i]<=U and grow(A|b,w+p[i],front|(adj[i]&R&~(A|off)),off):return True
    off|=b
   return False
  return grow(1<<root,p[root],adj[root]&R,0)
 ans=prove((1<<len(F))-1,M.k)
 return ans,prove.cache_info().misses
