"""Use whole-county cover equations to translate population rows before rounding."""
from collections import defaultdict
def shifted(M,spec):
    S,T,h=spec
    G,w,L,U,A,d,n,parents,whole,edges=M.data
    assert set(S)<=set(A) and len(S)==len(set(S)) and type(h)==int and h!=0
    u=U if h>0 else L
    v=h*(sum(w[i] for i in S)+sum(w[i] for i in T))
    r=v%u
    def c(p):return r*(p//u)+max(0,p%u+r-u)
    z=defaultdict(int)
    for i in S:
        for p,(j,) in whole[i]:z[j]+=p*h
    for i in T:
        for j in M.covers[i]:z[j]-=w[i]*h
    a={j:c(p) for j,p in z.items() if p and c(p)}
    for i in S:a[n[i]]=-h*r
    t=c(-abs(h)*(U//2))
    for (i,j),y in edges.items():
        if h<0:i,j=j,i
        if i in S and j not in S and t:a[y]=t
    return -r*(v//u+1),a
