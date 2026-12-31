"""Recompute all fixed-contact covers for the two component-model branches."""
from rows import C,instance
import subprocess

def check(j):
    G,w,k,L,U,b,E=instance('CA_SS')
    D=C['CA_SS'][j]
    m=[max(2,(v+U-1)//U) if i in D else 1 for i,v in enumerate(w)]
    edges=[(i,t) for i in range(len(w)) for t in G[i] if t>i]
    assert len(D)==b and sum(w)<10**8 and k*U<10**8
    assert E-1-sum(t-1 for t in m)==1
    for a in [-1]+D:
        data=[len(w),k,L,U,len(edges)]
        for i,p in enumerate(w):data.extend((p,m[i]+(i==a)))
        for e in edges:data.extend(e)
        out=subprocess.check_output(['./components'],input=' '.join(map(str,data)),text=True)
        status,nodes,rows=out.split()
        assert status=='excluded',(j,a,out)
        yield j,a,int(nodes),int(rows)

if __name__=='__main__':
    for j in [5,7]:
        for row in check(j):print(*row,flush=True)
