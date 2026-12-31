"""Additional integer test of local supports. Build hallcheck.cpp first."""
import subprocess
from functools import lru_cache
from supports import L,U,W,hh,root,obstruction
import json
choices=list(map(set,json.load(open(root/'sets/1.json'))))

@lru_cache(None)
def allowed(C,A,q,e):
    if q==1:return True
    if obstruction(hh.subgraph(C),A):return False
    V=sorted(C)
    anchors=sorted(A)
    if len(V)>63 or not 1<=len(A)<=10:return True
    data=f'{len(V)} {len(A)} {q} {e} {L} {U}\n'
    for j in V:
        adj=sum(1<<i for i,t in enumerate(V) if t in hh[j])
        data+=f'{W[j]} {anchors.index(j) if j in A else -1} {adj}\n'
    result=subprocess.run(['./hallcheck'],input=data,text=True,capture_output=True,check=True)
    # Status 2 is a resource limit. It cannot eliminate a partition.
    return int(result.stdout.split()[0])!=0

def check(j,line,cut):
    a=list(map(int,line.split()))
    for v,q in sorted(zip(a[::2],a[1::2]),key=lambda x:x[0].bit_count()):
        C=frozenset(i for i in hh if v>>i&1)
        if not allowed(C,C&choices[j],q,cut+len(a)//2-28):return False
    return True
