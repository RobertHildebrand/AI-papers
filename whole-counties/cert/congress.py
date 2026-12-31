from rows import *
import subprocess
from functools import lru_cache

def region(name,B):
    G,w,k,L,U,b,E=instance(name)
    D=set(B)
    assert k*(U-L)<L and len(G)<127
    @lru_cache(None)
    def eligible(v,q,e):
        if q==1:return True
        A=[i for i in range(len(w)) if v>>i&1]
        anchors=sorted(set(A)&D)
        if len(A)>63 or not 1<=len(anchors)<=10:return True
        data=f'{len(A)} {len(anchors)} {q} {e} {L} {U}\n'
        for i in A:
            code=sum(1<<j for j,t in enumerate(A) if t in G[i])
            data+=f'{w[i]} {anchors.index(i) if i in D else -1} {code}\n'
        out=subprocess.run(['./hallcheck'],input=data,text=True,capture_output=True,check=True)
        return int(out.stdout.split()[0])!=0
    total=0
    for h in range(k-E+1,b+sum(p for i,p in enumerate(w) if i not in D)//L+1):
        e=E-1-k+h
        data=f'{L} {U} {len(w)} {k} {h}\n'
        for i,p in enumerate(w):
            code=sum(1<<j for j in G[i] if i in D or j in D or p+w[j]<=U)
            data+=f'{p} {max(1,(p-1)//U) if i in D else 0} {code}\n'
        out=subprocess.run(['./wide',str(e)],input=data,text=True,capture_output=True,check=True)
        candidates=out.stdout.splitlines()
        assert int(out.stderr.split()[-1])==len(candidates)
        total+=len(candidates)
        for line in candidates:
            vals=list(map(int,line.split()))
            assert len(vals)==2*h
            if all(eligible(v,q,e) for v,q in sorted(zip(vals[::2],vals[1::2]),key=lambda x:x[0].bit_count())):return False
    return True
if __name__=='__main__':
    for name in sys.argv[1:]:
        for j,B in enumerate(C[name]):
            ans=region(name,B);print(name,j,ans,flush=True)
            assert ans
