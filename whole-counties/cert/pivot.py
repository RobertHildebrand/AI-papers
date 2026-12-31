from rows import *
import subprocess
name='NC_CD'
G,w,k,L,U,b,E=instance(name)
edges=ref['NC'][2]
assert k*(U-L)<L and sum(w)<=k*U and 2*U<2**31 and sum(w)<2**31
for B in C[name]:
    i,j=B
    assert b==2 and E==3 and w[i]>U and w[j]>U
    assert j not in G[i] and w[i]+w[j]+min(w[t] for t in G[i])>3*U
    data=f'{len(w)} {len(edges)} {L} {U} {i} {j}\n'+' '.join(map(str,w))+'\n'+''.join(f'{a} {b}\n' for a,b in edges)
    out=subprocess.run(['./pivot'],input=data,text=True,stdout=subprocess.PIPE,check=True)
    print(name,out.stdout.strip())
    assert out.stdout.split()[0]=='excluded'
