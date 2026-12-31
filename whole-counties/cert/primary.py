from choices import *
from separators import conflict,unique_exit
def audit(name):
    G,w,k,L,U,b,E=instance(name)
    A=choices(name)
    cuts={'FL_CD':[{65},{33,50,52,39,25,59,63}], 'FL_SH':[{56}], 'NJ_CD':[{2,12},{2,14},{0,3,7}], 'VA_SH':[{68},{78}], 'MO_SH':[{34,71,77,99}], 'OK_SH':[{17,20}], 'FL_SS':[{45}]}
    for S in cuts.get(name,[]):
        assert all(w[i]<=U for i in S) and conflict(G,w,k,L,U,S)
        A=[d for d in A if S.intersection(d)]
    if name in ('FL_CD','KS_SH'):
        j=1 if name=='FL_CD' else 2
        old=json.loads(Path(f'../four/sets/{j}.json').read_text())
        assert all(d in old for d in A)
        if j==1:assert sorted(old)==[d for d in choices(name) if 65 in d and len(d)==b]
        else:assert sorted(old)==A
    C=[d for d in A if unique_exit(G,w,L,U,d)]
    assert C and all(len(d)==b for d in C)
    return C
if __name__=='__main__':
    data={n:audit(n) for n in cases}
    print(len(data),sum(map(len,data.values())))
    Path('candidates.json').write_text('{\n'+',\n'.join(json.dumps(n)+':'+json.dumps(D) for n,D in data.items())+'\n}\n')
