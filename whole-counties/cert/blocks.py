"""Independent union-find check. Run from cert with the path to packed inputs."""
from choices import *
from array import array
import zipfile,lzma,hashlib
from itertools import accumulate
from collections import Counter
assert sys.byteorder=='little'
root=Path(sys.argv[1])
plans=zipfile.ZipFile('../data/Plans.zip')
if (root/'RDH-adjacency.zip').exists():
    graphs=zipfile.ZipFile(root/'RDH-adjacency.zip')
    inputs=zipfile.ZipFile(root/'frozen140-inputs.zip')
def read(state):
    s=state.lower()
    if 'graphs' in globals():
        ids=[f'{i:015d}'.encode() for i in accumulate(array('Q',lzma.decompress(graphs.read(s+'.ids.xz'))))]
        pop=array('I',lzma.decompress(inputs.read('replaydata/'+state)))
        buf=graphs.read('packed/'+s+'.xz')
    else:
        values={}
        with zipfile.ZipFile(root/(s+'.zip')) as z:
            for line in z.open(s+'geo2020.pl'):
                a=line.rstrip(b'\r\n').split(b'|')
                if a[2]==b'750':values[a[9]]=int(a[-7])
        ids=sorted(values)
        pop=array('I',(values[i] for i in ids))
        buf=(root/'packed'/(s+'.xz')).read_bytes()
    header,data=lzma.decompress(buf).split(b'\n',1)
    meta=json.loads(header);n=len(ids)
    assert ids==sorted(set(ids)) and n==meta['n']==len(pop)
    assert hashlib.sha256(b''.join(ids)).hexdigest()==meta['sha']
    F,w,H=ref[state]
    assert sorted({i[:5].decode() for i in ids})==F
    lut={x.encode():j for j,x in enumerate(F)}
    county=[lut[i[:5]] for i in ids]
    totals=[0]*len(w)
    for j,p in zip(county,pop):totals[j]+=p
    assert totals==w
    offsets=array('I',data[n:n+4*meta['m']])
    assert sum(data[:n])==len(offsets)==meta['m']
    it=iter(offsets)
    src=array('I');dst=array('I');proj=set()
    for i,m in enumerate(data[:n]):
        for _ in range(m):
            j=i+next(it)
            assert i<j<n
            src.append(i);dst.append(j)
            if county[i]!=county[j]:proj.add((county[i],county[j]))
    assert proj=={tuple(sorted(e)) for e in H}
    return pop,county,src,dst

def verify(name,D,pop,county,src,dst):
    G,w,k,L,U,b,E=instance(name)
    raw=lzma.decompress(plans.read(name+'.xz'))
    assert hashlib.sha256(raw).hexdigest()==cases[name]['sha256']
    labels=array('H',raw)
    n=len(pop)
    assert len(labels)==n and set(labels)==set(range(k))
    part=list(range(n))
    def root(i):
        while part[i]!=i:
            part[i]=part[part[i]]
            i=part[i]
        return i
    components=n
    for i,j in zip(src,dst):
        if labels[i]!=labels[j]:continue
        a=root(i);c=root(j)
        if a!=c:part[a]=c;components-=1
    assert components==k
    mass=[0]*k;contacts=[set() for _ in w]
    for p,i,c in zip(pop,labels,county):
        mass[i]+=p;contacts[c].add(i)
    assert L<=min(mass)<=max(mass)<=U
    split=[i for i,a in enumerate(contacts) if len(a)>1]
    assert split in D and len(split)==b==len(w)-int(cases[name]['whole'])
    assert sum(len(a)-1 for a in contacts)==E
    print(name,n,len(src),min(mass),max(mass),len(w)-b,E,flush=True)
D=json.load(open('candidates.json'))
assert set(cases)==set(D) and len(cases)==140
for s in sorted(ref):
    buf=read(s)
    for name in cases:
        if name.startswith(s+'_'):verify(name,D[name],*buf)
