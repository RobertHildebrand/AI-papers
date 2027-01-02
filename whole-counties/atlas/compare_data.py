"""Run in the atlas build directory with the paired benchmark input ZIP."""
import build,render,sys,json,gzip,hashlib,lzma,csv,zipfile
from pathlib import Path
import numpy as np
from paths_svg import path
from collections import defaultdict
dest=build.out/'baseline'
dest.mkdir(exist_ok=True)
build.cache=render.cache=Path('cache/baseline')
build.cache.mkdir(parents=True,exist_ok=True)
def table(file):
    with (build.root/'data'/file).open() as f:return {r['case']:r for r in csv.DictReader(f)}
bench=table('Frozen-140.csv')
inputs=zipfile.ZipFile(sys.argv[1])
def seed(key):
    raw=lzma.decompress(inputs.read('replaydata/'+key))
    assert hashlib.sha256(raw).hexdigest()==bench[key]['seed_sha256']
    return np.frombuffer(raw,'<u2')
def state(s):
    if not (build.cache/(s+'.bin')).exists():build.prep(s,seed)
    data=render.readrings(s)
    a=np.load(build.cache/(s+'.npz'))
    county=a['counties'];pop=a['pop'];fips=build.refs[s][0]
    if 'replaydata/'+s in inputs.namelist():
        assert np.array_equal(np.frombuffer(lzma.decompress(inputs.read('replaydata/'+s)),'<u4'),pop)
    for key in [k for k in bench if k[:2]==s]:
        r=build.rows[key];x=seed(key);y=build.labels(key)
        totals=np.bincount(x,weights=pop)
        assert len(x)==len(y)==len(pop) and len(totals)==int(r['k']) and min(totals)>=int(r['L']) and max(totals)<=int(r['U'])
        pieces=[];changes=[]
        for i,ids in enumerate(np.split(np.arange(len(x)),np.flatnonzero(np.diff(county))+1)):
            u,v=x[ids],y[ids]
            pairs=np.unique(u.astype('int64')*len(totals)+v)
            m,n=len(np.unique(u)),len(np.unique(v))
            # Identical within-county partitions iff occupied pairs form a bijection.
            changes.append([m-1,n-1,bool(len(pairs)!=m or m!=n)])
            for d in np.unique(u):
                z=ids[u==d]
                pieces.append([fips[i],int(d)+1,int(pop[z].sum()),len(z)])
        assert len(changes)==len(fips)
        assert sum(c[0]==0 for c in changes)==int(bench[key]['start'])
        assert sum(c[1]==0 for c in changes)==int(r['whole'])
        assert sum(c[0] for c in changes)==int(r['unrestricted']),key
        assert sum(c[1] for c in changes)==int(r['upper'])
        result=dict(identical=bool(np.array_equal(x,y)),paths=[path(p) for p in data[key]],colors=render.colors(data[key]),pieces=pieces,changes=changes)
        (dest/(key+'.bin')).write_bytes(gzip.compress(json.dumps(result,separators=(',',':')).encode(),mtime=0,compresslevel=6))
        print(key,flush=True)
if __name__=='__main__':
    for s in sys.argv[2:] or sorted(build.refs):state(s)
