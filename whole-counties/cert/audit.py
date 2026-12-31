"""Verify the coverage, replay integer arguments, and classify each case."""
from primary import audit
from local import evaluate
from forced import prove
from partition import impossible
from linear import C,tree,validate
from choices import *
import lzma,subprocess
from congress import region
import fixed

def classify(name):
    assert audit(name)==C[name]
    G,w,k,L,U,b,E=instance(name)
    if name in ('FL_CD','CA_CD','IL_CD','KS_SH'):
        assert json.load(open('../four/reference.json'))[name[:2]]==ref[name[:2]]
        if name=='IL_CD':
            assert json.load(open('../tree/reference.json'))['IL']==ref['IL']
            assert (k,L,U,b,E)==(17,749909,757445,2,10)
            old=next(r for r in csv.DictReader(open('../tree/Results.csv')) if r['case']==name)
            assert [int(old[x]) for x in ('L','U','divided')]==[L,U,b]
            subprocess.run([sys.executable,'-B','integer.py'],cwd='../tree',check=True,stdout=subprocess.DEVNULL)
            return ['arithmetic']
        if name=='FL_CD':assert (k,L,U,b,E)==(28,765375,773067,10,23)
        if name=='KS_SH':assert (k,L,U,b,E)==(125,22328,24678,25,92)
        if name=='CA_CD':
            assert all(region(name,B) for B in C[name])
            return ['cover']
        return ['regional']
    if name=='NC_CD':
        subprocess.run([sys.executable,'-B','pivot.py'],check=True,stdout=subprocess.DEVNULL)
        return ['pivot']
    methods=[]
    for j,D in enumerate(C[name]):
        if name in ('NJ_CD','NY_CD','PA_CD'):
            assert region(name,D)
            methods.append('cover');continue
        if evaluate(name,D):methods.append('capacity');continue
        path=Path(f'fixed/{name}-{j}.xz')
        if path.exists():
            trees=json.loads(lzma.decompress(path.read_bytes()))
            for extra,t in zip(fixed.patterns(name,D),trees,strict=True):
                validate(fixed.model(name,D,extra),t)
            methods.append('fixed');continue
        if name in ('IA_SS','IN_SS','OH_CD','NE_SS','AL_SS') and prove(name,D):
            methods.append('forced');continue
        if name=='MD_CD' and impossible(name,D):
            methods.append('cover');continue
        p=Path(f'trees/{name}-{j}.xz')
        if p.is_file():
            t=json.loads(lzma.decompress(p.read_bytes()))
            validate(tree(name,D),t)
            methods.append('tree');continue
        for f in sorted(Path('trees').glob(f'{name}-{j}-*.xz')):
            pct=int(f.stem.split('-')[-1])
            validate(tree(name,D,pct),json.loads(lzma.decompress(f.read_bytes())))
            methods.append('tree')
            break
        else:methods.append('pending')
    return methods

if __name__=='__main__':
    assert len(C)==len(cases)==140 and set(C)==set(cases)
    for name in cases:
        print(name,len(C[name]),','.join(classify(name)),flush=True)
