"""Reconstruct and check a translated and modular cutting-plane proof."""
import json
import lzma
from pathlib import Path
from replay import build
from linear import validate
from cuts import strengthen
from rounding import modular
from tighten import tighten
from shift import shifted

def proof(r):
    return Path('cuts')/(r['case']+'-'+r['choice']+'.xz')

def verify(r):
    M=build(r)
    data=json.loads(lzma.decompress(proof(r).read_bytes()))
    size=data['group_size']
    assert type(size)==int and 1<=size<=5 and r['model'] in ('tree','pruned')
    strengthen(M,size)
    assert type(data['propagate'])==bool
    if data['propagate']:
        assert tighten(M)
    for spec in data['cuts']:
        M.eq.append(shifted(M,spec) if len(spec)==3 else modular(M,spec))
    validate(M,data['tree'])
    def count(t):
        if len(t)==4 and type(t[0])==int:return count(t[2])+count(t[3])
        return 1
    shifted_count=sum(len(s)==3 for s in data['cuts'])
    return shifted_count,len(data['cuts'])-shifted_count,count(data['tree'])

def audit_one(r):
    j=int(r['choice'])
    if r['model']=='cluster':
        import components
        assert r['case']=='CA_SS' and j in (5,7)
        actual=list(components.check(j))
        expected=[tuple(map(int,line.split())) for line in Path('components.txt').read_text().splitlines()]
        assert actual==[row for row in expected if row[0]==j]
        return [r['case'],j,'components','','','',len(actual),'components.txt']
    return [r['case'],j,'cuts',*verify(r),'',str(proof(r))]

def check_all(records,write=False,workers=4):
    import csv
    from concurrent.futures import ProcessPoolExecutor
    assert len(records)==272 and len({r['case'] for r in records})==30
    assert {proof(r) for r in records if r['model']!='cluster'}==set(Path('cuts').glob('*.xz'))
    with ProcessPoolExecutor(workers) as pool:
        rows=sorted(pool.map(audit_one,sorted(records,key=lambda r:r['model']!='cluster')))
    table=[['case','choice','method','translated','modular','leaves','patterns','file']]+rows
    target=Path('portable.csv')
    if write:
        with target.open('w') as f:csv.writer(f,lineterminator='\n').writerows(table)
    with target.open() as f:assert list(csv.reader(f))==[list(map(str,row)) for row in table]
    print('Verified',len(rows),'exclusions in',len(set(r[0] for r in rows)),'instances',flush=True)
    return {(r[0],r[1]):r[2] for r in rows}

if __name__=='__main__':
    import csv,sys
    with open('repeats.csv') as f:check_all(list(csv.DictReader(f)),'--write' in sys.argv)
