"""Join evidence to the interactive catalog. Run in this directory after cert/verify.py."""
from pathlib import Path
import csv,json
def make(out):
    plans={r['case']:r for r in csv.DictReader((out/'plans.csv').open())}
    evidence={r['case']:r for r in csv.DictReader((out.parent/'cert/status.csv').open())}
    assert plans.keys()==evidence.keys() and len(plans)==140
    portable=list(csv.DictReader((out.parent/'cert/portable.csv').open()))
    assert len(portable)==272 and len({x['case'] for x in portable})==30
    starts={r['case']:r['seed_sha256'] for r in csv.DictReader((out.parent/'data/Frozen-140.csv').open())}
    for k,r in plans.items():
        r['identical']=starts[k]==r['sha256']
        subset=[x for x in portable if x['case']==k]
        r['proofs']=sum(x['method']=='cuts' for x in subset)
        r['leaves']=sum(int(x['leaves'] or 0) for x in subset)
        r['patterns']=sum(int(x['patterns'] or 0) for x in subset)
        t=evidence[k]
        assert (r['whole'],r['upper'])==(t['whole'],t['splits'])
        assert t['split_evidence']=='integer'
        r['evidence']=t['split_evidence']
    (out/'catalog.json').write_text(json.dumps(plans))
    return plans
if __name__=='__main__':make(Path('.').resolve())
