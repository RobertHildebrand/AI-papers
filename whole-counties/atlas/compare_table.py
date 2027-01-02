"""Cross-check the two vector layers and export all county differences."""
from pathlib import Path
import gzip,json,csv
from collections import defaultdict
def read(key):
    with gzip.open(key+'.bin') as f:return json.load(f)
plans=json.loads(Path('catalog.json').read_text())
assert len(plans)==140
with open('comparison.csv','w') as out:
    writer=csv.writer(out,lineterminator='\n')
    writer.writerow('case county_fips county population splits_A splits_B change_B_minus_A internal_change districts_A districts_B'.split())
    for key,p in sorted(plans.items()):
        a=read('baseline/'+key);b=read('vectors/'+key);counties=read('vectors/'+key[:2])
        groups=[]
        for plan in (a,b):
            pieces=defaultdict(dict)
            for c,d,pop,blocks in plan['pieces']:
                assert d not in pieces[c] and 1<=d<=int(p['k']) and blocks>0
                pieces[c][d]=(pop,blocks)
            assert len(plan['paths'])==len(plan['colors'])==int(p['k'])
            assert all(path.startswith('M') and path.endswith('Z') for path in plan['paths'])
            assert set(pieces)=={c[0] for c in counties}
            groups.append(pieces)
        for (c,name,_),(x,y,changed) in zip(counties,a['changes'],strict=True):
            u,v=[g[c] for g in groups]
            assert (len(u)-1,len(v)-1)==(x,y)
            assert x==y or changed
            assert x or y or not changed
            for i in (0,1):assert sum(t[i] for t in u.values())==sum(t[i] for t in v.values())
            note=('Became whole' if not y else 'Fewer splits') if x>y else ('Newly divided' if not x else 'More splits') if x<y else 'Redrawn, same count' if changed else 'Same internal boundaries'
            writer.writerow([key,c,name,sum(t[0] for t in u.values()),x,y,y-x,note,' '.join(map(str,sorted(u))),' '.join(map(str,sorted(v)))])
        for i,f in enumerate(('unrestricted','upper')):
            assert sum(t[i] for t in a['changes'])==int(p[f])
