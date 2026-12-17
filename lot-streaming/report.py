import csv,statistics as st
from fractions import Fraction as F
with open('times.csv') as f,open('mip.csv') as g,open('grid.csv') as h:
    rows=[]
    for a,b,c in zip(*map(csv.DictReader,(f,g,h)),strict=True):
        assert all(a[k]==b[k]==c[k] for k in ['U','t','m','p'])
        rows.append({**a,**b,**c})
assert len(rows)==90
for u in ('100','1000',None):
    group=[r for r in rows if not u or r['U']==u]
    solved=[r for r in group if r['status']=='0']
    def vals(k):return [float(r[k]) for r in group]
    print(u,'median joint, separate, paired ratio, max joint, wins, sum joint (us), sum separate (us), range ratios')
    print(*[st.median(vals(k)) for k in ('joint','separate','ratio')],max(vals('joint')),sum(x>1 for x in vals('ratio')),sum(vals('joint')),sum(vals('separate')), min(vals('ratio')),max(vals('ratio')))
    print('solved, incumbent matches, total seconds, paired median solved speedup',len(solved),sum(bool(r['incumbent']) and abs(float(r['incumbent'])-float(F(r['optimum'])))<1e-5 for r in group),sum(vals('seconds')),st.median(float(r['seconds'])*1e6/float(r['joint']) for r in solved) if solved else None)
    if u:
        for cond in ['<','=','>']:
            g=[r for r in group if ('<' if F(r['p'])<int(r['m']) else '=' if F(r['p'])==int(r['m']) else '>')==cond]
            print(cond,len(g),st.median(float(r['ratio']) for r in g))
