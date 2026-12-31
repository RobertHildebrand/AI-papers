"""Check published counts, numerical consistency and plan hashes. Run with assertions."""
import csv, hashlib, itertools, json, lzma, statistics, zipfile
from pathlib import Path
if not __debug__: raise RuntimeError("Enable assertions")
def read(name):return list(csv.DictReader(Path('data',name+'.csv').open()))
def aggregate(rows,field):return sum(int(x[field]) for x in rows)
r=read('Results')
cases={x['case']:x for x in r}
assert len(cases)==len(r)==140
p=read('Frozen-140')
assert {t['case'] for t in p}==set(cases) and len(p)==140
for arm,solved,mean in [('sb',98,47.32),('new',140,3.10)]:
 assert aggregate(p,arm+'_proved')==solved
 assert round(statistics.mean(float(x[arm+'_proof_s'] or 120) for x in p),2)==mean
assert sum(float(x['new_proof_s'])<float(x['sb_proof_s']) for x in p if int(x['sb_proved']))==95
t=read('Trials')
assert len(t)==1680
assert len({(x['case'],x['seed'],x['group']) for x in t})==1680
assert len({(x['seed'],x['group']) for x in t})==12
fixed={x['case']:x for x in p}
for x in t:
 a=fixed[x['case']]
 assert x['whole']==x['upper']==x['optimum']==cases[x['case']]['whole']==a['optimum']
 assert x['start_sha256']==a['seed_sha256']
 assert int(x['proved']) and 0<float(x['proof_s'])<=120
assert [sum(int(x['attempts'])==i for x in t) for i in (1,2,3)]==[1675,4,1]
assert sum(int(x['start'])<int(x['optimum']) for x in t)==804
print('Primary proofs, paired and portfolio',98,140,len(t))
with zipfile.ZipFile('data/Plans.zip') as z:
 for x in r:
  assert int(x['counties'])-int(x['divided'])==int(x['whole'])
  assert int(x['unrestricted'])<=int(x['arc_lb'])<=int(x['lower'])<=int(x['upper'])<=int(x['arc'])<=int(x['start'])
  assert int(x['gap'])==int(x['upper'])-int(x['lower'])
  assert int(x['saved'])==int(x['start'])-int(x['upper'])
  raw=lzma.decompress(z.read(x['case']+'.xz'))
  assert hashlib.sha256(raw).hexdigest()==x['sha256']
assert sum(x['arc']==x['arc_lb'] for x in r)==79
assert sum(x['upper']==x['lower'] for x in r)==140
assert sum(x['upper']==x['unrestricted'] for x in r)==111
assert [aggregate(r,t) for t in ('lower','upper','gap')]==[5251, 5251, 0]
prior={a['case']:a for a in csv.DictReader(Path('deep/Results.csv').open())}
new=read('Followup')
assert len(new)==52 and {a['case'] for a in new}=={k for k,x in prior.items() if int(x['gap'])}
assert aggregate(new,'closed')==35
assert aggregate(new,'old_ub')-aggregate(new,'old_lb')==182
middle={a['case']:a for a in csv.DictReader(Path('tree/Results.csv').open())}
final=cases
cases=middle
for a in new:
 k=a['case']
 assert (a['old_lb'],a['old_ub'])==(prior[k]['lower'],prior[k]['upper'])
 assert (a['lower'],a['upper'])==(cases[k]['lower'],cases[k]['upper'])
 assert int(a['old_lb'])<=int(a['lower'])<=int(a['upper'])<=int(a['old_ub'])
 assert int(a['closed'])==(a['lower']==a['upper'])
cases={a['case']:a for a in csv.DictReader(Path('four/Results.csv').open())}
wave=read('Tree')
assert len(wave)==17 and aggregate(wave,'closed')==13
assert {a['case'] for a in wave}=={k for k,x in middle.items() if int(x['gap'])}
assert aggregate(wave,'old_ub')-aggregate(wave,'old_lb')==32
for a in wave:
 k=a['case']
 assert (a['old_lb'],a['old_ub'])==(middle[k]['lower'],middle[k]['upper'])
 assert (a['lower'],a['upper'])==(cases[k]['lower'],cases[k]['upper'])
 assert int(a['old_lb'])<=int(a['lower'])<=int(a['upper'])<=int(a['old_ub'])
 assert int(a['closed'])==(a['lower']==a['upper'])
assert sum(int(x['gap'])>0 for x in cases.values())==4
latest=final
final={a['case']:a for a in csv.DictReader(Path('regions/Results.csv').open())}
assert sum(int(x['gap'])>0 for x in final.values())==3
for k,x in latest.items():
 old=final[k]
 assert int(old['lower'])<=int(x['lower'])<=int(x['upper'])<=int(old['upper'])
 if k!='CA_CD':assert x['sha256']==old['sha256']
assert latest['CA_CD']['lower']==latest['CA_CD']['upper']=='42'
assert latest['FL_CD']['lower']=='23' and latest['KS_SH']['lower']=='92'
penalties=[int(x['upper'])-int(x['unrestricted']) for x in latest.values()]
assert [penalties.count(i) for i in range(5)]==[111,17,9,2,1] and sum(penalties)==45
for k,x in final.items():
 assert int(cases[k]['lower'])<=int(x['lower'])<=int(x['upper'])<=int(cases[k]['upper'])
 if k!='TX_SH':assert x['sha256']==cases[k]['sha256']
assert final['TX_SH']['upper']=='100' and cases['TX_SH']['upper']=='101'
bounds=json.loads(Path('four/bounds.json').read_text())
assert len(bounds)==len(json.loads(Path('four/sets/1.json').read_text()))==226
assert min(bounds)==int(final['FL_CD']['lower'])
cases=latest
records=list(csv.DictReader(Path('four/branches.csv').open()))
assert len(records)==250
assert sorted(int(x['index']) for x in records if x['worker'].startswith('p'))==list(range(226))
assert bounds==[max(int(x['lower']) for x in records if int(x['index'])==i) for i in range(226)]
assert bounds.count(23)==216 and [i for i,b in enumerate(bounds) if b==19]==[212]
for g in ['CD','SS','SH','']:
 R=[x for x in r if x['case'].endswith(g)]
 print(g or 'All',len(R),sum(int(x['gap'])==0 for x in R),[aggregate(R,f) for f in ('unrestricted','start','arc','lower','upper','saved','gap')])

# Consistency checks on final enumeration logs. See regions/ for full replay.
ks=Path('regions/kansas_counts.txt').read_text().splitlines()
assert ks.pop()=='Control passed at 92'
rows=[s.split() for s in ks]
assert len(rows)==len({tuple(r[:3]) for r in rows})==32
assert all(r[-1]=='False' for r in rows) and sum(int(r[3]) for r in rows)==1233416
fl=[s.split() for s in Path('regions/counts.txt').read_text().splitlines()]
assert sum(int(r[-2]) for r in fl if r[:1]==['FL_CD'] and r[2]=='21')==2409
assert all(r[-1]=='0' for r in fl)
tests=[s.rsplit(' ',3) for s in Path('regions/florida_counts.txt').read_text().splitlines()]
assert len(tests)==len({(g,h) for g,h,_,_ in tests})==1208
assert {int(g.split()[0]) for g,_,_,_ in tests}=={i for i,b in enumerate(bounds) if b<=22}
assert sum(int(n) for _,_,n,_ in tests)==39637 and all(k=='0' for _,_,_,k in tests)
