"""Standalone assignment and statistics check. No GIS or solver dependencies."""
import array, csv, hashlib, io, lzma, sys, zipfile
from pathlib import Path
from collections import Counter
if not __debug__:raise RuntimeError('Run with assertions enabled')
here=Path(__file__).resolve().parent
def read(file):return list(csv.DictReader((here/file).open()))
reports={r['case']:r for r in read('plans.csv')}
cases=read('../data/Results.csv')
assert len(reports)==len(cases)==140
for r in cases:assert all(reports[r['case']][k]==v for k,v in r.items())
D={(r['case'],int(r['district'])):r for r in read('districts.csv')}
C={(r['case'],r['county_fips']):r for r in read('counties.csv')}
I={(r['case'],r['county_fips'],int(r['district'])):r for r in read('intersections.csv')}
archive=zipfile.ZipFile(here/'../data/Plans.zip')
blocks=0
for s in sorted({k[:2] for k in reports}):
 with zipfile.ZipFile(here/'assignments'/(s+'.zip')) as z:
  tab=csv.reader(io.TextIOWrapper(z.open(s+'.csv')))
  h=next(tab);keys=h[2:]
  assert h[:2]==['GEOID20','POP20'] and sorted(keys)==sorted(k for k in reports if k[:2]==s)
  labels=[array.array('H') for k in keys];counts=Counter();pop=Counter();prev='';zero=0
  for line in tab:
   geo=line[0];p=int(line[1]);assert len(geo)==15 and geo.isdigit() and geo>prev and len(line)==len(h)
   prev=geo;zero+=p==0;blocks+=1
   for key,x,t in zip(keys,labels,line[2:]):
    j=int(t);x.append(j-1);a=(key,geo[:5],j);counts[a]+=1;pop[a]+=p
  for a,num in counts.items():
   r=I.pop(a);assert num==int(r['blocks']) and pop[a]==int(r['population'])
  for key,x in zip(keys,labels):
   if sys.byteorder=='big':x.byteswap()
   raw=x.tobytes();r=reports[key];k=int(r['k'])
   assert raw==lzma.decompress(archive.read(key+'.xz')) and hashlib.sha256(raw).hexdigest()==r['sha256']
   assert len(x)==int(r['blocks']) and zero==int(r['zero_pop_blocks'])
   assert (here/'maps'/(key+'.png')).read_bytes()[:8]==b'\x89PNG\r\n\x1a\n'
   bydistrict=Counter();bycounty=Counter();d=Counter();e=Counter()
   for (q,c,j),p in pop.items():
    if q==key:bydistrict[j]+=p;bycounty[c]+=p;d[c]+=1;e[j]+=1
   assert set(bydistrict)==set(range(1,k+1))
   assert sum(v==1 for v in d.values())==int(r['whole']) and sum(d.values())-len(d)==int(r['upper'])
   assert int(r['L'])<=min(bydistrict.values())==int(r['min_population'])
   assert int(r['U'])>=max(bydistrict.values())==int(r['max_population'])
   for j,p in bydistrict.items():
    row=D.pop((key,j));assert int(row['population'])==p and int(row['counties'])==e[j]
   for c,p in bycounty.items():
    row=C.pop((key,c));assert int(row['population'])==p and int(row['splits'])==d[c]-1
assert not I and not C and not D and blocks==8112224
print('Reconstructed all 140 plans across',blocks,'unique blocks. Use check_plans.py separately for graph connectivity.')
