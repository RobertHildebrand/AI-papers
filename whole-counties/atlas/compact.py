"""Projected, water-inclusive boundary statistics from unsimplified TIGER rings."""
from render import *
import shapely as sh
from math import pi
def measure(path):
    a=path.vertices
    ix=np.flatnonzero(path.codes[1:]!=MP.MOVETO)
    x,y=a[ix].T;u,v=a[ix+1].T
    area=abs((x*v-y*u).sum())/2
    perimeter=np.hypot(x-u,y-v).sum()
    hull=sh.convex_hull(sh.linestrings(a))
    radius=sh.minimum_bounding_radius(hull)
    scores=(4*pi*area/perimeter**2,area/(pi*radius**2),area/hull.area)
    assert all(0<s<=1.00000001 for s in scores),scores
    return [area,perimeter,*scores]
F=['area_km2','perimeter_km','polsby_popper','reock','convex_hull_ratio']
C={}
with (out/'compactness.csv').open('w') as f:
    writer=csv.writer(f,lineterminator='\n')
    writer.writerow(['case','district',*F])
    for s in sorted(refs):
        data=readrings(s)
        total=sum(measure(p)[0] for p in data['county'])
        for key in data:
            if key not in rows:continue
            scores=[measure(p) for p in data[key]]
            assert abs(sum(a[0] for a in scores)-total)<.01
            C[key]=[[round(x,6) for x in a] for a in scores]
            for i,a in enumerate(C[key],1):writer.writerow([key,i,*a])
        print(s,flush=True)
assert set(C)==set(rows)
for s in sorted(refs):
    (out/'vectors'/(s+'.metrics.json')).write_text(json.dumps({k:C[k] for k in C if k.startswith(s)},separators=(',',':')))
with (out/'shape-summary.csv').open('w') as f:
    writer=csv.writer(f,lineterminator='\n')
    writer.writerow(['case',*(stat+'_'+key for key in F[2:] for stat in ('mean','min','median','max'))])
    for key,A in sorted(C.items()):
        writer.writerow([key,*(round(fn(v),6) for v in list(zip(*A))[2:] for fn in (np.mean,min,np.median,max))])
