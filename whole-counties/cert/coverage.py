"""Verify coverage of the original archived lists and the released map in every case."""
from collections import defaultdict
from rows import *
old={}
for i,r in enumerate(csv.DictReader(open('../data/Tree.csv'))):
    name=r['case']
    A=json.load(open(f'../tree/sets/{i}.json'))
    assert len(A)==int(r['sets']) and all(d in A for d in C[name])
    old[name]=len(A)
assert len(old)==17
print('tree cases / old choices / remaining',len(old),sum(old.values()),sum(len(C[n]) for n in old))
seen=defaultdict(lambda:defaultdict(set))
for r in csv.DictReader(open('../atlas/intersections.csv')):
    seen[r['case']][r['county_fips']].add(r['district'])
for name in cases:
    F=ref[name[:2]][0]
    assert set(F)==set(seen[name])
    D=[i for i,x in enumerate(F) if len(seen[name][x])>1]
    assert D in C[name] and sum(len(v)-1 for v in seen[name].values())==int(cases[name]['upper'])
