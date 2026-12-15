"""Exact interval-cover certificate. No LP solver required."""
from fractions import Fraction as F
from pathlib import Path
table = []
for row in Path(__file__).with_name('weights.txt').read_text().splitlines():
    a,b,w = map(int,row.split())
    assert 1 <= a <= b <= 64 and w > 0
    table.append((a,b,F(w,10**9)))
for k in range(1,65):
    value = sum(w / ((b-a+k)//k) for a,b,w in table if a<=k<=b)
    assert value>=F(1,k), (k,value)
mass = sum(w for a,b,w in table)+F(2,65)
assert mass < F(7,4)
print('Certified total weight including tail:',mass,float(mass))
