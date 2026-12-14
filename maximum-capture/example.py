"""Reproduce Figure 1 after running bash build.sh."""
from fractions import Fraction
from itertools import combinations
import numpy as np
from test import run

sites = "ABC"
w = np.array([60., 40.], dtype=np.float64)
a = np.array([[4,0], [3,0.25], [0,2]], dtype=np.float64)
def exact(S):
    v = Fraction(0)
    for j in range(len(w)):
        t = sum(Fraction(float(a[i,j])) for i in S)
        v += int(w[j])*t/(1+t)
    return v

for k in (1,2):
    values = {S: exact(S) for S in combinations(range(len(a)),k)}
    for S, v in values.items():
        print("".join(sites[i] for i in S), v, round(float(v),2))
    for mode in [0,1,3]:
        r = run(w,a,k,mode,5.0)
        assert r['done'] and values[tuple(sorted(r['z']))]==max(values.values())
        assert abs(r['val']-float(max(values.values())))<1e-8
