"""Arithmetic check independent of Lean. Run with Python 3 and assertions enabled."""
from fractions import Fraction as Q
from math import gcd
from functools import reduce
if not __debug__:
    raise RuntimeError("Enable assertions for this check")

# Each row is (ell, L, constant saving, Delta, H, Z) in the convention
# a ell <= b L - c + d Delta + h H + z Z.
two = (9041, 12524, 6966, -2816, 20, 0)
gamma = Q(41,519)
B = Q(20720,519)
step = Q(1,6670)
def three(g,loss):
    return (10481,14524,8166,20*B-576,-20*g,loss)
def combine(g,loss):
    row = tuple(g.numerator*a + g.denominator*b for a,b in zip(two,three(g,loss)))
    assert row[4]==0 and all(Q(y).denominator==1 for y in row)
    common=reduce(gcd,map(int,row))
    return tuple(int(v)//common for v in row)
base=combine(gamma,0)
fine=combine(gamma+step,Q(1,10))
assert base==(72629,100643,56547,0,0,0)
assert fine==(38759526679,53709604756,30177094554,-1461504,0,346173)
print("Uniform row",base)
print("Weighted row",fine)
assert (Q(61,5)+(1+gamma+step)*Q(667,10))**2 < 6640*(1+gamma+step)
for row,d in [(base,56028),(fine,29900156154)]:
    a,b,c,e,_,z=row
    assert 2*(b-a)==d and 2*d>=c-e
    assert 3*(b-a)>=c and b+e>0
assert Q(14524,10481)-Q(base[1],base[0])==Q(24313,761224549)
assert Q(base[1],base[0])-Q(fine[1],fine[0])==Q(159731073,2815065663169091)
def comparison(a,b,c,i,j,k):
    return (b*i-j*a,k*a-c*i)
assert comparison(10481,14524,8086,*base[:3])==(24313,5391013)
assert comparison(10481,14524,8166,*base[:3])==(24313,-419307)
assert comparison(*base[:3],*fine[:3])==(269361*593,-269361*10227)
assert base[0]*fine[5]==25142198817 and -base[0]*fine[3]==106147574016
for n in [3,17,18,282,11075]:
    bounds=[Q(b*n-c,a) for a,b,c in [(10481,14524,8166),base[:3],fine[:3]]]
    print("L=n, Z=0",n,"floors",[v.numerator//v.denominator for v in bounds])
print("PASS. Linear combinations, bridge savings, candidate differences and comparison thresholds.")
