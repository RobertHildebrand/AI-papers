"""Arithmetic checks only. The polygon minima are external inputs, not recomputed here."""
from fractions import Fraction as Q
# OEIS A089187, ordinary areas for n = 4,6,...,84.
even = [1,3,7,14,24,40,59,87,121,164,210,274,345,430,523,632,749,890,1039,1222,1412,1620,1838,2088,2357,2651,2953,3278,3612,4020,4439,4902,5387,5898,6418,6974,7557,8182,8835,9512,10218]
# OEIS A070911, twice areas for n = 3,5,...,25.
odd = [1,5,13,21,43,65,103,151,213,289,387,497]
def test():
    eq=[]
    for n in range(3,85):
        if n%2 == 0: U=2*even[(n-4)//2]
        elif n<=25: U=odd[(n-3)//2]
        else: U=2*even[(n-5)//2]+1
        assert 512*U >= 14*n**3, (n,U)
        if 512*U==14*n**3: eq.append(n)
    assert eq==[8]
    assert 12*(1-Q(16,255))**3 > Q(22,7)**2
    # Each residue class gives a polynomial of degree at most three.
    for t in range(4):
        for r,(b,c) in enumerate([(0,0),(864,72),(1080,135),(1656,395),(2304,800),(3168,1448)]):
            w=([6,3,4,3,6,2]*(t+1))[:6*t+r]
            assert 48*sum(i*i*x for i,x in enumerate(w,1))-sum(w)**3==1728*t*t+b*t+c
    print("Passed: 82 polygon sizes, large-n threshold, six polynomial identities.")
if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run without -O')
    test()
