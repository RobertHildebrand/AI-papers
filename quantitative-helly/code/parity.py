"""Exact enumeration of residue multisets up to affine basis normalization."""
from math import comb
from itertools import combinations, combinations_with_replacement
from collections import Counter
def excess(n,k):
    best=0
    for d in range(min(n,k-1)+1):
        basis=[0]+[1<<i for i in range(d)]
        for extra in combinations_with_replacement(range(1<<d),k-d-1):
            counts=Counter(a^b^c for a,b,c in combinations(basis+list(extra),3))
            score=0
            for t in counts.values():
                m=2
                while comb(m+1,3)<=t: m+=1
                score+=m-2
            best=max(score,best)
    return best
if __name__=='__main__':
    for n in range(2,8):
        print(n,[2**(n+1)+excess(n,k)-k for k in range(5,10)])
