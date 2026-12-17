"""Exhaust Lemma 7.1 on two small groups, checking exposure and mean counts."""
from itertools import product
from fractions import Fraction
from math import prod

def rank_ok(rows, indices):
    span = {0}
    for i in indices:
        w = sum((row[i] % 2) << j for j, row in enumerate(rows))
        if w in span:
            return False
        span |= {v ^ w for v in span}
    return True

def p(r,k):
    return prod((1 - Fraction(2**j, 2**r) for j in range(k)), start=Fraction(1))

def run(n, exponents):
    m = max(exponents)
    moduli = [2**j for j in exponents]
    D = prod(moduli)
    vectors = list(product(range(2**m),repeat=n))
    candidates = {}
    for s in vectors:
        lengths = [v.bit_length() for v in s]
        sets = [[i for i,h in enumerate(lengths) if h >= j] for j in range(1,m+2)]
        rs = [sum(e >= j for e in exponents) for j in range(1,m+1)]
        if any(len(idx)>r for idx,r in zip(sets,rs)):
            continue
        probability = prod(p(r,len(sets[j]))/p(r,len(sets[j+1])) for j,r in enumerate(rs))
        weights = [(1+n*2**m)**(m-h) for h in lengths]
        cost = lambda v: sum(a*b for a,b in zip(v,weights))
        competitors = [v for v in vectors if v!=s and cost(v)<=cost(s)]
        candidates[s] = sets,probability,competitors
    hits = dict.fromkeys(candidates,0)
    for rows in product(*(product(range(q),repeat=n) for q in moduli)):
        def image(s):
            return tuple(sum(a*b for a,b in zip(s,row)) % q for q,row in zip(moduli,rows))
        images = {s:image(s) for s in vectors}
        for s,(sets,_,competitors) in candidates.items():
            if all(rank_ok([row for row,e in zip(rows,exponents) if e>=j],idx)
                   for j,idx in enumerate(sets[:-1],1)):
                assert all(images[v]!=images[s] for v in competitors)
                hits[s]+=1
    for s,(_,probability,_) in candidates.items():
        assert hits[s]==D**n*probability
    print(n,moduli,D**n,"matrices,",sum(hits.values()),"exposure and rank checks passed")
if __name__ == "__main__":
    run(3,[1,2])
    run(2,[2,3])
