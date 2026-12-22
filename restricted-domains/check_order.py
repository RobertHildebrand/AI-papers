"""Exact checks of the general rule for the two closed forms."""
from sector_score import score
from fractions import Fraction
for m in range(2,5):
    plus = [[0]+[int(i==j) for i in range(m)] for j in range(m)]
    upper = [[1]+[-x for x in row[1:]] for row in plus]
    order = plus+[upper[0]]+[[0,1]+[-int(i==j) for i in range(1,m)] for j in range(1,m)]
    for n in (2,3,10,10**20):
        for D,a in [(plus+upper,Fraction(m)),(order,Fraction(m*m+1,m+1))]:
            v=score([n,n*n]+[n]*(m-1),D,raw=True)
            e=v['power']*a
            assert e.denominator==1 and Fraction(v['value'])==n**int(e),(m,n,a,v)
    print('m =',m,'independent',m,'ordered',Fraction(m*m+1,m+1),'passed')
