"""Reproduce the two dimension plots. Columns give nth roots divided by sqrt(n)."""
from math import log, lgamma, pi, exp
def vol(n):
    return n*log(pi)/2-lgamma(1+n/2)
def data(n):
    from fractions import Fraction
    from math import comb
    g=log(sum(Fraction((j+1)*comb(n,j)*2**j,comb(n+j,j)) for j in range(n+1)))
    logd=(log(n)+(n-1)*log(n/(n-1)))/2
    f=lgamma(n+1)
    coefficients=[2*f+3*vol(n)+g,n*log(4)+2*(lgamma(2*n+1)-2*f)+g-vol(n),
                  log(2)+lgamma(n)+vol(n-1)-logd,f+vol(n)]
    return [exp(v/n)/n**0.5 for v in coefficients]
if __name__=='__main__':
    print('n,Mahler,Kuperberg,grid,continuous')
    for i in range(2,257):
        print(i,*data(i),sep=',')
