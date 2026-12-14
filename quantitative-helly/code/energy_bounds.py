"""Integer upper bounds for c(n,k). Python 3.8+, no external dependencies."""
from math import comb
from sys import argv

def last_true(test):
    lo, hi = 0, 1
    while test(hi):
        lo, hi = hi, 2*hi
    while hi-lo > 1:
        mid = (lo+hi)//2
        if test(mid):
            lo = mid
        else:
            hi = mid
    return lo

def bounds(n,k):
    if n < 1 or k < 0:
        raise ValueError("Require n >= 1 and k >= 0.")
    N = 1 << n
    budget = comb(k,3)
    t = last_true(lambda m: N*comb(m,3) <= budget)
    triples = N*t + (budget-N*comb(t,3))//comb(t,2)-k
    C = N**5*k**4*(k-1)**2
    root = last_true(lambda u: u**8 <= C*(k*(k-1)+u))
    return triples, 3*N + root - k

if __name__ == '__main__':
    cases = [(int(argv[1]),int(argv[2]))] if len(argv)>1 else [
        (6,9),(8,64),(10,100),(12,256),(15,1024),(18,4096),
        (20,2**20),(24,2**24),(30,2**30),(48,2**48),(96,2**96)]
    print('n k triples energy')
    for n,k in cases:
        print(n,k,*bounds(n,k))
