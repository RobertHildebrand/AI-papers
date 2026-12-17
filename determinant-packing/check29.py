"""Rational check of the cyclic run count in Appendix A. Standard library only."""
from fractions import Fraction as F
from math import comb, prod


def compositions(k):
    if not k:
        yield ()
    for i in range(1, k+1):
        for tail in compositions(k-i):
            yield (i,)+tail


def translation_bound(parts, q):
    used, count = 0, 1
    for length in sorted(parts, reverse=True):
        size = length + 1
        count *= max(0, q-size*used)
        used += size
    return F(count, prod(q-i for i in range(used)))


def expected(n, r):
    q = 2**r
    assert r < n <= q
    total = F()
    for k in range(1, r+1):
        frames = prod(q-2**i for i in range(k))
        check = F()
        for parts in compositions(k):
            c = len(parts)
            multiplicity = F(n, c)*comb(n-k-1, c-1)
            check += multiplicity
            total += multiplicity*frames*translation_bound(parts, q)/(q-1)
        assert check == comb(n, k)
    return total


if __name__ == '__main__':
    E = expected(29, 6)
    assert E > 3927
    # kappa_28 / kappa_29 is rational.
    volume_ratio = F(15*comb(30, 15), 4**15)
    lower = F(2, 29)*volume_ratio*F(3927, 64)*F(9994, 10000)**28
    squared = lower**2/(29*F(29, 28)**28)
    print('Expected count lower bound:', E)
    print('Conservative squared ratio:', float(squared))
    assert squared > F(102, 100)**2
