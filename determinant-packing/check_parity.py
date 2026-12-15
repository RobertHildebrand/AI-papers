"""Exact arithmetic for the n=30 counterexample. Python 3, standard library only."""
from fractions import Fraction as F
from math import comb, prod


def expected_supports(n, r):
    """Two equivalent counts: sequential independence, and ordered frames."""
    q = 2**r
    ans = F()
    probability = F(1)
    for k in range(1, r + 1):
        probability *= F(q - 2**(k - 1), q)
        frames = prod(q - 2**j for j in range(k))
        assert frames % (q - 1) == 0
        assert probability / (q - 1) == F(frames // (q - 1), q**k)
        ans += comb(n, k) * probability / (q - 1)
    return ans


def main():
    n, r, radius = 30, 6, 2000
    d = n - 1
    assert d < 6**2
    mean = expected_supports(n, r)
    assert mean == F(9430598535, 2097152)
    # kappa_29 / kappa_30 = 4^15 / (pi * binom(30,15)).
    vol_ratio_lower = F(4**15, comb(30, 15)) * F(7, 22)
    D_squared = n * F(n, d)**d
    boundary = F(radius - 6, radius)**d
    squared = (F(2, n) * vol_ratio_lower * mean / 2**r * boundary)**2 / D_squared
    assert squared > F(1115, 1000) > F(105, 100)**2
    print("Expected supports per selected vertex =", mean)
    print("Lower bound for squared ratio exceeds 1.115 (exact check).")
    print("Integer hull vertex count exceeds 1.05 times the proposed bound.")


if __name__ == "__main__":
    main()
