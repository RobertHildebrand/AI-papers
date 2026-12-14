"""Alternative exact audit directly in loads. No import from certify.py."""

import sympy as s
from math import comb
from fractions import Fraction as F

q, x, y = s.symbols("q x y")


def h(t):
    return t / (1 + t)


def ratio(q, t, a):
    return (q * h(q * t) + (1 - q) * h(a + q * t)) / (q * h(t) + (1 - q) * h(a))


g = s.Rational(883704089132, 10**12)
for T, A in [(x * y, x), (x, 1 / y), (1 / x, 1 / (x * y))]:
    f = q * h(q * T) + (1 - q) * h(A + q * T) - g * (q * h(T) + (1 - q) * h(A))
    p, d = s.cancel(f).as_numer_denom()
    assert all(c >= 0 for c in s.Poly(d, q, x, y).coeffs())
    P = s.Poly(p, q, x, y)

    # Homogenize each variable using the positive orthant parametrization.
    def transform(R, k, N, cases):
        D = {}
        for j, u in R.items():
            for a, b in cases(j[k], N - j[k]):
                key = j[:k] + (a,) + j[k + 1 :]
                D[key] = D.get(key, 0) + b * u
        return D

    R = {j: int(u) for j, u in P.terms()}
    sizes = P.degree_list()
    for k, N in enumerate(sizes):
        R = transform(R, k, N, lambda i, l: ((i + t, comb(l, t)) for t in range(l + 1)))

    def audit(R, depth=0):
        if min(R.values()) >= 0:
            return 1, depth
        assert depth < 180
        k = depth % 3
        N = sizes[k]
        # projective coordinate z -> z/(2+z) or 1+2z
        left = transform(
            R,
            k,
            N,
            lambda i, l: ((i + t, comb(l, t) * 2 ** (l - t)) for t in range(l + 1)),
        )
        right = transform(
            R, k, N, lambda i, l: ((t, comb(i, t) * 2**t) for t in range(i + 1))
        )
        a, b = audit(left, depth + 1)
        c, d = audit(right, depth + 1)
        return a + c, max(b, d)

    print(T, A, sizes, audit(R), flush=True)
# Optimizer search for a rational witness, verified by fraction arithmetic below
t, a, z = s.symbols("t a z")
B = ratio(z, t, a)
Z, T, A = s.nsolve(
    [s.diff(B, v) for v in (z, t, a)], (z, t, a), (0.49, 0.89, 5.856), prec=40
)
u, v, w = (F(round(float(i) * 10**10), 10**10) for i in [Z, T, A])
print(u, v, w, ratio(u, v, w))
assert (
    0 < u < 1
    and 0 < v < w
    and F(883704089132, 10**12) <= ratio(u, v, w) < F(883704089133, 10**12)
)
