"""Exact rational lower and upper bounds on the one-row constant."""

import itertools, math, sympy as s
from fractions import Fraction as F

q, r, v = s.symbols("q r v")
# divide numerator and denominator by v
a = 1 - v + q * r * v
b = 1 + q * r * v
d = 1 - v + r * v
P = s.Poly(
    1000000 * (q * q * r * b * d + (1 - q) * (1 + q * r) * a * d)
    - 883704 * (q * r + (1 - q) * d) * a * b,
    q,
    r,
    v,
)
polynomial = P.as_expr()
for sub in [{r: r * (1 - v)}, {v: 1 - r * v}]:
    P = s.Poly(
        s.cancel(polynomial.subs(sub) / ((1 - v) ** 2 if r in sub else r**2)), q, r, v
    )
    deg = P.degree_list()
    idx = list(itertools.product(*(range(l + 1) for l in deg)))
    C = math.comb
    B = {
        i: sum(
            int(c) * math.prod(F(C(u, w), C(t, w)) for u, w, t in zip(i, j, deg))
            for j, c in P.terms()
        )
        for i in idx
    }

    def check(B, l):
        if min(B.values()) >= 0:
            return 1
        assert l < 100
        k = l % 3

        def split(side):
            def part(i):
                m = i[k] if side == 0 else deg[k] - i[k]
                return (
                    sum(
                        C(m, j) * B[i[:k] + (j + side * i[k],) + i[k + 1 :]]
                        for j in range(m + 1)
                    )
                    / 2**m
                )

            return {i: part(i) for i in idx}

        return check(split(0), l + 1) + check(split(1), l + 1)

    print("Nonnegative Bernstein boxes", check(B, 0))
Q, T, A = F(49084, 100000), F(8907, 10000), F(5856, 1000)
h = lambda x: x / (1 + x)
z = (Q * h(Q * T) + (1 - Q) * h(A + Q * T)) / (Q * h(T) + (1 - Q) * h(A))
print(z, float(z))
assert z < F(8837041, 10000000)
