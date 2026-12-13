"""Exact arithmetic for Appendix A. Run python3 example.py [dimension [count]]."""
from fractions import Fraction as Q
from math import ceil, prod
from itertools import combinations
import sys


def simplex(n):
    """Gradients and target from the equal-weight recursion in Lemma 7."""
    if n == 1:
        return [(Q(2),), (Q(-2),)], (Q(1, 2),)
    inner, target = simplex(n - 1)
    beta = Q(1, n + 1)
    vertices = [(1 / (1 + beta),) + (Q(0),) * (n - 1)]
    for v in inner:
        vertices.append(tuple(x / (1 - beta**2) for x in (-beta,) + v))
    return vertices, (1 + beta,) + target


def coordinates(columns, rhs):
    """Gauss-Jordan solution of a square nonsingular system."""
    rows = [list(row) + [x] for row, x in zip(zip(*columns), rhs)]
    for i in range(len(rows)):
        j = next(j for j in range(i, len(rows)) if rows[j][i])
        rows[i], rows[j] = rows[j], rows[i]
        rows[i] = [x / rows[i][i] for x in rows[i]]
        for j, row in enumerate(rows):
            if j != i:
                rows[j] = [x - row[i] * y for x, y in zip(row, rows[i])]
    return [row[-1] for row in rows]


def construct(n=3, m=9):
    if n < 3 or m < n + 2:
        raise ValueError("Use n >= 3 and m >= n + 2")
    p, target = simplex(n)
    assert all(sum(col) == 0 for col in zip(*p))
    homogeneous = [v + (Q(1),) for v in p]
    eta = Q(1)
    while any(min(coordinates(homogeneous,
              tuple(sign * eta * (i == j) for i in range(n)) + (Q(1),))) < 0
              for j in range(n) for sign in (-1, 1)):
        eta /= 2
    alpha = 4 / eta  # b = e_1 / 2
    N = ceil(3 * alpha)

    # The image of the moment curve is a vector polynomial of degree <= n.
    # Interpolate its first n+1 values instead of forming S explicitly.
    gradients = []
    for t in range(m):
        weights = [prod(Q(t - j, i - j) for j in range(n + 1) if j != i)
                   for i in range(n + 1)]
        v = tuple(alpha * sum(a * x for a, x in zip(weights, col))
                  for col in zip(*p))
        gradients.append(v)
    assert gradients[:n + 1] == [tuple(alpha * x for x in v) for v in p]
    directions = set()
    for u, v in combinations(gradients, 2):
        d = tuple(x - y for x, y in zip(u, v))
        scale = next(x for x in d if x)
        direction = tuple(x / scale for x in d)
        assert direction not in directions
        directions.add(direction)
    return target, eta, alpha, N, gradients


if __name__ == "__main__":
    dim = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    count = int(sys.argv[2]) if len(sys.argv) > 2 else 3 * dim
    a, eta, alpha, N, gradients = construct(dim, count)
    print("Auxiliary target:", *a)
    print(f"eta={eta}, alpha={alpha}, N={N}")
    for i, v in enumerate(gradients):
        print(i, *v)
    print(f"Checked {count*(count-1)//2} distinct chord directions.")
