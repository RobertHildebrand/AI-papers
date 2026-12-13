"""Exact sample checks for the slope construction and diagonal flip."""
from fractions import Fraction as Q
from bisect import bisect_right
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O. The checks use assertions.")


def rigidity(b, knots, p):
    """Check affineness by open projections and uniqueness by rank."""
    # One variable per knot modulo one and two endpoint traces per open piece.
    m = len(knots)-1
    size = 3*m
    # A stratum has endpoints and two sparse vectors for evaluation there.
    intervals = list(zip(knots, knots[1:]))
    projected = {I: [] for I in intervals}
    strata = [(x, x, i % m, i % m) for i, x in enumerate(knots)]
    strata += [(x, y, m+2*i, m+2*i+1) for i, (x, y) in enumerate(intervals)]
    basis = {}

    def row(v):
        while v:
            k = min(v)
            if k not in basis:
                basis[k] = {i: a/v[k] for i, a in v.items()}
                return
            factor = v[k]
            for i, a in basis[k].items():
                v[i] = v.get(i, Q(0))-factor*a
                if not v[i]:
                    del v[i]

    row({0: Q(1)})
    # Ordered cells suffice up to coordinate permutation since we use triples.
    from itertools import combinations_with_replacement
    for box in combinations_with_replacement(strata, 3):
        lo = sum(a for a, _, _, _ in box)
        hi = sum(c for _, c, _, _ in box)
        for j in range(3):
            total = b+j
            if not (lo < total < hi or lo == hi == total):
                continue
            # Vertices of box intersected by sum = total.
            vertices = set()
            for i in range(3):
                k, l = (i+1) % 3, (i+2) % 3
                for x, y in product(box[k][:2], box[l][:2]):
                    z = total-x-y
                    if box[i][0] <= z <= box[i][1]:
                        v = [None]*3
                        v[i], v[k], v[l] = z, x, y
                        vertices.add(tuple(v))
            assert vertices
            full = all(a < c for a, c, _, _ in box)
            for v in vertices:
                cost, vec = Q(0), {}
                for x, (a, c, left, right) in zip(v, box):
                    sign = 0 if a == c else (1 if x == a else -1 if x == c else 0)
                    cost += p(x, sign)
                    t = (x-a)/(c-a) if a != c else Q(0)
                    for index, weight in [(left, 1-t), (right, t)]:
                        if weight:
                            vec[index] = vec.get(index, Q(0))+weight
                assert cost >= 1
                if cost == 1:
                    row(vec)
                else:
                    full = False
            if full:
                for i, (a, c, _, _) in enumerate(box):
                    left = min(v[i] for v in vertices)
                    right = max(v[i] for v in vertices)
                    projected[a, c].append((left, right))
                    # Symmetry transports affineness, including across a seam.
                    start = (b-right) % 1
                    stop = start+(right-left)
                    for u, v in intervals:
                        if max(start, u) < min(stop, v):
                            projected[u, v].append((max(start, u), min(stop, v)))
    for (a, c), segments in projected.items():
        end = a
        for left, right in sorted(segments):
            if left == a or left < end:
                end = max(end, right)
        assert end == c, (a, c, end)
    assert len(basis) == size, (len(basis), size)


def example(b, stages, terminal):
    # Point values and left/right traces. Insert new left pieces from outside in.
    a, r = b, Q(1)
    F = {Q(0): Q(0), b/2: Q(1, 2)}
    for j in range(1, stages+1):
        d = a/5
        h = r*d/b
        new = j+1 if terminal else 2-Q(1, 2**j)
        a = r*d/new
        F[d] = F[a] = h
        r = new
    jump = Q(0)
    if terminal:
        F[a/5] = jump = r*a/(5*b)
    F.update({b-x: 1-y for x, y in F.items()})
    values = {x: (y-x)/(1-b) for x, y in F.items()}
    values[Q(1)] = Q(0)
    jump /= 1-b
    knots = sorted(values)
    lines = []
    for x, y in zip(knots, knots[1:]):
        left = values[x] + (jump if x == 0 else 0)
        right = values[y] - (jump if y == b else 0)
        lines.append((x, left, (right-left)/(y-x)))

    def p(x, sign=0):
        x %= 1
        if x in values:
            if sign > 0 and x == 0:
                return jump
            if sign < 0 and x == b:
                return 1-jump
            return values[x]
        t, v, slope = lines[bisect_right(knots, x)-1]
        return v+slope*(x-t)

    assert p(0) == 0 and (p(0, 1) > 0) == terminal
    for x, sign in product(knots, [-1, 0, 1]):
        assert 0 <= p(x, sign) <= 1
        assert p(x, sign)+p(b-x, -sign) == 1
    slopes = {line[2] for line in lines}
    assert len(slopes) == stages+2
    # Vertices of the periodic triple arrangement have two knot coordinates.
    # By permutation these are x,y. Each nonconstant incident sector or ray
    # has both signs among its three displacements, whose sum is zero.
    signs = [s for s in product([-1, 0, 1], repeat=3)
             if min(s) < 0 < max(s) or s == (0, 0, 0)]
    for x, y in product(knots[:-1], repeat=2):
        traces = [{s: p(z, s) for s in (-1, 0, 1)} for z in (x, y, b-x-y)]
        X, Y, Z = traces
        for i, j, k in signs:
            assert X[i]+Y[j]+Z[k] >= 1, (b, x, y, i, j, k)
    rigidity(b, knots, p)
    if b == Q(1, 2) and terminal and stages == 2:
        assert slopes == {-2, 2, 6, 10} and p(0, 1) == Q(2, 125)


def diagonal():
    # Coordinates measured in half-grid units.
    def g(p):
        return sum(p) % 2
    f = (1, 0)
    for x, y in product(list(product(range(2), repeat=2)), repeat=2):
        assert g(x)+g(y) >= g(tuple(a+b for a, b in zip(x, y)))
        assert g(x)+g((1-x[0], -x[1])) == 1
    mid = []
    for x, y in [((0, 0), (1, 1)), ((0, 2), (1, 1))]:
        assert (g(x)+g(y))/2 == 0
        mid.append(tuple(Q(a+b, 2) for a, b in zip(x, y)))
    assert tuple((a+b) % 2 for a, b in zip(*mid)) == f


if __name__ == "__main__":
    for b, n, terminal in product([Q(1, 2), Q(2, 5), Q(1, 7)], range(7), [False, True]):
        example(b, n, terminal)
    diagonal()
    print("Passed 42 finite slope examples and the diagonal flip.")
