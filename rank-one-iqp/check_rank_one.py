"""Finite regression checks for the rank-one reduction. Standard Python 3."""
from fractions import Fraction as Q
from itertools import combinations, product


def encoded_rows(M, digits):
    x = y = 0
    rows = []
    B = 16 * M
    for i, choice in enumerate(digits, 1):
        H = 4 * B ** (i - 1)
        s = H * choice
        x += s
        dy, y = x*x - y, x*x
        assert 0 <= s <= (M-1)*H and 0 <= y <= B**(2*i)
        row = [dy - 2*a*H*x + (a*H)**2 for a in range(M)]
        for a, g in enumerate(row):
            assert 4*g >= 3*H*abs(s-a*H)
            assert (g == 0 if choice == a else g >= 14)
        rows.append(row)
    return rows


def check_rounding():
    # Divide all lengths by H and all square quantities by H^2.
    count = 0
    for M in range(2, 8):
        for j, t in product(range(8), range(16*(M-1)+1)):
            u, s = Q(j, 128), Q(t, 16)
            x = u+s
            lower = max(2*a*x-a*a + Q(3, 4)*abs(s-a) for a in range(M))
            for dy in (lower, lower+Q(1, 17)):
                e = dy - (x*x-u*u)
                for a in range(M):
                    if abs(s-a) <= Q(1, 2):  # test both at a tie
                        g = dy - 2*a*x + a*a
                        assert e >= abs(s-a)/8 and 0 <= g <= 6*e
                        count += 1
    return count


def subsets(items):
    for mask in range(1 << len(items)):
        yield {a for i, a in enumerate(items) if mask & (1 << i)}


def check_relations():
    pairs = list(product(range(3), repeat=2))
    count = 0
    for forbidden in subsets(pairs):
        for digits in pairs:
            r = encoded_rows(3, digits)
            passes = all(r[0][a]+r[1][b] >= 6 for a, b in forbidden)
            assert passes == (digits not in forbidden)
            count += 1
    return count


def check_cliques():
    count = 0
    for edges in subsets(list(combinations(range(4), 2))):
        bad = [(a, b) for a, b in product(range(4), repeat=2)
               if tuple(sorted((a, b))) not in edges]
        for digits in product(range(4), repeat=3):
            r = encoded_rows(4, digits)
            passes = all(r[i][a]+r[j][b] >= 6
                         for i, j in combinations(range(3), 2) for a, b in bad)
            clique = len(set(digits)) == 3 and set(combinations(sorted(digits), 2)) <= edges
            assert passes == clique
            count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert encoded_rows(3, (2, 1))[0][1] == 16
    print("Rational rounding cases:", check_rounding())
    print("Relation/assignment pairs:", check_relations())
    print("Graph/assignment pairs:", check_cliques())
