"""Exact small-instance checks for the fixed-tour lifting theorem.

Run with Python 3.9+ and assertions enabled. Subset DP solves perfect
matching only for these tiny tests. The proof uses polynomial matching.
"""
from collections import deque
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product


def distances(n, edges):
    graph = [[] for _ in range(n)]
    for u, v in edges:
        graph[u].append(v)
        graph[v].append(u)
    dist = []
    for root in range(n):
        d = {root: 0}
        queue = deque([root])
        while queue:
            v = queue.popleft()
            for w in graph[v]:
                if w not in d:
                    d[w] = d[v] + 1
                    queue.append(w)
        assert len(d) == n
        dist.append(d)
    return dist


def matching_cost(choices, required, dist):
    # Repeated occurrence sets represent distinct vertices in the matching.
    tokens = choices + tuple((v,) for v in required)
    costs = [[min(dist[u][v] for u in a for v in b) for a in tokens]
             for b in tokens]

    @lru_cache(None)
    def dp(remaining):
        if not remaining:
            return 0
        u, *tail = remaining
        return min(costs[u][v] + dp(tuple(w for w in tail if w != v))
                   for v in tail)

    return dp(tuple(range(len(tokens))))


def boundary(vertices):
    result = 0
    for v in vertices:
        result ^= 1 << v
    return result


def brute_join_table(edges):
    # Any two copies of one repair edge can be removed without changing parity.
    best = {}
    for length in range(len(edges) + 1):
        for subset in combinations(edges, length):
            odd = boundary(v for edge in subset for v in edge)
            best.setdefault(odd, length)
    return best


def test():
    # All connected simple graphs on three labeled vertices and the two
    # four-vertex trees below. Vertex 3 in these trees is an intermediate.
    triangle = ((0, 1), (0, 2), (1, 2))
    networks = [(3, e) for e in combinations(triangle, 2)] + [
        (3, triangle), (4, ((0, 3), (1, 3), (2, 3))),
        (4, ((0, 3), (3, 1), (1, 2)))]
    depots = (0, 1, 2)
    subsets = [s for size in range(1, 4) for s in combinations(depots, size)]
    targets = [()] + list(combinations(depots, 2))
    count = 0
    for n, edges in networks:
        dist = distances(n, edges)
        best = brute_join_table(edges)
        for size in (2, 4, 6):
            for choices in combinations_with_replacement(subsets, size):
                parities = {boundary(x) for x in product(*choices)}
                for required in targets:
                    brute = min(best[mask ^ boundary(required)] for mask in parities)
                    cost = matching_cost(choices, required, dist)
                    assert cost == brute, (edges, choices, required, brute, cost)
                    count += 1
    # The path s-u-v-t with and without a flexible endpoint at v.
    path = distances(4, ((0, 1), (1, 2), (2, 3)))
    assert matching_cost(((0,), (3,)), (), path) == 3
    assert matching_cost(((0,), (3,)), (0, 3), path) == 0
    flex = distances(4, ((0, 1), (1, 2), (2, 3), (0, 2)))
    assert matching_cost(((0,), (0, 3)), (), flex) == 0
    print(f"{count:,} matching costs agree with exhaustive assignment and repair.")


def constants():
    gamma, B = Q(41, 519), Q(20720, 519)
    assert 41 * 20 == 519 * 20 * gamma
    assert 41 * 2816 == 519 * (20 * B - 576)
    assert tuple((41 * a + 519 * b) / Q(80)
                 for a, b in [(9041, 10481), (12524, 14524), (6966, 8166)]
                 ) == (72629, 100643, 56547)
    # Section 11.1 of the tour paper, once in each normalization.
    P, q = Q(415, 2), Q(704, 5)
    base = (3*P/2 + q, 2*P + 3*q/2, q, P + q, 1)
    scaled = tuple(720*v for v in base)
    assert scaled == tuple(36*v for v in (9041, 12524, 2816, 6966, 20))
    d, a, b, c, w = scaled
    assert w == 720
    assert (d, a+1927, b+2*1927, c+4*1927) == (325476, 452791, 105230, 258484)
    alpha = Q(100643, 72629)
    assert Q(14524, 10481) - alpha == Q(24313, 761224549)
    c = (452791 - Q(105230, 11)) / 325476
    assert c < Q(1361774, 10**6)
    assert c + Q(3, 100) < Q(1391774, 10**6)
    assert c + Q(1, 50) < alpha
    for a, b, c, f, bridge in [(100643, 0, 56547, 72629, 56028),
                               (452791, 105230, 258484, 325476, 254630)]:
        assert 2*(a-f) == bridge and 3*(a-f) >= c
        assert bridge > b and 2*bridge-b >= c
    print("Cancellation, block savings and ratio comparisons passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the checks are enabled.")
    constants()
    test()
