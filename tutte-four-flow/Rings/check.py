from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter
import json


def norm(E):
    return tuple(sorted(set(tuple(sorted(t)) for t in E)))


def adj(G):
    d = {}
    for a, b in G:
        d.setdefault(a, set()).add(b)
        d.setdefault(b, set()).add(a)
    return d


def simplify(G):
    G = set(norm(G))
    while True:
        d = adj(G)
        v = next((i for i in sorted(d) if len(d[i]) < 3), None)
        if v == None:
            return tuple(sorted(G))
        G = {e for e in G if v not in e}
        if len(d[v]) == 2:
            G.add(tuple(sorted(d[v])))


def ring(k, p):
    spokes = [(i, (j + 1) * k + i) for i in range(k) for j in range(3)]
    rails = [
        [
            (k * (j + 1) + i, k * (j + 1) + i + 1 if i < k - 1 else k * (p[j] + 1))
            for j in range(3)
        ]
        for i in range(k)
    ]
    return norm(spokes + sum(rails, [])), [set(norm(S)) for S in rails]


def cases():
    for k, p in [(5, (0, 2, 1)), (7, (0, 1, 2)), (7, (0, 2, 1)), (7, (1, 2, 0))]:
        G, L = ring(k, p)
        for X in combinations(G, 1 if k == 5 else 2):
            if len(X) == 2 and any(set(X) <= s for s in L):
                continue
            yield (k, p, X), simplify(set(G) - set(X))


P = norm(
    [(i, (i + 1) % 5) for i in range(5)]
    + [(i, i + 5) for i in range(5)]
    + [(i + 5, (i + 2) % 5 + 5) for i in range(5)]
)


def is_P(G):
    d = adj(G)
    if len(d) != 10 or len(G) != 15:
        return False
    if any(len(d[i] & d[j]) != int(j not in d[i]) for i, j in combinations(d, 2)):
        return False
    target = adj(P)

    def rec(L):
        i = len(L)
        if i == 10:
            return True
        return any(
            rec(L + [v])
            for v in d
            if v not in L and all((j in target[i]) == (L[j] in d[v]) for j in range(i))
        )

    return rec([])


@lru_cache(None)
def width3(G):
    if not G:
        return True
    for v, N in adj(G).items():
        if len(N) <= 3 and width3(
            norm([e for e in G if v not in e] + list(combinations(N, 2)))
        ):
            return True
    return False


def verify():
    for e in P:
        assert not width3(norm(set(P) - {e}))
    counts = Counter()
    data = json.load(open("witness.json"))
    for i, ((k, p, X), G) in enumerate(cases()):
        key = (k, p)
        if k == 7 and p == (0, 1, 2) and all(a >= k for a, b in X):
            (a, b), (c, d) = X

            def pos(i, j):
                return j % 7 if j - i == 6 else i % 7

            if a // k == c // k and (pos(a, b) - pos(c, d)) % 7 in (2, 5):
                counts["omitted"] += 1
                continue
        for step in data[i]:
            edges = set(map(tuple, step))
            assert edges <= set(G)
            G = simplify(set(G) - edges)
        assert is_P(G), (key, X)
        counts[key] += 1
    assert i + 1 == len(data)
    print(counts)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    verify()


@lru_cache(20000)
def contains(G):
    # Simplified subcubic graphs. A Petersen subdivision either spans
    # exactly this graph, or omits some edge.
    if len(G) < 15:
        return False
    if len(G) == 15:
        return is_P(G)
    return any(contains(simplify(set(G) - {e})) for e in G)


if __name__ == "__main__":
    G, L = ring(5, (0, 2, 1))
    results = Counter()
    for a, b in combinations(G, 2):
        types = sum(any(e in s for s in L) for e in (a, b))
        results[types, contains(simplify(set(G) - {a, b}))] += 1
    print(results)
