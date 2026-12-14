from collections import Counter
from itertools import combinations


def adj(E):
    d = {}
    for a, b in E:
        d.setdefault(a, set()).add(b)
        d.setdefault(b, set()).add(a)
    return d


def iso(g, h):
    d = adj(g)
    f = adj(h)
    if len(d) != len(f) or len(g) != len(h):
        return False
    C = {i: len(N) for i, N in d.items()}
    D = {i: len(N) for i, N in f.items()}
    for _ in range(5):
        A = {i: (C[i], tuple(sorted(C[j] for j in d[i]))) for i in d}
        B = {i: (D[i], tuple(sorted(D[j] for j in f[i]))) for i in f}
        M = {x: k for k, x in enumerate(sorted(set(A.values()) | set(B.values())))}
        C = {i: M[v] for i, v in A.items()}
        D = {i: M[v] for i, v in B.items()}
        if Counter(C.values()) != Counter(D.values()):
            return False

    def rec(m):
        if len(m) == len(d):
            return True
        i = min(
            set(d) - m.keys(),
            key=lambda x: (-len(d[x] & m.keys()), list(C.values()).count(C[x])),
        )
        return any(
            rec({**m, i: j})
            for j in set(f) - set(m.values())
            if C[i] == D[j] and all((k in d[i]) == (l in f[j]) for k, l in m.items())
        )

    return rec({})


seed = [(0, 2), (0, 3), (0, 5), (1, 2), (1, 4), (1, 6), (3, 4), (5, 6)]


def add(E, n, a, b):
    return E + [(a, n), (b, n)]


L = [seed]
with open("cases.txt", "w") as out:
    for n, pairs in enumerate([[(3, 6)], [(2, 7)], [(4, 5)], [(2, 9), (8, 9)]], 7):
        R = [add(L[0], n, *p) for p in pairs]
        seen = set()
        for E in L:
            d = adj(E)
            for a, b in combinations(d, 2):
                if max(len(d[a]), len(d[b])) >= 4 or b in d[a] or d[a] & d[b]:
                    continue
                matches = [i for i, B in enumerate(R) if iso(add(E, n, a, b), B)]
                assert len(matches) == 1
                seen.update(matches)
        assert len(seen) == len(R)
        L = R
        print(n + 1, len(R))
        if n >= 9:
            for E in L:
                print(n + 1, len(E), *(x for pair in E for x in pair), file=out)
