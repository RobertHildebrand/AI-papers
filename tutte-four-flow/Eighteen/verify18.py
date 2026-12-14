"""Exact finite checks for the 18-odd-vertex reduction. Run with Python 3.10+."""

from itertools import combinations, product, permutations
from collections import Counter
from functools import lru_cache


def norm(es):
    return sorted(tuple(sorted(e)) for e in es)


E = norm(
    [(i, (i + 1) % 5) for i in range(5)]
    + [(i, i + 5) for i in range(5)]
    + [(i + 5, (i + 2) % 5 + 5) for i in range(5)]
)


def dot(e):
    return norm(
        [t for t in E if t not in [(0, 1), e]]
        + [(x + 8, y + 8) for x, y in E if x > 1]
        + list(zip((0, 1, *e), (10, 14, 12, 13)))
    )


models = [dot((2, 3)), dot((3, 8))]
models.append(
    [
        (0, 1),
        (0, 4),
        (0, 5),
        (0, 10),
        (0, 14),
        (1, 2),
        (1, 6),
        (2, 7),
        (2, 12),
        (3, 4),
        (3, 8),
        (3, 13),
        (4, 9),
        (5, 7),
        (5, 8),
        (6, 8),
        (6, 9),
        (7, 9),
        (10, 11),
        (10, 15),
        (11, 12),
        (11, 16),
        (12, 17),
        (13, 15),
        (13, 16),
        (14, 16),
        (14, 17),
        (15, 17),
    ]
)
models.append(
    [
        (0, 1),
        (0, 4),
        (0, 5),
        (1, 2),
        (1, 6),
        (1, 10),
        (1, 14),
        (2, 7),
        (2, 12),
        (3, 4),
        (3, 8),
        (3, 13),
        (4, 9),
        (5, 7),
        (5, 8),
        (6, 8),
        (6, 9),
        (7, 9),
        (10, 11),
        (10, 15),
        (11, 12),
        (11, 16),
        (12, 17),
        (13, 15),
        (13, 16),
        (14, 16),
        (14, 17),
        (15, 17),
    ]
)
models.append(
    [
        (0, 1),
        (0, 4),
        (0, 5),
        (0, 10),
        (0, 14),
        (1, 2),
        (1, 6),
        (2, 3),
        (2, 7),
        (2, 12),
        (2, 13),
        (3, 4),
        (3, 8),
        (4, 9),
        (5, 7),
        (5, 8),
        (6, 8),
        (6, 9),
        (7, 9),
        (10, 11),
        (10, 15),
        (11, 12),
        (11, 16),
        (12, 17),
        (13, 15),
        (13, 16),
        (14, 16),
        (14, 17),
        (15, 17),
    ]
)
models.append(
    [
        (0, 1),
        (0, 4),
        (0, 5),
        (1, 2),
        (1, 6),
        (1, 10),
        (1, 14),
        (2, 3),
        (2, 7),
        (2, 12),
        (2, 13),
        (3, 4),
        (3, 8),
        (4, 9),
        (5, 7),
        (5, 8),
        (6, 8),
        (6, 9),
        (7, 9),
        (10, 11),
        (10, 15),
        (11, 12),
        (11, 16),
        (12, 17),
        (13, 15),
        (13, 16),
        (14, 16),
        (14, 17),
        (15, 17),
    ]
)


def adj(g):
    d = {i: set() for e in g for i in e}
    for i, j in g:
        d[i].add(j)
        d[j].add(i)
    return d


def girth(g):
    d = adj(g)
    return sum(map(len, d.values())) == 2 * len(g) and all(
        i not in d[i]
        and all(not (d[i] & d[j]) for j in d[i])
        and len(set().union(*(d[j] for j in d[i])) - {i})
        == sum(len(d[j]) - 1 for j in d[i])
        for i in d
    )


def flow(g):
    # Order edges once. XOR conservation forces the last edge at each vertex.
    d = adj(g)
    order = []
    while any(d.values()):
        i = min((i for i in d if d[i]), key=lambda i: (len(d[i]), i))
        j = min(d[i], key=lambda j: (len(d[j]), j))
        d[i].remove(j)
        d[j].remove(i)
        order.append((i, j, not d[i], not d[j]))
    bal = [0] * (1 + max(d))

    def rec(k):
        if k == len(order):
            return True
        i, j, last_i, last_j = order[k]
        choices = (
            (bal[i],)
            if last_i
            else (bal[j],) if last_j else (1,) if k == 0 else (1, 2, 3)
        )
        for x in choices:
            if x == 0 or (last_j and x != bal[j]):
                continue
            bal[i] ^= x
            bal[j] ^= x
            if rec(k + 1):
                return True
            bal[i] ^= x
            bal[j] ^= x
        return False

    return rec(0)


def critical(g):
    # For a flowless graph, a flow on the contraction of e is
    # equivalent to a flow on the deletion of e.
    return not flow(g) and all(flow([t for t in g if t != e]) for e in g)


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


def vary(g, pool):
    # Independently expand unchanged degree-five vertices into 3--4 edges.
    if not pool:
        if girth(g):
            yield norm(g)
        return
    u, *T = pool
    yield from vary(g, T)
    w = max(max(e) for e in g) + 1
    for pair in combinations(adj(g)[u], 2):
        yield from vary(
            [
                (w if i == u and j in pair else i, w if j == u and i in pair else j)
                for i, j in g
            ]
            + [(u, w)],
            T,
        )


def expansions(g):
    # A is the block containing the split vertex. The extra two incidences
    # meet that vertex. If a degree-four vertex exists it is chosen to split.
    high = [i for i, N in adj(g).items() if len(N) == 5]
    for a, N in adj(g).items():
        for size in range(1, 3 if len(N) == 3 else 4):
            nodes = [a] + list(range(18, 18 + size - 1))
            tree = list(zip(nodes, nodes[1:]))
            for v in nodes:
                for assignment in product(nodes, repeat=len(N)):
                    deg = [
                        assignment.count(i) + 2 * (i == v) + sum(i in t for t in tree)
                        for i in nodes
                    ]
                    if min(deg) < 3 or sum(i % 2 for i in deg) != 1:
                        continue
                    dv = deg[nodes.index(v)]
                    if dv < 4 or (dv != 4 and 4 in deg):
                        continue
                    pool = [j for j in high if j != a] if dv == 4 else []
                    base = norm(
                        [t for t in g if a not in t]
                        + tree
                        + list(zip(assignment, sorted(N)))
                    )
                    # The marked edge goes between blocks other than A.
                    for e in g:
                        if a in e:
                            continue
                        R = norm([t for t in base if t != e] + [(v, j) for j in e])
                        yield from vary(R, pool)
                    # If the marked edge is internal to B, the two ends form separate
                    # singletons in the original graph, one cubic and one degree four.
                    for b in pool:
                        neighbors = adj(base)[b]
                        for pair in combinations(neighbors, 2):
                            R = norm(
                                [t for t in base if b not in t]
                                + [(b if j in pair else 20, j) for j in neighbors]
                                + [(v, b), (v, 20)]
                            )
                            yield from vary(R, [j for j in pool if j != b])


def attach(J, R, T, U, D, h, i, PL, L, typ):
    for perm in permutations(PL):
        for st in product([10] + D, repeat=3):
            if st.count(10) != len(perm):
                continue
            it = iter(perm)
            s = [next(it) if j == 10 else j for j in st]
            if not typ and (s[0] != s[1] or s[0] not in D):
                continue
            F = norm(L + T + R + [(U[0], h), (U[1], i)] + list(zip(s, J)))
            if any(sum(j in e for e in F) not in (4, 6, 8) for j in D):
                continue
            if girth(F):
                yield F


def gen(typ):
    # Left piece on 1,...,9. The auxiliary star lies in block 10 of
    # the right Petersen contraction. D is the rest of block 10.
    # Label 29 is an extra left vertex, 30 a potential right vertex.
    R = [(i + 10, j + 10) for i, j in E if i]
    L = [e for e in E if e[0] and (typ or e != (2, 3))]
    if typ == 2:
        L = norm(
            [
                (29 if a == 2 and b == 3 else a, 29 if b == 2 and a == 1 else b)
                for a, b in L
            ]
            + [(2, 29)]
        )  # w=29 into ports 1 and 3
    for a in ([1] if typ else [1, 4, 5]):
        h, i = sorted({1, 4, 5} - {a})
        J = (2, 2, a) if typ else (2, 3, a)
        for n in range(4):
            D = list(range(20, 20 + n))
            for T in (
                [[]]
                if n < 2
                else [[(20, 21)], []] if n == 2 else [[(20, 21), (21, 22)]]
            ):
                for u in product([10] + D, repeat=3):
                    r = 3 - u.count(10)
                    if sum(4 for j in D) - 2 * len(T) > 2 * r + 2:
                        continue
                    base = R + list(zip(u, [11, 14, 15]))
                    star = [j for x, j in base if x == 10]
                    F = [e for e in base if e[0] != 10]
                    for k, e in enumerate(F):
                        if 4 * n - 2 * len(T) > 2 * r:
                            break
                        for U in (e, e[::-1]):
                            yield from attach(
                                J, F[:k] + F[k + 1 :], T, U, D, h, i, star, L, typ
                            )
                    for U in product(D, repeat=2):
                        yield from attach(J, F, T, U, D, h, i, star, L, typ)
                    if 4 * n - 2 * len(T) > 2 * r:
                        continue
                    for j in range(11, 20):
                        yield from attach(J, F, T, (j, j), D, h, i, star, L, typ)
                        for U in product([j, 30], repeat=2):

                            need = 2 - U.count(j)
                            for keep in combinations(adj(base)[j], need):

                                def tr(x, y):
                                    return 30 if x == j and y not in keep else x

                                G = [(tr(x, y), tr(y, x)) for x, y in base] + [(j, 30)]
                                yield from attach(
                                    J,
                                    [e for e in G if 10 not in e],
                                    T,
                                    U,
                                    D,
                                    h,
                                    i,
                                    [y for x, y in G if x == 10],
                                    L,
                                    typ,
                                )


def petersen_witnesses():
    # Each deletion list is followed immediately by suppressing degree-two
    # vertices and discarding loops, parallel copies and leaves.
    cert = [
        [[(0, 4)], [(1, 2)], [(3, 8)], [(5, 7)]],
        [[(0, 4)], [(1, 6)], [(2, 3)], [(5, 8)]],
        [[(0, 1), (0, 4)], [(2, 6)], [(3, 8)], [(5, 7)]],
        [[(0, 1), (1, 2)], [(3, 4)], [(5, 7)], [(6, 8)]],
        [[(0, 1), (0, 4), (1, 2), (2, 3)]],
        [[(0, 1), (1, 2), (2, 3)], [(4, 5)], [(6, 8)]],
    ]
    for g, steps in zip(models, cert):
        S = set(g)
        for step in steps:
            assert set(step) <= S, (models.index(g),step,S)
            S -= set(step)
            while True:
                d = adj(S)
                v = next((i for i in sorted(d) if len(d[i]) <= 2), None)
                if v is None:
                    break
                S = {e for e in S if v not in e}
                if len(d[v]) == 2:
                    S.add(tuple(sorted(d[v])))
        assert iso(S, E)


def audit(name, seq):
    seen = set()
    count = Counter()
    for g in seq:
        key = tuple(g)
        if key in seen:
            continue
        seen.add(key)
        assert girth(g) and sum(len(N) % 2 for N in adj(g).values()) == 18
        if flow(g):
            count["flow"] += 1
        elif any(not flow([t for t in g if t != e]) for e in g):
            count["reducible"] += 1
        else:
            k = next((k for k, z in enumerate(models, 1) if iso(g, z)), None)
            assert k is not None, (name, g)
            count["Q" + str(k)] += 1
    print(name, len(seen), dict(sorted(count.items())), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    assert critical(E)
    petersen_witnesses()
    for i, g in enumerate(models):
        assert len(adj(g)) == 18 and all(len(s) in (3, 5) for s in adj(g).values())
        assert girth(g) and critical(g) and all(not iso(g, z) for z in models[:i])
        # No small cut on a nontrivial shore.
        d = adj(g)
        for k in range(2, 10):
            for S in combinations(d, k):
                A = set(S)
                assert sum(len(d[v] - A) for v in A) >= 4
    print("Six distinct critical graphs and Petersen witnesses checked", flush=True)
    for typ in range(3):
        audit("P" + str(typ), gen(typ))
    for k, g in enumerate(models, 1):
        audit("Q" + str(k), expansions(g))
