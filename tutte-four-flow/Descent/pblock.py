from blocks import *


def complete(typ):
    R = [(i + 10, j + 10) for i, j in E if i]
    L = [e for e in E if e[0] and (typ or e != (2, 3))]
    if typ == 2:
        L = norm(
            [
                (29 if a == 2 and b == 3 else a, 29 if b == 2 and a == 1 else b)
                for a, b in L
            ]
            + [(2, 29)]
        )
    for a in ([1] if typ else [1, 4, 5]):
        h, i = sorted({1, 4, 5} - {a})
        J = (2, 2, a) if typ else (2, 3, a)
        for n, T in [(0, ())] + shapes + [(2, ()), (3, ((1, 2),))]:
            D = list(range(20, 20 + n))
            T = [(20 + x, 20 + y) for x, y in T]
            sym = [
                dict(zip(D, p))
                for p in permutations(D)
                if norm((p[x - 20], p[y - 20]) for x, y in T) == norm(T)
            ]

            def goodD(U, hD):
                deg = [sum(j in e for e in T) + U.count(j) for j in D]
                return (
                    all(d >= 3 for d in deg)
                    and sum(d % 2 for d in deg) == hD
                    and all([p[j] for j in U] >= U for p in sym)
                )

            for u in product([10] + D, repeat=3):
                r = 3 - u.count(10)
                if 4 * n - 2 * len(T) > 2 * r + 4:
                    continue
                base = R + list(zip(u, [11, 14, 15]))
                star = [j for x, j in base if x == 10]
                F = [e for e in base if e[0] != 10]
                for perm in permutations(star):
                    for st in product([10] + D, repeat=3):
                        if st.count(10) != len(perm):
                            continue
                        it = iter(perm)
                        s = [next(it) if j == 10 else j for j in st]
                        if not typ and (s[0] != s[1] or s[0] not in D):
                            continue
                        U = [j for j in u + st if j != 10]
                        fixed = L + T + list(zip(s, J))
                        for x, y in product(D, repeat=2):
                            if goodD(U + [x, y], 2):
                                yield fixed + F + [(x, h), (y, i)]
                        for odd in (0, 2):
                            if not goodD(U, odd):
                                continue
                            if odd == 2:
                                for k, e in enumerate(F):
                                    for x, y in (e, e[::-1]):
                                        yield fixed + F[:k] + F[k + 1 :] + [
                                            (x, h),
                                            (y, i),
                                        ]
                            # internal pair at another block. 3 ordinary edges, 2 pair ends
                            for j in range(11, 20):
                                names = [j, 30, 31]
                                graph = F + list(zip(s, J))
                                N = sorted(sum(e) - j for e in graph if j in e)
                                assert len(N) == 3
                                for size in ([1, 2] if odd == 2 else [3]):
                                    nodes = names[:size]
                                    tree = list(zip(nodes, nodes[1:]))
                                    for ass in product(nodes, repeat=5):
                                        deg = [
                                            ass.count(b) + sum(b in e for e in tree)
                                            for b in nodes
                                        ]
                                        if (
                                            min(deg) < 3
                                            or sum(d % 2 for d in deg) != 3 - odd
                                        ):
                                            continue
                                        if size == 3 and ass[0] == 31:
                                            continue
                                        yield L + T + [
                                            e for e in graph if j not in e
                                        ] + tree + list(zip(ass, N + [h, i]))


if __name__ == "__main__":
    k = int(sys.argv[1])
    audit("P" + str(k), complete(k))
