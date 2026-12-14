from common import *
import sys

path = lambda n: tuple((i, i + 1) for i in range(n - 1))
shapes = [
    (1, ()),
    (2, path(2)),
    (3, path(3)),
    (4, path(4)),
    (4, ((0, 1), (0, 2), (0, 3))),
    (5, path(5) + ((0, 4),)),
]


@lru_cache(None)
def options(q, h, role):
    ans = []
    shapes1 = shapes + ([(2, ()), (3, ((1, 2),))] if role == "B" else [])
    for n, T in shapes1:
        if 4 * n - 2 * len(T) > q + h + 2 * (role != "N"):
            continue
        # automorphisms of the interior
        perms = [
            p
            for p in permutations(range(n))
            if norm((p[i], p[j]) for i, j in T) == norm(T)
        ]
        for extra in (
            [()]
            if role == "N"
            else (
                [(i, i) for i in range(n)]
                if role == "A"
                else list(combinations(range(n), 2))
            )
        ):
            if role == "B":
                a, b = extra
                N = adj(T)
                if b in N.get(a, set()) or N.get(a, set()) & N.get(b, set()):
                    continue
                if len(T) < n - 1 and a != 0:
                    continue
            base = [extra.count(i) + sum(i in e for e in T) for i in range(n)]
            for X in product(range(n), repeat=q):
                D = [base[i] + X.count(i) for i in range(n)]
                if min(D) < 3 or sum(d % 2 for d in D) != h:
                    continue
                if role == "A" and D[extra[0]] < 4:
                    continue
                ports = X + extra
                if any(
                    tuple(p[i] for i in X) + tuple(sorted(p[i] for i in extra)) < ports
                    for p in perms
                ):
                    continue
                ans.append((T, X, extra, 4 in D, D[extra[0]] if role == "A" else 0))
    return ans


def candidates(G):
    d = adj(G)
    high = {i for i, N in d.items() if len(N) == 5}
    for a in d:
        for mark in [e for e in G if a not in e] + list(high - {a}):
            b = mark if type(mark) == int else None
            rest = [e for e in G if e != mark]
            for exc in ([None] if len(d) == 20 else high | {a}):
                special = [a] + sorted(high - {a})
                opts = [
                    options(
                        len(d[i]),
                        1 + 2 * (i == exc),
                        "A" if i == a else "B" if i == b else "N",
                    )
                    for i in special
                ]
                if any(not t for t in opts):
                    continue
                names = {
                    i: [i] + list(range(20 + 4 * j, 24 + 4 * j))
                    for j, i in enumerate(special)
                }
                tables = []
                for i, choices in zip(special, opts):
                    I = names[i]
                    tables.append(
                        [
                            (
                                [(I[x], I[y]) for x, y in T],
                                {(i, j): I[x] for j, x in zip(sorted(d[i]), X)},
                                [I[x] for x in extra],
                                four,
                                dv,
                            )
                            for T, X, extra, four, dv in choices
                        ]
                    )
                for combo in product(*tables):
                    ports = {}
                    H = []
                    for T, M, extra, four, dv in combo:
                        ports.update(M)
                        H += T
                    H.extend(
                        (ports.get((i, j), i), ports.get((j, i), j)) for i, j in rest
                    )
                    ends = (
                        combo[special.index(b)][2]
                        if b != None
                        else [ports.get((i, j), i) for i, j in [mark, mark[::-1]]]
                    )
                    yield H + list(zip(combo[0][2], ends))


if __name__ == "__main__":
    k = int(sys.argv[1])
    audit("Q" + str(k), candidates(models[k - 1]))
