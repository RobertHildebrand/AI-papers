"""Replay explicit deletions witnessing Petersen minors in the noncubic split cases."""

from verify18 import E, models, adj, iso, norm, combinations
import json


def simplify(G):
    G = set(norm(G))
    while True:
        d = adj(G)
        v = next((i for i in sorted(d) if len(d[i]) < 3), None)
        if v is None:
            return tuple(sorted(G))
        G = {e for e in G if v not in e}
        if len(d[v]) == 2:
            G.add(tuple(sorted(d[v])))


def instances():
    for k, g in enumerate(models[2:], 3):
        for e in g:
            T = [t for t in g if t != e]
            name = f"Q{k} delete {e}"
            if (k, e) in [
                (3, (2, 12)),
                (3, (3, 13)),
                (4, (2, 7)),
                (4, (2, 12)),
                (4, (3, 13)),
            ]:
                for a in range(18):
                    if a not in e and a != k - 3:
                        yield name + f" via {a}", T + [(a, i) for i in e]
                assert {t for t in T if min(t) >= 10} == {
                    (x + 8, y + 8) for x, y in E if x > 1
                }
            else:
                yield name, T
        for b, N in adj(g).items():
            if len(N) != 5:
                continue
            for pair in combinations(sorted(N), 2):
                T = [e for e in g if b not in e] + [
                    (b if j in pair else 18, j) for j in N
                ]
                for a in range(18):
                    if a != b:
                        yield f"Q{k} separate {b} {pair} via {a}", T + [(a, b), (a, 18)]


def replay():
    data = json.load(open("minors.json"))
    seen = set()
    for key, G in instances():
        R = simplify(G)
        for step in data[key]:
            X = set(map(tuple, step))
            assert X <= set(R)
            R = simplify(set(R) - X)
        assert iso(R, E), key
        seen.add(key)
    assert seen == set(data)
    print(len(data), "Petersen-minor witnesses verified")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    replay()
