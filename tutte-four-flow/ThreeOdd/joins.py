"""Test nonseparating joins on small 3-edge-connected cubic graphs."""

from itertools import product, combinations
from collections import Counter


def cubic(n):
    nbr = [set() for _ in range(n)]

    def go(i):
        if i == n:
            yield tuple((a, b) for a in range(n) for b in sorted(nbr[a]) if a < b)
            return
        classes = {}
        for j in range(i + 1, n):
            if len(nbr[j]) < 3:
                classes.setdefault(tuple(sorted(nbr[j])), []).append(j)
        groups = list(classes.values())
        need = 3 - len(nbr[i])

        def select(g, r):
            if not r:
                yield []
            elif g < len(groups):
                for k in range(min(len(groups[g]), r) + 1):
                    for tail in select(g + 1, r - k):
                        yield groups[g][:k] + tail

        for X in select(0, need):
            for j in X:
                nbr[i].add(j)
                nbr[j].add(i)
            if all(3 - len(nbr[j]) <= n - i - 2 for j in range(i + 1, n)) or i >= n - 2:
                yield from go(i + 1)
            for j in X:
                nbr[i].remove(j)
                nbr[j].remove(i)

    yield from go(0)


def check(n, E):
    ends = [(1 << a) | (1 << b) for a, b in E]
    inc = [sum(1 << i for i, e in enumerate(ends) if (e >> v) & 1) for v in range(n)]

    def conn(J):
        seen = 1
        todo = 1
        while todo:
            h = todo & -todo
            todo -= h
            mask = inc[h.bit_length() - 1] & ~J
            while mask:
                m = mask & -mask
                mask -= m
                new = ends[m.bit_length() - 1] & ~seen
                seen |= new
                todo |= new
        return seen == (1 << n) - 1

    if not all(conn((1 << a) | (1 << b)) for a, b in combinations(range(len(E)), 2)):
        return False
    # Spanning tree prefix XOR masks and fundamental cycles
    path = {0: 0}
    cycles = []
    edges = list(enumerate(E))
    while edges:
        nxt = []
        for i, (a, b) in edges:
            if a in path and b in path:
                cycles.append(path[a] ^ path[b] ^ (1 << i))
            elif a in path:
                path[b] = path[a] ^ (1 << i)
            elif b in path:
                path[a] = path[b] ^ (1 << i)
            else:
                nxt.append((i, (a, b)))
        edges = nxt
    span = [0]
    for c in cycles:
        span += [t ^ c for t in span]
    for T in (T for size in (2, 4, 6, 8) for T in combinations(range(n), size)):
        J = 0
        for i in T:
            J ^= path[i]
        if not any((J ^ c).bit_count() <= len(cycles) and conn(J ^ c) for c in span):
            raise ValueError((n, E, T))
    return True


if __name__ == "__main__":
    for n in range(4, 12 + 1, 2):
        rec = Counter(check(n, E) for E in cubic(n))
        print(n, rec, flush=True)
