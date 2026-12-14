"""Reproduce the equality construction. Run with Python 3, without -O."""
from collections import defaultdict
from sys import argv


def example(k):
    """Return adjacency sets and the path specifying the tie order."""
    assert k >= 1
    graph = defaultdict(set)
    path = [(i, j) for i in range(k) for j in range(2 if i == 0 else 1, 16)]

    def edge(u, v):
        assert u != v and v not in graph[u]
        graph[u].add(v)
        graph[v].add(u)

    for u, v in zip(path, path[1:]):
        edge(u, v)
    for i in range(k):
        for u, v in [(2, 6), (3, 8), (3, 10), (4, 12), (4, 14), (7, 10), (7, 14)]:
            edge((i, u), (i, v))
        for letter, neighbors in {
            "a": [2 if i == 0 else 1, 5, 9, 12],
            "b": [2, 5, 9, 15],
            "c": [6, 11, 13, 15],
            "d": [8, 11, 13],
        }.items():
            for j in neighbors:
                edge((i, letter), (i, j))
        edge((i, "d"), (i + 1, 1) if i + 1 < k else (i, 15))
    assert len(graph) == 19 * k - 1
    assert all(len(neighbors) == 4 for neighbors in graph.values())
    return graph, path


def greedy_dfs(graph, path):
    rank = {v: j for j, v in enumerate(path)}
    order = [path[0]]
    stack = order.copy()
    seen = set(order)
    parents = set()
    while stack:
        u = stack[-1]
        candidates = graph[u] - seen
        if not candidates:
            stack.pop()
            continue
        # Maximize the visited count, then prefer earlier path vertices.
        v = min(candidates, key=lambda w: (-len(graph[w] & seen),
                                           rank.get(w, len(path)), str(w)))
        parents.add(u)
        stack.append(v)
        seen.add(v)
        order.append(v)
    return order, seen - parents


def check(k):
    graph, path = example(k)
    order, leaves = greedy_dfs(graph, path)
    path_set = set(path)
    assert set(order) == set(graph)
    assert [v for v in order if v in path_set] == path
    assert leaves == set(graph) - path_set
    assert len(leaves) == 4 * k and 19 * len(leaves) == 4 * (len(graph) + 1)
    print(f"{k:6d} {len(graph):9d} {len(leaves):9d}   equality")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the checks are enabled.")
    print("blocks  vertices    leaves   result")
    for size in map(int, argv[1:] or [1, 2, 3, 10, 100, 1000]):
        check(size)
