"""Check the binary solution by a marginal-price certificate."""

from bench import *


def verify(groups, x, y):
    assert totals(groups, x)[0] == totals(groups, y)[0]
    types = defaultdict(list)
    for i, ((z, c), (a, p)) in enumerate(groups):
        assert z == 0 and a > 0
        types[a].append((p - c, i))
    steps = {
        a: reduce(gcd, (b for b in types if b != a)) // reduce(gcd, types)
        for a in types
    }
    assert len({a * steps[a] for a in types}) == 1
    last, following = inf, -inf
    for a, items in types.items():
        items.sort(reverse=True)
        k = sum(y[i] for p, i in items)
        r = sum(x[i] for p, i in items) % steps[a]
        assert k % steps[a] == r
        assert sum(p * y[i] for p, i in items) == sum(p for p, i in items[:k])
        if k > r:
            last = min(last, sum(p for p, i in items[k - steps[a] : k]))
        if k + steps[a] <= len(items):
            following = max(following, sum(p for p, i in items[k : k + steps[a]]))
    assert last >= following
    return last, following


if __name__ == "__main__":
    with open("binary.csv", "w") as f:
        writer = csv.writer(f)
        writer.writerow(
            ["family", "n", "seed", "seconds", "value", "last", "following"]
        )
        for family in ("three", "four", "large"):
            for n in (1200, 100000):
                for seed in (20, 21, 22):
                    groups, x = generate(family, n, seed)
                    start = perf_counter()
                    y, ok, _ = grouped(groups, x)
                    elapsed = perf_counter() - start
                    assert ok
                    last, following = verify(groups, x, y)
                    writer.writerow(
                        [
                            family,
                            n,
                            seed,
                            round(elapsed, 6),
                            totals(groups, y)[1],
                            last,
                            following,
                        ]
                    )
                    f.flush()
