from bench import *
from scipy.optimize import linear_sum_assignment


def assignment_check(groups, x):
    # Independent exact count enumeration on the large-coefficient menu.
    mags = [10403, 10807, 11021]
    steps = [107, 103, 101]
    rhs, _ = totals(groups, x)
    counts = [sum(g[j][0] == a for g, j in zip(groups, x)) for a in mags]
    base = [h % s for h, s in zip(counts, steps)]
    units = sum(h // s for h, s in zip(counts, steps))
    best = -inf
    by_weight = [dict(g) for g in groups]
    costs = np.array(
        [[-g.get(a, -(10**9)) for a in [0] + mags] for g in by_weight], dtype=np.int64
    )
    for i in range(units + 1):
        for j in range(units - i + 1):
            c = [b + t * s for b, t, s in zip(base, [i, j, units - i - j], steps)]
            if sum(c) > len(groups):
                continue
            assert sum(a * k for a, k in zip(mags, c)) == rhs
            cols = np.repeat(np.arange(4), [len(groups) - sum(c)] + c)
            matrix = costs[:, cols]
            row, col = linear_sum_assignment(matrix)
            if matrix[row, col].max() < 10**9:
                best = max(best, -int(matrix[row, col].sum()))
    return best


def scale():
    with open("scale.csv", "w") as f:
        writer = csv.DictWriter(
            f, fieldnames="n seed method seconds optimal value capacity".split()
        )
        writer.writeheader()
        for n in (400, 1200, 2400):
            for seed in (20, 21, 22):
                groups, x = generate("multi", n, seed)
                ref = assignment_check(groups, x) if n <= 1200 else None
                methods = ["counts", "congruence", "highs", "scip"]
                random.Random(seed).shuffle(methods)
                for method in methods:
                    start = perf_counter()
                    stats = {}
                    if method in ("counts", "congruence"):
                        y, ok, stats = transport(
                            groups, x, start + 3, method == "congruence"
                        )
                    else:
                        y, ok = direct(groups, x, start + 3, method)
                    sec = perf_counter() - start
                    b, p = totals(groups, y)
                    assert b == totals(groups, x)[0]
                    if ok:
                        if ref is None:
                            ref = p
                        assert ref == p
                    if ref is not None:
                        assert p <= ref
                    writer.writerow(
                        dict(
                            n=n,
                            seed=seed,
                            method=method,
                            seconds=round(sec, 6),
                            optimal=int(ok),
                            value=p,
                            **stats
                        )
                    )
                    f.flush()


if __name__ == "__main__":
    scale()
