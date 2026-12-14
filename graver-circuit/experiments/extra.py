from bench import *
import numpy as np


def array_dp(groups, x, deadline):
    rhs, _ = totals(groups, x)
    # Benchmark generator has nonnegative profits and weights with minimum zero.
    assert all(min(w for w, p in g) == 0 and min(p for w, p in g) >= 0 for g in groups)
    a = np.full(rhs + 1, -(10**15), dtype=np.int64)
    a[0] = 0
    end = 0
    for group in groups:
        if perf_counter() > deadline:
            return None
        end = min(rhs, end + max(w for w, p in group))
        b = np.full(end + 1, -(10**15), dtype=np.int64)
        for w, p in group:
            count = min(len(a), end + 1 - w)
            if count > 0:
                np.maximum(b[w : w + count], a[:count] + p, out=b[w : w + count])
        a = b
    return int(a[rhs])


def extra():
    family = sys.argv[1]
    with open("more_" + family + ".csv", "w") as f:
        writer = csv.DictWriter(
            f,
            fieldnames="family n seed method seconds optimal value initial capacity".split(),
        )
        writer.writeheader()
        for seed in (20, 21, 22):
            n = 400 if family in ("mixed", "wide", "multi") else 1200
            groups, x = generate(family, n, seed)
            rhs, initial = totals(groups, x)
            methods = ["counts", "congruence", "numpy_dp"]
            if family == "multi":
                methods += ["highs", "scip", "radius", "cuts"]
            random.Random(seed).shuffle(methods)
            for method in methods:
                start = perf_counter()
                stats = {}
                if method == "numpy_dp":
                    value = array_dp(groups, x, start + 2)
                    ok = value is not None
                elif method in ("counts", "congruence"):
                    out, ok, stats = transport(
                        groups, x, start + 2, method == "congruence"
                    )
                    b, value = totals(groups, out)
                    assert b == rhs and value >= initial
                else:
                    result = run(groups, x, method, 2)
                    value, ok = result["value"], result["optimal"]
                writer.writerow(
                    dict(
                        family=family,
                        n=n,
                        seed=seed,
                        method=method,
                        seconds=round(perf_counter() - start, 6),
                        optimal=int(ok),
                        value=value,
                        initial=initial,
                        **stats
                    )
                )
                f.flush()


if __name__ == "__main__":
    extra()
