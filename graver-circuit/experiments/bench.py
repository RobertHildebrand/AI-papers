from solver import *
import random, csv, sys, platform, scipy, pyscipopt


def generate(family, n, seed):
    rng = random.Random(seed)
    base = {
        "three": [15, 21, 35],
        "four": [105, 165, 231, 385],
        "large": [10403, 10807, 11021],
        "ordinary": [11, 17, 23, 37],
        "multi": [10403, 10807, 11021],
        "mixed": [15, 21, 35],
        "wide": [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20],
    }[family]
    groups = []
    for i in range(n):
        weights = [0, rng.choice(base)]
        if family == "multi":
            weights = [0] + rng.sample(base, 2)
        elif family in ("mixed", "wide"):
            weights = [0] + rng.sample(base, 2 if family == "mixed" else 4)
        groups.append([(a, rng.randrange(10000)) for a in weights])
    x = [rng.randrange(len(g)) for g in groups]
    return groups, x


def dp(groups, rhs):
    states = {0: 0}
    for g in groups:
        nxt = {}
        for w, p in g:
            for a, c in states.items():
                if a + w <= rhs:
                    nxt[a + w] = max(nxt.get(a + w, -inf), p + c)
        states = nxt
    return states[rhs]


def run(groups, x, method, seconds):
    t = perf_counter()
    stats = {}
    if method in ("scip", "highs"):
        y, ok = direct(groups, x, t + seconds, method)
    elif method in ("stride", "prefix"):
        y, ok, stats = grouped(groups, x, method == "stride")
    else:
        y, ok, stats = augment(groups, x, t + seconds, method)
    elapsed = perf_counter() - t
    b, p = totals(groups, y)
    rhs, initial = totals(groups, x)
    assert b == rhs and p >= initial
    return dict(
        method=method,
        seconds=round(elapsed, 6),
        optimal=int(ok),
        value=p,
        initial=initial,
        **stats
    )


def bench():
    print(
        platform.python_version(),
        highspy.Highs().version(),
        pyscipopt.__version__,
        scipy.__version__,
        flush=True,
    )
    fields = "family n seed method seconds optimal value initial R D quick mips cuts peak rounds capacity".split()
    with open(sys.argv[1], "w") as f:
        writer = csv.DictWriter(f, fieldnames=fields)
        writer.writeheader()
        for family in sys.argv[2:]:
            for seed in [20, 21, 22]:
                n = 400 if family in ("mixed", "wide") else 1200
                groups, x = generate(family, n, seed)
                reference = None
                methods = [
                    "highs",
                    "scip",
                    "generic",
                    "radius",
                    "caps",
                    "cuts",
                    "adaptive",
                ]
                if len(groups[0]) == 2:
                    methods += ["stride", "prefix"]
                rng = random.Random(seed)
                rng.shuffle(methods)
                for method in methods:
                    result = run(groups, x, method, 2.0)
                    writer.writerow(dict(family=family, n=n, seed=seed, **result))
                    f.flush()
                    if result["optimal"]:
                        if reference is None:
                            reference = result["value"]
                        assert reference == result["value"], (method, reference, result)
                print(family, seed, reference, flush=True)


if __name__ == "__main__":
    bench()
