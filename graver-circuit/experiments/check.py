from bench import *
from extra import array_dp


def check():
    for seed in range(90):
        rng = random.Random(1092 + seed)
        groups = []
        for i in range(rng.randint(4, 18)):
            k = 2 if seed % 3 == 0 else rng.randint(2, 5)
            groups.append([(rng.randrange(10), rng.randint(-30, 50)) for _ in range(k)])
        x = [rng.randrange(len(g)) for g in groups]
        rhs, initial = totals(groups, x)
        ref = dp(groups, rhs)
        for mode in ("generic", "radius", "caps", "cuts", "adaptive"):
            r = run(groups, x, mode, 10)
            assert r["optimal"] and r["value"] == ref, (mode, seed, r, ref)
        for flag in (True, False):
            for func in ([transport, grouped] if seed % 3 == 0 else [transport]):
                y, ok, _ = (
                    func(groups, x, perf_counter() + 10, flag)
                    if func == transport
                    else func(groups, x, flag)
                )
                assert ok and totals(groups, y) == (rhs, ref), (seed, func, ref, y)
    print("90 randomized equality instances passed")


if __name__ == "__main__":
    check()
