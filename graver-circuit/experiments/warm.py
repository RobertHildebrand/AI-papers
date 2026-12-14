from bench import *


def warm():
    family = sys.argv[1]
    with open("warm_" + family + ".csv", "w") as f:
        fields = "family n seed method seconds optimal value initial R D quick mips cuts peak rounds capacity ref".split()
        writer = csv.DictWriter(f, fieldnames=fields)
        writer.writeheader()
        for seed in (20, 21, 22):
            n = 1200 if family in ("three", "large", "four", "ordinary") else 400
            groups, x = generate(family, n, seed)
            y, ok, _ = transport(groups, x, perf_counter() + 20)
            assert ok
            rhs, ref = totals(groups, y)
            rng = random.Random(seed)
            # Perturb a known optimum by two disjoint, feasible pair exchanges.
            used = set()
            for _ in range(2):
                moves = exchanges(groups, y)
                choices = []
                for d, vals in moves.items():
                    if d <= 0 or -d not in moves:
                        continue
                    plus = [v for v in vals if v[1] not in used]
                    minus = [v for v in moves[-d] if v[1] not in used]
                    if plus and minus:
                        i = rng.choice(plus)
                        for j in reversed(minus):
                            if i[1] != j[1] and i[0] + j[0] < 0:
                                choices.append((i, j))
                                break
                for gain, i, t in rng.choice(choices):
                    y[i] = t
                    used.add(i)
            assert totals(groups, y)[0] == rhs
            methods = ["highs", "generic", "radius", "caps", "cuts", "adaptive"]
            rng.shuffle(methods)
            for method in methods:
                result = run(groups, y, method, 1.0)
                assert result["value"] <= ref and (
                    not result["optimal"] or result["value"] == ref
                )
                writer.writerow(dict(family=family, n=n, seed=seed, ref=ref, **result))
                f.flush()


if __name__ == "__main__":
    warm()
