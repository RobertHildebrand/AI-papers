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
