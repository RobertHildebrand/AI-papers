from pyscipopt import Model, quicksum
from generator import generate
from solver import totals
from plugin import include
from pathlib import Path
import csv, sys, random, json, time


def load(path):
    data = list(map(int, path.read_text().split()))
    n, B = data[:2]
    assert n * 2 + 2 == len(data)
    return [[(0, 0), (w, p)] for p, w in zip(data[2::2], data[3::2])], B


def solve(groups, B, equality, method, seconds, normal_presolve=False):
    m = Model()
    m.hideOutput()
    m.setRealParam("limits/time", seconds)
    m.setIntParam("parallel/maxnthreads", 1)
    m.setIntParam("timing/clocktype", 2)
    m.setMaximize()
    if not equality and not normal_presolve:
        m.setIntParam("presolving/maxrounds", 0)
    variables = []
    terms = []
    for g in groups:
        if len(g) == 2 and g[0][0] == 0 and g[0][1] == 0:
            v = m.addVar(vtype="B", obj=g[1][1])
            terms.append(g[1][0] * v)
            variables.append([v])
        else:
            vs = [m.addVar(vtype="B", obj=p) for a, p in g]
            m.addCons(quicksum(vs) == 1)
            terms.extend(a * v for (a, p), v in zip(g, vs))
            variables.append(vs)
    row = quicksum(terms)
    m.addCons(row == B if equality else row <= B)
    h = None
    if method in ("rins", "localbranching", "alns"):
        m.setIntParam("heuristics/" + method + "/freq", 1)
    elif method != "default":
        h = include(m, groups, variables, B, equality, method)
    start = time.perf_counter()
    m.optimize()
    t = time.perf_counter() - start
    best = m.getBestSol()
    val = None
    if best is not None:
        val = round(m.getSolObjVal(best))
        x = [
            (
                int(m.getSolVal(best, v[0]) > 0.5)
                if len(v) == 1
                else max(range(len(v)), key=lambda j: m.getSolVal(best, v[j]))
            )
            for v in variables
        ]
        b, p = totals(groups, x)
        assert val == p and b <= B and (not equality or b == B)
    return dict(
        method=method,
        value=val,
        status=str(m.getStatus()),
        elapsed=round(t, 6),
        nodes=m.getNNodes(),
        calls=h.calls if h else 0,
        accepted=h.accepted if h else 0,
        gain=h.gain if h else 0,
        overhead=round(h.cost, 6) if h else 0,
        log=json.dumps(h.log if h else []),
        dual=m.getDualbound(),
    )


def cases(suite, root):
    if suite == "kp":
        for path in sorted(Path(root).glob("*/n01000/R01000/s00[01].kp")):
            yield str(path.relative_to(root)), *load(path), False
    else:
        for family in ["three", "four", "large", "ordinary", "mixed", "multi", "wide"]:
            for seed in (20, 21, 22):
                groups, x = generate(
                    family,
                    1200 if family in ["three", "four", "large", "ordinary"] else 400,
                    seed,
                )
                yield family + "-" + str(seed), groups, totals(groups, x)[0], True


if __name__ == "__main__":
    suite, part, parts, root = sys.argv[1:]
    with open(suite + part + ".csv", "w") as f:
        writer = csv.DictWriter(
            f,
            fieldnames="name method value status elapsed nodes calls accepted gain overhead log dual".split(),
        )
        writer.writeheader()
        for idx, (name, groups, B, equality) in enumerate(cases(suite, root)):
            if idx % int(parts) != int(part):
                continue
            methods = ["default", "localbranching", "rins", "alns", "circuit"] + (
                ["generic", "radius", "counts"] if equality else ["core"]
            )
            random.Random(idx).shuffle(methods)
            for method in methods:
                result = solve(groups, B, equality, method, 1.0)
                writer.writerow(dict(name=name, **result))
                f.flush()
