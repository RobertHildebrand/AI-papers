"""Equality multiple choice knapsack. Each group is a list of (weight, profit)."""

from collections import defaultdict
from functools import reduce
from itertools import combinations
from math import gcd, inf
from time import perf_counter
import numpy as np
import highspy
from scipy.sparse import csr_matrix
from scipy.optimize import linprog


def totals(groups, x):
    return tuple(map(sum, zip(*(g[j] for g, j in zip(groups, x)))))


def bounds(mags):
    a = sorted(mags)
    s = len(a)
    if s <= 1:
        return 2, 2, {v: 1 for v in a}
    g = reduce(gcd, a)
    generic = (a[-1] + a[-2]) // g
    c = max((i + j) // gcd(i, j) for i, j in combinations(a, 2))
    k = max(1, s - 2)
    radius = min(generic, k * c - int(s >= 4))
    caps = {i: k * max(j // gcd(i, j) for j in a if i != j) - int(s >= 4) for i in a}
    return radius, generic, caps


def exchanges(groups, x):
    pools = defaultdict(list)
    for i, (group, j) in enumerate(zip(groups, x)):
        a, c = group[j]
        best = {}
        for t, (b, p) in enumerate(group):
            if t != j and (b != a or p > c):
                best[b - a] = max(best.get(b - a, (-inf, -1)), (p - c, t))
        for d, (gain, t) in best.items():
            pools[d].append((gain, i, t))
    for pool in pools.values():
        pool.sort(reverse=True)
    return pools


def quick(pools, circuits):
    best, move = 0, []
    if pools.get(0):
        return [(i, t) for gain, i, t in pools[0]]
    for d in pools:
        if d <= 0 or -d not in pools:
            continue
        for p, i, t in pools[d][:2]:
            for q, j, u in pools[-d][:2]:
                if i != j and p + q > best:
                    best, move = p + q, [(i, t), (j, u)]
    if circuits:
        for d in pools:
            if d <= 0:
                continue
            for e in pools:
                if e >= 0 or e == -d:
                    continue
                g = gcd(d, -e)
                m, n = -e // g, d // g
                if m > len(pools[d]) or n > len(pools[e]):
                    continue
                items = pools[d][:m] + pools[e][:n]
                profit = sum(p for p, i, t in items)
                if profit > best and len({i for p, i, t in items}) == m + n:
                    best, move = profit, [(i, t) for p, i, t in items]
    return move


def solve_mip(profits, rows, start, deadline, backend="highs"):
    # rows contain (sparse coefficient dictionary, lower bound, upper bound).
    n = len(profits)
    remaining = deadline - perf_counter()
    if remaining <= 0:
        return None, False
    if backend == "scip":
        from pyscipopt import Model, quicksum

        model = Model()
        model.hideOutput()
        model.setRealParam("limits/time", remaining)
        z = [model.addVar(vtype="B", obj=int(p)) for p in profits]
        model.setMaximize()
        for terms, lo, hi in rows:
            expr = quicksum(v * z[i] for i, v in terms.items())
            if lo == hi:
                model.addCons(expr == lo)
            else:
                model.addCons(expr <= hi)
        seed = model.createSol()
        for j in start:
            model.setSolVal(seed, z[j], 1)
        model.addSol(seed)
        model.optimize()
        sol = model.getBestSol()
        return (
            [j for j, v in enumerate(z) if model.getSolVal(sol, v) > 0.5]
            if sol is not None
            else None
        ), model.getStatus() == "optimal"
    model = highspy.Highs()
    for key, val in [
        ("output_flag", False),
        ("mip_rel_gap", 0.0),
        ("mip_abs_gap", 0.0),
        ("threads", 1),
        ("time_limit", remaining),
    ]:
        model.setOptionValue(key, val)
    model.addVars(n, np.zeros(n), np.ones(n))
    idx = np.arange(n, dtype=np.int32)
    model.changeColsIntegrality(n, idx, np.ones(n, dtype=np.uint8))
    model.changeColsCost(n, idx, -np.array(profits, dtype=float))
    data, cols, ptr = [], [], [0]
    for terms, lo, hi in rows:
        data.extend(terms.values())
        cols.extend(terms.keys())
        ptr.append(len(data))
    model.addRows(
        len(rows),
        [r[1] for r in rows],
        [r[2] for r in rows],
        len(data),
        ptr,
        cols,
        data,
    )
    seed = np.zeros(n)
    seed[start] = 1
    model.setSolution(n, idx, seed)
    model.run()
    sol = model.getSolution()
    return (
        (
            np.flatnonzero(np.array(sol.col_value) > 0.5).tolist()
            if sol.value_valid
            else None
        ),
        model.getModelStatus() == highspy.HighsModelStatus.kOptimal,
    )


def direct(groups, x, deadline, backend):
    rhs, _ = totals(groups, x)
    items, rows, start = [], [], []
    for i, group in enumerate(groups):
        start.append(len(items) + x[i])
        rows.append(({len(items) + j: 1 for j in range(len(group))}, 1, 1))
        items.extend((i, j, a, p) for j, (a, p) in enumerate(group))
    rows.append(({j: t[2] for j, t in enumerate(items)}, rhs, rhs))
    chosen, ok = solve_mip([v[3] for v in items], rows, start, deadline, backend)
    if chosen is None:
        return x, False
    out = dict(items[j][:2] for j in chosen)
    assert len(out) == len(groups) == len(chosen)
    return [out[i] for i in range(len(groups))], ok


def separate(items, rows, mags, deadline):
    # Separate a weighted inequality at the exchange LP optimum.
    # Round the weights, then recompute the valid RHS using integers.
    a = sorted(mags)
    if len(a) < 3 or len(a) > 50:
        return 0
    pairs = list(combinations(range(len(a)), 2))
    mat = np.zeros((len(pairs), len(a)))
    for t, (i, j) in enumerate(pairs):
        g = gcd(a[i], a[j])
        mat[t, i], mat[t, j] = a[j] // g, a[i] // g
    added = 0
    for _ in range(4):
        if perf_counter() >= deadline:
            break
        data, rr, cc = [], [], []
        for r, (terms, _, _) in enumerate(rows):
            data.extend(terms.values())
            rr.extend([r] * len(terms))
            cc.extend(terms.keys())
        A = csr_matrix((data, (rr, cc)), shape=(len(rows), len(items)))
        res = linprog(
            [-v[0] for v in items],
            A_ub=A[1:],
            b_ub=[r[2] for r in rows[1:]],
            A_eq=A[:1],
            b_eq=[0],
            bounds=(0, 1),
            options={"time_limit": max(0.001, deadline - perf_counter())},
        )
        if not res.success:
            break
        counts = defaultdict(float)
        for z, (_, i, t, d) in zip(res.x, items):
            counts[abs(d)] += z
        opt = linprog(
            [-counts[v] for v in a],
            A_ub=mat,
            b_ub=np.ones(len(pairs)),
            bounds=(0, None),
        )
        if not opt.success:
            break
        w = dict(zip(a, map(int, np.rint(opt.x * 100000))))
        C = max((w[i] * j + w[j] * i) // gcd(i, j) for i, j in combinations(a, 2))
        rhs = max(2 * max(w.values()), (len(a) - 2) * C - int(len(a) >= 4 and C > 0))
        cut = {j: w[abs(v[3])] for j, v in enumerate(items)}
        if sum(res.x[j] * c for j, c in cut.items()) <= rhs + 1e-6:
            break
        rows.append((cut, -inf, rhs))
        added += 1
    return added


def augment(groups, start, deadline, mode="cuts"):
    x = list(start)
    stats = dict(quick=0, mips=0, cuts=0, peak=0, rounds=0)
    while perf_counter() < deadline:
        pools = exchanges(groups, x)
        mags = {abs(d) for d in pools if d}
        R, D, caps = bounds(mags)
        stats.setdefault("R", R)
        stats.setdefault("D", D)
        stats["rounds"] += 1
        move = (
            quick(pools, stats["quick"] < 4) if stats["quick"] < 4 or 0 in pools else []
        )
        if move:
            stats["quick"] += 1
            for i, t in move:
                x[i] = t
            continue
        if not mags or min(pools) >= 0 or max(pools) <= 0:
            return x, True, stats
        radius = min(D if mode == "generic" else R, len(groups))
        items = [
            (gain, i, t, d) for d, pool in pools.items() for gain, i, t in pool[:radius]
        ]
        stats["peak"] = max(stats["peak"], len(items))
        byclass = defaultdict(dict)
        bytype = defaultdict(dict)
        for j, (_, i, t, d) in enumerate(items):
            byclass[i][j] = 1
            bytype[d][j] = 1
        rows = [({j: v[3] for j, v in enumerate(items)}, 0, 0)]
        rows.extend((terms, -inf, 1) for terms in byclass.values() if len(terms) > 1)
        if mode in ("caps", "cuts", "adaptive"):
            rows.extend(
                (terms, -inf, caps[abs(d)])
                for d, terms in bytype.items()
                if len(terms) > caps[abs(d)]
            )
        radii = (
            sorted({min(radius, r) for r in (4, 16, radius)})
            if mode == "adaptive"
            else [radius]
        )
        for r in radii:
            modelrows = rows + [({j: 1 for j in range(len(items))}, -inf, r)]
            if mode in ("cuts", "adaptive"):
                stats["cuts"] += separate(items, modelrows, mags, deadline)
            stats["mips"] += 1
            sel, ok = solve_mip([v[0] for v in items], modelrows, [], deadline)
            if sel and sum(items[j][0] for j in sel) > 0:
                assert len(set(items[j][1] for j in sel)) == len(sel)
                assert sum(items[j][3] for j in sel) == 0
                for j in sel:
                    _, i, t, _ = items[j]
                    x[i] = t
                break
            if not ok:
                return x, False, stats
        else:
            return x, True, stats
    return x, False, stats


def grouped(groups, x, stride=True, limit=2000000):
    """Exact binary optimization by prefix profits and a reduced capacity DP."""
    from heapq import heappush, heappop

    types = defaultdict(list)
    h = defaultdict(int)
    out = []
    for i, group in enumerate(groups):
        if len(group) != 2:
            raise ValueError("two choices required")
        lo, hi = sorted(range(2), key=lambda j: group[j][0])
        a = group[hi][0] - group[lo][0]
        c = group[hi][1] - group[lo][1]
        if not a:
            out.append(hi if c > 0 else lo)
            continue
        types[a].append((c, i))
        h[a] += int(x[i] == hi)
        out.append(lo)
    if not types:
        return out, True, {}
    g = reduce(gcd, types)
    strides = {}
    for a, vals in types.items():
        vals.sort(reverse=True)
        strides[a] = (
            (reduce(gcd, (b for b in types if b != a), 0) // g or 1) if stride else 1
        )
    base = {a: h[a] % strides[a] for a in types}
    unit = reduce(gcd, (a * strides[a] for a in types))
    weights = {a: a * strides[a] // unit for a in types}
    target = sum(a * (h[a] - base[a]) for a in types) // unit

    def benefit(a, t):
        begin = base[a] + strides[a] * t
        return sum(p for p, i in types[a][begin : begin + strides[a]])

    counts = base.copy()
    stats = {"capacity": target}
    if max(weights.values()) == 1:
        heap = []
        for a in types:
            if counts[a] + strides[a] <= len(types[a]):
                heappush(heap, (-benefit(a, 0), a, 0))
        for _ in range(target):
            _, a, t = heappop(heap)
            counts[a] += strides[a]
            if counts[a] + strides[a] <= len(types[a]):
                heappush(heap, (-benefit(a, t + 1), a, t + 1))
    else:
        # Standard binary DP on chunks. Decreasing marginal benefits guarantee
        # that a best selection can always be replaced by prefixes.
        steps = sum(
            min((len(types[a]) - base[a]) // strides[a], target // weights[a])
            for a in types
        )
        if steps * (target + 1) > limit:
            return x, False, stats
        states = {0: 0}
        history = []
        for a, w in weights.items():
            for t in range(min((len(types[a]) - base[a]) // strides[a], target // w)):
                add = benefit(a, t)
                chosen = set()
                for b, p in list(states.items()):
                    if b + w <= target and p + add > states.get(b + w, -inf):
                        states[b + w] = p + add
                        chosen.add(b + w)
                history.append((a, chosen))
        for a, chosen in reversed(history):
            if target in chosen:
                target -= weights[a]
                counts[a] += strides[a]
        assert target == 0
    for a, v in types.items():
        for p, i in v[: counts[a]]:
            out[i] = 1 - out[i]
    return out, True, stats


def transport(groups, x, deadline, use_stride=True):
    """Aggregate choices by normalized weight. Continuous assignment arcs."""
    lists = []
    initial = defaultdict(int)
    for g, j in zip(groups, x):
        low = min(a for a, c in g)
        lists.append([(a - low, c) for a, c in g])
        initial[g[j][0] - low] += 1
    mags = sorted({a for g in lists for a, c in g if a})
    if not mags:
        return [max(range(len(g)), key=lambda j: g[j][1]) for g in groups], True, {}
    g0 = reduce(gcd, mags)
    mult = {
        a: (reduce(gcd, (b for b in mags if b != a), 0) // g0 or 1) if use_stride else 1
        for a in mags
    }
    base = {a: initial[a] % mult[a] for a in mags}
    step = reduce(gcd, (a * mult[a] for a in mags))
    load = sum(a * (initial[a] - base[a]) for a in mags) // step
    stats = {"capacity": load}
    arcs = [
        (i, t, a, p) for i, group in enumerate(lists) for t, (a, p) in enumerate(group)
    ]
    m = len(arcs)
    n = m + len(mags)
    idx = {a: m + j for j, a in enumerate(mags)}
    assign = [{} for _ in groups]
    bins = {a: {idx[a]: -mult[a]} for a in mags}
    seed = np.zeros(n)
    for j, (i, t, a, p) in enumerate(arcs):
        assign[i][j] = 1
        if a:
            bins[a][j] = 1
        seed[j] = int(t == x[i])
    rows = [(terms, 1) for terms in assign] + [(bins[a], base[a]) for a in mags]
    rows.append(({idx[a]: a * mult[a] // step for a in mags}, load))
    model = highspy.Highs()
    for key, val in [
        ("output_flag", False),
        ("mip_rel_gap", 0.0),
        ("mip_abs_gap", 0.0),
        ("threads", 1),
    ]:
        model.setOptionValue(key, val)
    upper = np.ones(n)
    for a, j in idx.items():
        upper[j] = (len(bins[a]) - 1 - base[a]) // mult[a]
        seed[j] = initial[a] // mult[a]
    model.addVars(n, np.zeros(n), upper)
    model.changeColsCost(m, np.arange(m, dtype=np.int32), [-v[3] for v in arcs])
    integers = np.arange(m, n, dtype=np.int32)
    model.changeColsIntegrality(len(mags), integers, np.ones(len(mags), dtype=np.uint8))
    data, cols, ptr = [], [], [0]
    for terms, rhs in rows:
        data.extend(terms.values())
        cols.extend(terms.keys())
        ptr.append(len(data))
    rhs = [b for terms, b in rows]
    model.addRows(len(rows), rhs, rhs, len(data), ptr, cols, data)
    model.setSolution(n, np.arange(n, dtype=np.int32), seed)
    model.setOptionValue("time_limit", max(0.001, deadline - perf_counter()))
    model.run()
    sol = model.getSolution()
    ok = model.getModelStatus() == highspy.HighsModelStatus.kOptimal
    if not sol.value_valid:
        return x, False, stats
    if any(abs(v - round(v)) > 1e-6 for v in sol.col_value[:m]):
        fixed = np.rint(sol.col_value[m:])
        model.changeColsBounds(len(mags), integers, fixed, fixed)
        model.setOptionValue("solve_relaxation", True)
        model.setOptionValue("solver", "simplex")
        model.setOptionValue("time_limit", max(0.001, deadline - perf_counter()))
        model.run()
        if model.getModelStatus() != highspy.HighsModelStatus.kOptimal:
            return x, False, stats
        sol = model.getSolution()
    chosen = [j for j, v in enumerate(sol.col_value[:m]) if v > 0.5]
    out = dict(arcs[j][:2] for j in chosen)
    assert len(chosen) == len(out) == len(groups)
    return [out[i] for i in range(len(groups))], ok, stats
