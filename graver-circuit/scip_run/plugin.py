from pyscipopt import Heur, SCIP_RESULT, SCIP_HEURTIMING
from solver import augment, grouped, transport, totals, exchanges, quick
from time import perf_counter
import numpy as np


def capacity_exchange(groups, x, B, width=48):
    # Choose a core around the fractional break. Include badly mispriced decisions first.
    a = np.array([g[1][0] for g in groups])
    p = np.array([g[1][1] for g in groups])
    order = np.argsort(-p / a, kind="stable")
    cut = min(len(order) - 1, np.searchsorted(np.cumsum(a[order]), B, side="right"))
    k = order[cut]
    score = (a * p[k] - p * a[k]) * (1 - 2 * np.array(x))
    free = []
    for bit in [0, 1]:
        ids = np.flatnonzero(np.array(x) == bit)
        free.extend(ids[np.argsort(score[ids], kind="stable")[:width]])
    y = list(x)
    for i in free:
        y[i] = 0
    cap = min(B - int(a @ np.array(y)), sum(int(a[i]) for i in free))
    # Capacity DP with at-most semantics and traceback.
    if cap < 0 or cap * len(free) > 15000000:
        return x
    best = np.zeros(cap + 1, dtype=np.int64)
    take = []
    for i in free:
        w = a[i]
        new = best[: cap + 1 - w] + p[i] if w <= cap else np.empty(0, dtype=np.int64)
        take.append(new > best[w:])
        np.maximum(best[w:], new, out=best[w:])
    for i, mask in zip(reversed(free), reversed(take)):
        if cap >= a[i] and mask[cap - a[i]]:
            y[i] = 1
            cap -= a[i]
    return y


def circuit_exchange(groups, x, pairs_only=False):
    y = list(x)
    for _ in range(6):
        pools = exchanges(groups, y)
        if pairs_only or len(pools) > 100:
            # Sparse equal-weight pairs only for large alphabets.
            move = quick(pools, False)
        else:
            move = quick(pools, True)
        if not move:
            break
        for i, j in move:
            y[i] = j
    return y


class Exchange(Heur):
    def __init__(self, groups, variables, B, equality, mode):
        self.groups, self.variables, self.B = groups, variables, B
        self.equality, self.mode = equality, mode
        self.calls = self.accepted = self.gain = 0
        self.cost = 0.0
        self.last = None
        self.log = []

    def heurexec(self, heurtiming, nodeinfeasible):
        m = self.model
        skip = {"result": SCIP_RESULT.DIDNOTRUN}
        if nodeinfeasible or self.calls >= 3 or self.cost >= 0.35:
            return skip
        best = m.getBestSol()
        if best is None:
            return skip
        obj = m.getSolObjVal(best)
        if self.last is not None and obj <= self.last + 0.1:
            return skip
        start = perf_counter()
        x = [
            (
                int(m.getSolVal(best, v[0]) > 0.5)
                if len(v) == 1
                else max(range(len(v)), key=lambda j: m.getSolVal(best, v[j]))
            )
            for v in self.variables
        ]
        b, p = totals(self.groups, x)
        assert (
            b <= self.B and (not self.equality or b == self.B) and abs(p - obj) < 0.01
        )
        self.last = p
        self.calls += 1
        deadline = start + 0.12
        if self.mode in ("circuit", "pairs"):
            y = circuit_exchange(self.groups, x, self.mode == "pairs")
        elif self.mode == "core":
            y = capacity_exchange(self.groups, x, self.B)
        elif self.mode in ("radius", "generic"):
            y, _, _ = augment(self.groups, x, deadline, self.mode)
        elif self.mode == "counts":
            y, done, _ = (
                grouped(self.groups, x)
                if all(len(g) == 2 for g in self.groups)
                else (x, False, {})
            )
            if not done:
                y, _, _ = transport(self.groups, x, deadline)
        else:
            raise ValueError(self.mode)
        b2, q = totals(self.groups, y)
        assert b2 <= self.B and (not self.equality or b2 == self.B)
        accepted = False
        if q > p:
            sol = m.createOrigSol(self)
            for i, vs in enumerate(self.variables):
                if len(vs) == 1:
                    m.setSolVal(sol, vs[0], y[i])
                else:
                    m.setSolVal(sol, vs[y[i]], 1)
            accepted = m.trySol(sol, printreason=False, completely=True)
            if accepted:
                self.accepted += 1
                self.gain += q - p
                self.last = q
        self.log.append([m.getNNodes(), p, q, int(accepted)])
        self.cost += perf_counter() - start
        return {"result": SCIP_RESULT.FOUNDSOL if accepted else SCIP_RESULT.DIDNOTFIND}


def include(m, groups, variables, B, equality, mode):
    h = Exchange(groups, variables, B, equality, mode)
    timing = (
        SCIP_HEURTIMING.BEFORENODE
        | SCIP_HEURTIMING.AFTERLPLOOP
        | SCIP_HEURTIMING.AFTERLPNODE
    )
    m.includeHeur(
        h,
        "weightchange",
        "Exchange incumbent choices",
        "Z",
        priority=-500000,
        freq=1,
        timingmask=timing,
    )
    return h
