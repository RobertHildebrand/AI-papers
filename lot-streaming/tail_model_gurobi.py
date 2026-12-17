"""Independent MILP check of lot_streaming_1plusm.integer_optimum with Gurobi.

Tail formulation of the 1+m lot-streaming problem with integer sublot sizes.
It has no completion-time variables, no sequencing variables and no big-M on
time, and it does not assume rotation over the machines.

  Sublots i = 1..K in stage-1 order (unused ones last).
    v_i  in {0,1}   sublot i is used
    s_i  integer    size of sublot i          v_i <= s_i <= U v_i,  sum_i s_i = U
    x_ij in {0,1}   sublot i on machine j     sum_j x_ij = v_i
    z_ij >= 0       = s_i x_ij                sum_j z_ij = s_i,  z_ij <= U x_ij
  Sublot i reaches stage 2 at  A_i = sum_{l<=i} (s_l + t v_l).
  Every sublot i' >= i arrives no earlier than A_i, so for all i and j
        M >= A_i + p * sum_{i' >= i} z_{i'j},
  and the makespan of a machine that takes its sublots in arrival order is the
  largest of these expressions over its own sublots.  Hence the model is exact.

Usage:  python tail_model_gurobi.py [seconds per instance, default 60]
Runs the 90 instances of Singh, Sarin and Cheng (2024), Tables 2-7, starting
Gurobi from the algorithm's schedule and reporting whether Gurobi proves that
no better schedule exists.  A full Gurobi license is needed for the largest
instances (the size-limited license stops at 2000 variables).
"""
import math
import sys
import time
from fractions import Fraction as F

import gurobipy as gp
from gurobipy import GRB

from lot_streaming_1plusm import integer_optimum


def tail_model(U, m, p, t, sizes, machines, time_limit=60.0, threads=0, nbar=None):
    """Minimise the makespan; returns (status, incumbent, bound) in time units.

    sizes/machines: a known schedule (stage-1 order) used as the MIP start and
    to bound the number of sublots: any strictly better schedule with k sublots
    needs U + k t < makespan of the known schedule.
    """
    p, t = F(p), F(t)
    D = math.lcm(p.denominator, t.denominator)       # times in units of 1/D
    a, b = int(p * D), int(t * D)
    free, c1 = [0] * m, 0
    for s, k in zip(sizes, machines):
        c1 += D * s + b
        free[k] = max(c1, free[k]) + a * s
    known = max(free)
    K = max(len(sizes), min(U, (known - 1 - D * U) // b))
    if nbar is not None:
        if len(sizes)>nbar:
            raise ValueError("The supplied schedule exceeds the specified slot cap")
        K=min(K,nbar)
    mm = min(m, K)

    md = gp.Model()
    md.Params.OutputFlag = 0
    v = md.addVars(K, vtype=GRB.BINARY)
    s = md.addVars(K, vtype=GRB.INTEGER, lb=0, ub=U)
    x = md.addVars(K, mm, vtype=GRB.BINARY)
    z = md.addVars(K, mm, lb=0, ub=U)
    M = md.addVar(lb=0)
    md.addConstr(s.sum() == U)
    for i in range(K):
        md.addConstr(s[i] >= v[i])
        md.addConstr(s[i] <= U * v[i])
        if i:
            md.addConstr(v[i] <= v[i - 1])
        md.addConstr(gp.quicksum(x[i, j] for j in range(mm)) == v[i])
        md.addConstr(gp.quicksum(z[i, j] for j in range(mm)) == s[i])
        for j in range(mm):
            md.addConstr(z[i, j] <= U * x[i, j])
            if j > i:                                  # symmetry: open machines in order
                x[i, j].ub = 0
            elif j >= 1 and i >= 1:
                md.addConstr(x[i, j] <= gp.quicksum(x[l, j - 1] for l in range(i)))
            md.addConstr(
                M >= D * gp.quicksum(s[l] for l in range(i + 1))
                + b * gp.quicksum(v[l] for l in range(i + 1))
                + a * gp.quicksum(z[l, j] for l in range(i, K)))
    md.setObjective(M, GRB.MINIMIZE)

    relabel = {}
    mach = [relabel.setdefault(q, len(relabel)) for q in machines]
    for i in range(K):
        used = i < len(sizes)
        v[i].Start = int(used)
        s[i].Start = sizes[i] if used else 0
        for j in range(mm):
            on = used and mach[i] == j
            x[i, j].Start = int(on)
            z[i, j].Start = sizes[i] if on else 0

    md.Params.TimeLimit = time_limit
    md.Params.Threads = threads
    md.Params.MIPGap = 0
    md.Params.MIPGapAbs = 0.999                         # all makespans are integers in units of 1/D
    md.Params.BestBdStop = known - 0.999
    md.optimize()
    incumbent = md.ObjVal / D if md.SolCount else None
    if incumbent is not None and round(md.ObjVal) < known:
        status = "better schedule found"
    elif md.ObjBound >= known - 0.999:
        status = "optimal"
    else:
        status = "time limit"
    return status, incumbent, md.ObjBound / D


if __name__ == "__main__":
    limit = float(sys.argv[1]) if len(sys.argv) > 1 else 60.0
    print(f"{'U':>5} {'t':>4} {'m':>3} {'p':>4} | {'algorithm':>9} {'sublots':>7} | {'Gurobi':>21} {'bound':>9} {'sec':>6}")
    counts = {}
    for U in (100, 1000):
        for t in ("1/5", "1", "5"):
            for m in (2, 5, 10):
                for p in ("1/5", "3/5", "1", "3", "5"):
                    Mstar, sizes, machines = integer_optimum(U, m, F(p), F(t), nbar=U // 2)
                    t0 = time.time()
                    try:
                        status, inc, bound = tail_model(U, m, F(p), F(t), sizes, machines, limit, nbar=U // 2)
                    except gp.GurobiError as err:
                        status, bound = f"not run ({err})"[:21], float("nan")
                    counts[status] = counts.get(status, 0) + 1
                    print(f"{U:>5} {float(F(t)):>4} {m:>3} {float(F(p)):>4} | {float(Mstar):>9.1f} {len(sizes):>7} | {status:>21} {bound:>9.2f} {time.time() - t0:>6.1f}")
    print(counts)
