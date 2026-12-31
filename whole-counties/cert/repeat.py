"""Independent integer solver replay. A solver status is not a portable proof tree."""
from linear import *
from local import evaluate
from forced import prove
from ortools.sat.python import cp_model
import os
def check(M,seconds,workers=1):
    m=cp_model.CpModel()
    X=[m.new_int_var(a,b,'') for a,b in M.bounds]
    for rhs,row in M.eq:
        m.add(cp_model.LinearExpr.weighted_sum([X[i] for i in row],list(row.values()))<=rhs)
    solver=cp_model.CpSolver()
    p=solver.parameters
    p.num_workers=workers
    p.max_time_in_seconds=seconds
    p.use_exact_lp_reason=True
    p.linearization_level=2
    status=solver.solve(m)
    return solver.status_name(status)
