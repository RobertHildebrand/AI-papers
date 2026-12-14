# Repeated-weight equality multiple-choice knapsack

Use Python 3.12 and install requirements.txt. Run python summary.py to audit the archived CSVs, python check.py to cross-check the solver routines against a small independent DP, or bash run.sh in a fresh copy to regenerate the data. Regeneration overwrites results. Times and outcomes under the short budgets vary.

Example use from Python

```python
from bench import generate
from solver import transport, augment, grouped, totals
from time import perf_counter

groups, start = generate("multi", 1200, 20)
# A group is a list of (integer weight, integer profit) options.
# A solution contains one zero-based option index per group.
# All three solvers take the required weight from the feasible start.
y, proven, stats = transport(groups, start, perf_counter() + 10)
print(totals(groups, y), proven, stats)
z, proven, stats = augment(groups, start, perf_counter() + 10, "radius")
print(totals(groups, z), proven, stats)
groups, start = generate("four", 100000, 20)
y, proven, stats = grouped(groups, start)
print(totals(groups, y), proven, stats)
```

The client must supply nonempty groups, a valid starting selection, moderate integer data appropriate for floating-point MIP, and a single equality. The binary grouped routine uses arbitrary-precision integers. It requires exactly two options per group. If normalized chunk weights differ it limits DP work to two million potential states across stages by default and returns the start with proven=False when the guard fires. This guard triggered for the prefix controls and for ordinary binary data with stride enabled. The NumPy reference DP uses the generator's nonnegative objective range and weights. MIP optimality is solver-reported with numeric tolerances. Time budgets are soft and apply to optimization, with additional Python work, solver preparation, or recovery overhead possible.

## Files and experimental design

- solver.py contains direct HiGHS and SCIP models, exchange MIPs, weighted separation, grouped binary optimization, and the transportation reformulations. The exchange routine takes up to four quick pair/circuit improvements. Its circuit pass skips conflicting proposals. The subsequent MIP handles conflicts. The radius and cap inequalities are for a primitive improving step only.
- bench.py generates deterministic instances and runs the first six families. Seeds 20, 21 and 22 give uniform independent integer profits from 0 through 9999 and a uniform random starting choice per class. The start defines the target.
- extra.py adds a vectorized DP and the two count variants, as well as the seventh family (multi). For multi, it records only fields common to the additional comparison. Missing cut counts mean unrecorded. In the random-start runs generic, caps, adaptive omit multi.
- warm.py perturbs an optimum by two disjoint adverse swaps. This deliberately tests recovery near an optimum. Precomputing that starting point is excluded from timings. Each solver gets the same start. Only the evaluation code sees the reference objective.
- scale.py runs the multi family in sequence. For 400 and 1200 classes it independently verifies the optimum by enumerating feasible type totals via the same congruences and solving expanded assignment problems with SciPy. This check uses the specific three weights of multi. The 2400-class check compares the two HiGHS formulations.
- binary.py checks prefix optimality and the marginal-price certificate by integer arithmetic. No MIP solver is used by this method. Generation and verification times are excluded.
- check.py tests 90 small random instances against an independent dictionary DP, including duplicate weights and negative profits. summary.py checks agreement of the returned certificates with the best values.
- Family CSVs and more_*.csv are the two-second random-start runs. warm_*.csv uses one second. scale.csv uses three seconds. binary.csv records the standalone binary runs. Values are profits. Capacity denotes the transformed equality RHS. Peak is the maximum number of retained exchange variables at any round. R and D are the first arithmetic and generic bounds. Optimal=0 means no proof returned. Blank DP values denote interrupted runs. Raw runs are included to distinguish incumbent quality from optimality.

Processes for different families ran concurrently during the screening and recovery experiments. The scaling experiment ran one solver at a time. Other background computation could overlap. No inference of statistical significance is intended. The comparison covers the implemented equality models and NumPy DP. It excludes specialized third-party knapsack codes, unrestricted capacity inequalities, and real-world datasets.
