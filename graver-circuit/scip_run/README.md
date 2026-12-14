# Incumbent improvement in SCIP

These are experiments with single-resource multiple-choice equality problems and binary capacity knapsacks. Use the original SCIP variables in class order. A binary class with one variable corresponds to choices (0,0) and (weight,profit). Other classes use one binary variable per option and one exactly-one constraint. Each entry of groups is a list of integer (weight, profit) pairs. The model maximizes profit.

## Use

Install requirements.txt in Python 3.12. From this directory run

```python
from generator import generate
from solver import totals
from run import solve
groups, assignment = generate("four", 1200, 20)
B, _ = totals(groups, assignment)
print(solve(groups, B, True, "circuit", 5.0))
```

For an existing model, before optimization call
`plugin.include(model, groups, variables, B, True, "circuit")`.
Here variables is a list of lists of original SCIP binary variables, one list per class. The plugin assumes this exact model and objective without extra constraints or objective offsets. The class encoding is demonstrated in run.py. The solver checks each proposed solution. Use the mode core only on binary capacity knapsacks with positive weights, zero-profit and zero-weight outside options, and the scale of objective coefficients in KPLIB. Use generic, radius and counts only on equality instances.

## Reproduction

Run python audit.py to verify the archived records. To rerun, use a fresh copy because result files will be overwritten. Obtain the public benchmark data and run

```sh
git clone --filter=blob:none --no-checkout https://github.com/likr/kplib.git kplib
git -C kplib restore --source=c5bea0df8169749caaba5ce7dfcf21437aa1ca5c --worktree -- '*/n01000/R01000/s000.kp' '*/n01000/R01000/s001.kp'
bash reproduce.sh kplib
```

The C++ checker calculates exact KPLIB objective values via capacity or profit DP. The equality references are from the previous count formulation. To regenerate those, run python equality_reference.py before the audit. Input generation uses seeds 20, 21, 22. Positive weights are sampled without replacement per class. Profits are independent uniform integers in [0,9999]. A random assignment sets the weight target and is discarded. Model construction time is excluded. Results with short wall-clock limits vary with machine load. The screening originally used three workers per suite with some cross-suite overlap. Controls use the standard SCIP heuristic portfolio, with the named heuristic frequency changed to 1 where indicated. Scheduling does not force a built-in method to accept a solution or even launch a subproblem.

The raw CSV logs have per-callback arrays [node, incoming profit, proposed profit, accepted flag]. Overhead is total measured plugin time per solve. Calls and acceptance fields instrument our callbacks only. Blank objectives indicate no incumbent. The detailed tables include truth, win and loss against the matching baseline, and whether the plugin itself supplied a known optimum. Presolve0 is a separate follow-up on s000 for all 13 KPLIB families with normal presolve. Ablation is a separate run evaluating both move sets on one shared first incumbent. A blank row denotes no callback with an incumbent. An early incomplete pilot with ordinary presolve was excluded and replaced with the systematic s000 comparison. No KPLIB files are redistributed.

repeat.py is a sequential follow-up with a two-second budget and alternating order. It writes repeat0.csv. The presolve check can overrun the requested solver budget during presolve. Elapsed time is measured around optimize(). Earlier screening and follow-up runs use the same options for the tested methods. Code cleanup subsequently exposed the optional pairs mode and the normal_presolve switch.
The separate repeat.py comparison uses two seconds per equality instance and alternates the order of the two solver configurations.
