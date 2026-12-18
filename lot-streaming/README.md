# Lot streaming in a 1+m hybrid flow shop

Robert Hildebrand · OpenAI Codex · Preprint · December 18, 2026 · Independent review pending

The paper is [main.pdf](main.pdf). Section 9 maps the mathematical results to Lean. Novelty.md discusses the closest literature and the scope of the search.

## Replay

Use the pinned Lean version and Mathlib revision in lean-toolchain and lakefile.toml. From the [lean](lean/) directory, run

    lake update
    lake exe cache get
    lake env sh verify.sh >verification-new.txt 2>&1
    tail verification-new.txt

Alternatively provide LEAN_PATH for the compiled Mathlib dependencies and run sh verify.sh. The recorded replay used this route. The script checks each source in dependency order in a fresh temporary directory, promotes warnings to errors and ends with REPLAY PASSED on success. For the Lean Std subset alone, run sh verify.sh core. The subset covers the search, update bound, 180 benchmark certificates and elementary anchor arithmetic. The complete reductions require Mathlib.

Audit.lean imports every proof module and reports all 335 named theorems. The full replay is verification.txt. The counts include 180 benchmark theorems and many supporting lemmas. They are not a count of independent research contributions. The bare 16 printed in Search is the excess over 50 for the sample. No external compiler trust via native_decide is used.

## What the formal proof establishes

* Reduction.two and Reduction.three in Physical.lean are the top-level decision equivalences for the two source problems. Physical uses a finite set of pieces, positive real sizes, exact unit volumes, a permutation of first-stage ranks, no idle first-stage time, explicit second-stage start times and disjunctive nonoverlap. First-stage idle can always be removed by moving production earlier. Allowed is a predicate accepting size one. Instantiate it with True or with membership in positive integral sizes. The proofs derive absence of splitting and give both directions. Reduction.outputBound bounds magnitudes when each source number is at most twice the target sum.
* ContinuousLot.fixed, optimum, uncapped, allSlots and allConvex are in RealShop, Best, Bounds and AllSlots. Machine loads are lists. Reordering can select any machine. The paper gives the scheduling interpretation. ContinuousLot.make constructs the coefficients for any positive p and any positive machine count.
* FloorReal.strictGap, deadline and minimum use arbitrary real processing times. Bridge.gapBoth connects the integer search to the real recurrence for positive rational data. Sharp.family uses p=1. Lot.accelerated proves minimality on the shortened interval and bounds total slot updates. Complexity refers to the running-sum queue implementation. The executable Lean reference recomputes sums and uses lists.
* Products.faster and Products.upper prove the two transformations in the multi-product sandwich. Examples.lean checks both example families by case analysis over products and machine assignments, up to first-machine symmetry, using exact real linear arithmetic. Stage-one time rules out counts above four.
* The known NP-hardness of the two source languages and the standard arithmetic bit-cost argument remain external. There is no formal theory of Turing reductions here. The proof files do not certify the Python implementation, Gurobi, the figures, reported runtimes or claims about other publications. Read Section 9 for scope.

## Reproducing the experiments

From the paper directory, use Python 3.10 or later. Run python3 check.py first to check 567 small cases and generate grid.csv. Run python3 certify.py to create uncapped.csv and regenerate lean/Grid.lean. Search.test checks each proposed deadline and its predecessor inside Lean. The test grid uses m-1 as machine parameter and scaled excess over DU as time. The optional corrected tail_model_gurobi.py requires a separate Gurobi installation and license. Its driver now enforces the comparison cap U//2.

Run `python3 report.py` to summarize the archived results. To repeat the timings, run `python3 mipbench.py` (SciPy 1.17.1, HiGHS 1.12.0), then `python3 bench.py`, then `python3 report.py`. These commands overwrite mip.csv and times.csv. Status 0 indicates optimality and 1 indicates the solver limit. Empty cells mean no value was returned. Times in mip.csv are seconds. Times in times.csv are microseconds per call, with J for joint and S for separate searches.

Run python3 continuous.py for the continuous comparisons. Run python3 examples.py with SciPy installed for independent rational primal and dual checks of all feasible patterns in the counterexamples. The Lean proofs in Examples.lean require neither SciPy nor the Python results.

To build the paper, run pdflatex main.tex three times. Both figures and gurobi_table.tex are included.

## Mixed-integer models

Section 7.2 gives Model A (completion times), Model B (tail loads with quantity bounds) and Model C (size choices without big-M). Run `python3 models.py` with SciPy installed to compare all three with exhaustive enumeration on 567 small instances. The original HiGHS timings in mipbench.py use Model B without the optional strengthening z >= x. The separate tail_model_gurobi.py script uses expanded tail sums and a warm start. Neither script produced the Gurobi comparison in Section 7.3.

## Gurobi comparison

Run `python3 study_report.py` to audit the archived runs without a solver. Add `--tex` to regenerate gurobi_table.tex. The default audit requires 360 unique model-instance pairs and 90 specialized solver measurements. It checks each bound and replayed schedule value against grid.csv and checks both bounds of every optimal solve.

For new measurements copy the study scripts and grid.csv, lot_streaming_1plusm.py and gurobi_study.cpp into an empty directory. Use Gurobi 14.0 with a full license. The build script defaults to the macOS installation. Set GUROBI_HOME to the installation root for other platforms. This driver uses the C API, with no gurobipy dependency.

    sh compile_study.sh
    python3 run_study.py &
    campaign=$!
    python3 study_exact.py
    wait "$campaign"
    python3 study_report.py --tex

The runner appends to gurobi.csv and skips completed pairs on restart. Remove or rename that file before a fresh run. study_exact.py replaces study_exact.csv. It samples the specialized solver during the campaign with a three-second pause between instances. The original run started that sampling after the MIP campaign was underway. Wall times vary with machine load. Each of the six workers requests two solver threads. A lock allows at most one 1000-item Model C at a time. The largest such model has five million binary choices.

* S is the printed SSC model in Section 2.1, equations (1) through (13), with integer sizes, v1 fixed to one, assignment counts ordered from machine 1 onward, and no disconnected machine flags. A is the completion model. B includes z >= x. C uses one binary per slot, machine and size.
* id is the zero-based grid.csv row. The columns t and p are exact rationals. D ticks equal one unit of time. Gurobi receives the instance parameters only. It never receives an optimum or a starting schedule.
* status 2 means optimal and 9 means time limit. build and sec are model construction and Gurobi Runtime in seconds. The latter excludes environment startup and construction. gap_sec is the first recorded relative gap at most 0.001, or -1 if unobserved. Callbacks read OBJBST and OBJBND in MIP and MIPSOL contexts, with a final check at termination. A timing for a successful gap observation is an upper estimate of when this threshold was first reached.
* incumbent_tick and bound_tick are Gurobi ObjVal and ObjBound, with +/-1e100 for missing values. replay_tick is the independently simulated makespan in ticks for the last incumbent, or -1 if absent. Removing idle time and empty slots can improve this value. nodes, vars and rows record search nodes and original model dimensions. No optimality conclusion follows just from an incumbent matching grid.csv.
* study_exact.csv reports the makespan in original time units, schedule length, median microseconds and seven batch averages in microseconds per call. The recorded search times include construction of sizes and assignments.

Run `python3 check_study.py` after compilation for 216 additional small Gurobi solves checked against direct enumeration. These checks are outside the timing tables.
